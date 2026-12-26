import OMAReductions.R_disk_minimization_conjecture_odd_stecklov_neumann_R1

/- Odd Steklov–Neumann disk minimization. Formal proof by randogelist with Codex.
Based on the conjecture of Kao, Osting, Tan and Viator (arXiv:2509.15975),
the work of Jihua Sun (arXiv:2612.11040), and the cited Left to Solve statement.
The original statement is copyright 2026 Guillaume Baud and the Left to Solve contributors.
Source development in SteklovOdd at revision 7bbd614ec2b9bf9eba6dba1052bae4b9bf038faf.
Apache-2.0. -/

namespace DiskStep3

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
def arcWindow (α : ℝ) : Set ℝ :=
  {y | ∃ j : ℤ, |y - 2 * Real.pi * (j : ℝ)| ≤ Real.pi * α}
theorem mem_symArcs_iff_window (α : ℝ) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    x ∈ symArcs α m ↔ (m : ℝ) * x ∈ arcWindow α := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h (j : ℤ) :
      |x - 2 * Real.pi * (j : ℝ) / (m : ℝ)| ≤ Real.pi * α / (m : ℝ) ↔
        |(m : ℝ) * x - 2 * Real.pi * (j : ℝ)| ≤ Real.pi * α := by
    have he : (m : ℝ) * (x - 2 * Real.pi * (j : ℝ) / (m : ℝ)) =
        (m : ℝ) * x - 2 * Real.pi * (j : ℝ) := by
      rw [mul_sub, mul_div_cancel₀ _ hm'.ne']
    rw [← he, abs_mul, abs_of_pos hm', le_div_iff₀ hm', mul_comm _ (m : ℝ)]
  exact ⟨fun hmem => (exists_congr h).mp hmem.2,
    fun hmem => ⟨hx, (exists_congr h).mpr hmem⟩⟩
theorem integral_periodic_nat_dilate {r : ℕ} (hr : 0 < r) {T : ℝ} {f : ℝ → ℝ}
    (hp : Function.Periodic f T) (hi : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ x in (0 : ℝ)..T, f ((r : ℝ) * x)) = ∫ x in (0 : ℝ)..T, f x := by
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h : (∫ x in (0 : ℝ)..(r : ℝ) * T, f x) =
      (r : ℝ) * ∫ x in (0 : ℝ)..T, f x := by
    simpa only [zero_add, zsmul_eq_mul, Int.cast_natCast] using
      hp.intervalIntegral_add_zsmul_eq (r : ℤ) 0 hi
  rw [intervalIntegral.integral_comp_mul_left f hr'.ne', mul_zero, h,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr'.ne', one_mul]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem mem_arcWindow_centered {α x : ℝ} (ha : α < 1)
    (hx : x ∈ Set.Ioc (-Real.pi) Real.pi) :
    x ∈ arcWindow α ↔ x ∈ Set.Icc (-(Real.pi * α)) (Real.pi * α) := by
  have hr : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha Real.pi_pos
  constructor
  · rintro ⟨j, hj⟩
    have hzero : j = 0 := by
      by_contra hn
      rcases (show j ≤ -1 ∨ 1 ≤ j by omega) with h | h
      · have hc : (j : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr h
        rw [Int.cast_neg, Int.cast_one] at hc
        have hmul := mul_le_mul_of_nonneg_left hc Real.two_pi_pos.le
        linarith only [hmul, hx.1, hr, (abs_le.mp hj).2]
      · have hc : ((1 : ℤ) : ℝ) ≤ (j : ℝ) := Int.cast_le.mpr h
        rw [Int.cast_one] at hc
        have hmul := mul_le_mul_of_nonneg_left hc Real.two_pi_pos.le
        linarith only [hmul, hx.2, hr, (abs_le.mp hj).1]
    rw [hzero, Int.cast_zero, mul_zero, sub_zero] at hj
    exact abs_le.mp hj
  · intro h
    refine ⟨(0 : ℤ), ?_⟩
    rw [Int.cast_zero, mul_zero, sub_zero]
    exact abs_le.mpr h
end SteklovOdd

namespace SteklovOdd
open Filter MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def phaseScore (α : ℝ) (m : ℕ) (ϕ x : ℝ) : ℝ :=
  Real.cos ((m : ℝ) * (x - ϕ)) - Real.cos (Real.pi * α)
def FourierSaturation (Γ : Set ℝ) (α : ℝ) (m : ℕ) : Prop :=
  ∃ ϕ : ℝ, (∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), max (phaseScore α m ϕ x) 0) ≤
    ∫ x in Γ, phaseScore α m ϕ x
private theorem arcWindow_iff_cosine {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    u ∈ arcWindow α ↔ Real.cos (Real.pi * α) ≤ Real.cos u := by
  have hp : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  constructor
  · rintro ⟨j, hj⟩
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hp.le hj
    rw [Real.cos_abs, mul_comm (2 * Real.pi) (j : ℝ), Real.cos_sub_int_mul_two_pi] at hc
    exact hc
  · intro hc
    let j := toIocDiv Real.two_pi_pos (-Real.pi) u
    have hy : u - (j : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
      simpa only [toIocMod, j, zsmul_eq_mul, show -Real.pi + 2 * Real.pi = Real.pi by ring]
        using toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) u
    refine ⟨j, ?_⟩
    rw [mul_comm (2 * Real.pi) (j : ℝ)]
    by_contra! h
    have ht := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_pos Real.pi_pos ha.1).le
      (abs_le.mpr ⟨hy.1.le, hy.2⟩) h
    rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi] at ht
    exact (not_lt_of_ge hc) ht
theorem mem_rotSet_iff_phaseScore {α ϕ x : ℝ} {m : ℕ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m)
    (hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    x ∈ rotSet ϕ (symArcs α m) ↔ 0 ≤ phaseScore α m ϕ x := by
  have shift (n : ℤ) (hn : x - ϕ + 2 * Real.pi * (n : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
      x - ϕ + 2 * Real.pi * (n : ℝ) ∈ symArcs α m ↔ 0 ≤ phaseScore α m ϕ x := by
    rw [mem_symArcs_iff_window α hm hn, arcWindow_iff_cosine ha,
      show (m : ℝ) * (x - ϕ + 2 * Real.pi * (n : ℝ)) =
        (m : ℝ) * (x - ϕ) + (((m : ℤ) * n : ℤ) : ℝ) * (2 * Real.pi) by
          rw [Int.cast_mul, Int.cast_natCast]; ring,
      Real.cos_add_int_mul_two_pi, phaseScore, sub_nonneg]
  constructor
  · rintro ⟨_, n, hn⟩
    exact (shift n hn.1).mp hn
  · intro hs
    let j := toIcoDiv Real.two_pi_pos 0 (x - ϕ)
    have h : x - ϕ + 2 * Real.pi * ((-j : ℤ) : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      rw [Int.cast_neg, mul_neg, ← sub_eq_add_neg, mul_comm (2 * Real.pi) (j : ℝ)]
      simpa only [toIcoMod, j, zsmul_eq_mul, zero_add] using
        toIcoMod_mem_Ico Real.two_pi_pos 0 (x - ϕ)
    exact ⟨hx, -j, (shift (-j) h).mpr hs⟩
private theorem phaseScore_ae_ne {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (ϕ : ℝ) :
    ∀ᵐ x ∂volume, x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) → phaseScore α m ϕ x ≠ 0 := by
  let f := phaseScore α m ϕ
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    have hl : AnalyticAt ℝ (fun y : ℝ => (m : ℝ) * (y - ϕ)) x :=
      (analyticAt_const (v := (m : ℝ))).mul (analyticAt_id.sub (analyticAt_const (v := ϕ)))
    exact (Real.analyticAt_cos.comp hl).sub (analyticAt_const (v := Real.cos (Real.pi * α)))
  have hp : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hg : 0 < f ϕ := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.le (mul_pos Real.pi_pos ha.1)
    simpa only [f, phaseScore, sub_self, mul_zero, sub_pos] using h
  have hz : (Set.Icc (0 : ℝ) (2 * Real.pi) \ Function.support f).Finite := by
    rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he | hn
    · exact (hg.ne' (he (Set.mem_univ ϕ))).elim
    · apply isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
      exact hn.filter_mono (Filter.codiscreteWithin_mono (Set.subset_univ _))
  apply ae_iff.mpr
  refine measure_mono_null ?_ (hz.measure_zero volume)
  intro x hx
  by_cases h : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
  · exact ⟨Set.Ico_subset_Icc_self h, fun hne => hx (fun _ => hne)⟩
  · exact (hx (fun hi => (h hi).elim)).elim
theorem rotation_of_fourierSaturation {Γ : Set ℝ} {α : ℝ} {m : ℕ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hMeas : MeasurableSet Γ)
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m) (hs : FourierSaturation Γ α m) :
    ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α m)) = 0 ∧
      volume (rotSet ϕ (symArcs α m) \ Γ) = 0 := by
  obtain ⟨ϕ, hϕ⟩ := hs
  let D := Set.Ico (0 : ℝ) (2 * Real.pi)
  let f := phaseScore α m ϕ
  let g (x : ℝ) := max (f x) 0
  let d (x : ℝ) := g x - Γ.indicator f x
  have hc : Continuous f :=
    (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).sub
      continuous_const
  have hi : IntegrableOn g D volume :=
    (hc.max continuous_const).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hj : IntegrableOn (Γ.indicator f) D volume :=
    (show IntegrableOn f D volume from
      hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator hMeas
  have hd : 0 ≤ d := by
    intro x
    change 0 ≤ g x - Γ.indicator f x
    apply sub_nonneg.mpr
    by_cases h : x ∈ Γ
    · rw [Set.indicator_of_mem h]; exact le_max_left _ _
    · rw [Set.indicator_of_notMem h]; exact le_max_right _ _
  have hz : (∫ x in D, d x) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hd)
    unfold d
    rw [integral_sub hi hj, setIntegral_indicator hMeas, Set.inter_eq_self_of_subset_right hΓ]
    exact sub_nonpos.mpr hϕ
  have he : ∀ᵐ x ∂volume, x ∈ D → d x = 0 :=
    (ae_restrict_iff' measurableSet_Ico).mp
      ((integral_eq_zero_iff_of_nonneg hd (hi.sub hj)).mp hz)
  have heq : ∀ᵐ x ∂volume, x ∈ Γ ↔ x ∈ rotSet ϕ (symArcs α m) := by
    filter_upwards [he, phaseScore_ae_ne ha m ϕ] with x hx hne
    by_cases hxD : x ∈ D
    · rw [mem_rotSet_iff_phaseScore ha hm hxD]
      have h : g x = Γ.indicator f x := sub_eq_zero.mp (hx hxD)
      by_cases hmem : x ∈ Γ
      · rw [Set.indicator_of_mem hmem] at h
        exact iff_of_true hmem (show 0 ≤ f x from (le_max_right _ _).trans h.le)
      · rw [Set.indicator_of_notMem hmem] at h
        exact iff_of_false hmem (fun hp =>
          hne hxD (le_antisymm ((le_max_left _ _).trans h.le) hp))
    · exact iff_of_false (fun h => hxD (hΓ h)) (fun h => hxD h.1)
  refine ⟨ϕ, ?_, ?_⟩
  · refine measure_mono_null ?_ (ae_iff.mp heq)
    intro x hx
    exact fun h => hx.2 (h.mp hx.1)
  · refine measure_mono_null ?_ (ae_iff.mp heq)
    intro x hx
    exact fun h => hx.2 (h.mpr hx.1)
theorem integral_phaseScore_pos {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) (ϕ : ℝ) :
    (∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), max (phaseScore α m ϕ x) 0) =
      2 * Real.sin (Real.pi * α) - 2 * Real.pi * α * Real.cos (Real.pi * α) := by
  let c := Real.cos (Real.pi * α)
  let f (x : ℝ) := max (Real.cos x - c) 0
  have hc : Continuous f := (Real.continuous_cos.sub continuous_const).max continuous_const
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro x
    simp only [f, Real.cos_add_two_pi]
  let g (x : ℝ) := f ((m : ℝ) * x)
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro x
    simp only [g, f, mul_add, Real.cos_add_nat_mul_two_pi]
  have hshift := hg.intervalIntegral_add_eq (-ϕ) 0
  rw [zero_add, add_comm (-ϕ) (2 * Real.pi)] at hshift
  have hred : (∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), max (phaseScore α m ϕ x) 0) =
      ∫ x in -Real.pi..Real.pi, f x := by
    have hc' := hp.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hc'
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    change (∫ x in (0 : ℝ)..2 * Real.pi, g (x - ϕ)) = _
    simp only [sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_add_right g, zero_add, hshift]
    exact (integral_periodic_nat_dilate hm hp (fun a b => hc.intervalIntegrable a b)).trans hc'
  have hr : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hsub : Set.Icc (-(Real.pi * α)) (Real.pi * α) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun _ hx => ⟨(neg_lt_neg hr).trans_le hx.1, hx.2.trans hr.le⟩
  have he : Set.EqOn f
      ((Set.Icc (-(Real.pi * α)) (Real.pi * α)).indicator (fun x => Real.cos x - c))
      (Set.Ioc (-Real.pi) Real.pi) := by
    intro x hx
    have h : x ∈ Set.Icc (-(Real.pi * α)) (Real.pi * α) ↔ 0 ≤ Real.cos x - c :=
      (mem_arcWindow_centered ha.2 hx).symm.trans ((arcWindow_iff_cosine ha x).trans
        sub_nonneg.symm)
    unfold f
    by_cases h' : 0 ≤ Real.cos x - c
    · rw [max_eq_left h', Set.indicator_of_mem (h.mpr h')]
    · rw [max_eq_right (not_le.mp h').le, Set.indicator_of_notMem (mt h.mp h')]
  have hpa := neg_le_self (mul_pos Real.pi_pos ha.1).le
  rw [hred, intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hpa,
    intervalIntegral.integral_sub (Real.continuous_cos.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable _ _), Real.sin_neg]
  unfold c
  ring
theorem fourierSaturation_iff {Γ : Set ℝ} {α : ℝ} {m : ℕ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m) :
    FourierSaturation Γ α m ↔
      ∃ ϕ : ℝ, 2 * Real.sin (Real.pi * α) ≤ ∫ x in Γ, Real.cos ((m : ℝ) * (x - ϕ)) := by
  unfold FourierSaturation
  apply exists_congr
  intro ϕ
  have hΓ := hs.trans Set.Ico_subset_Icc_self
  have hc : Continuous (fun x => Real.cos ((m : ℝ) * (x - ϕ))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hi : IntegrableOn (fun x => Real.cos ((m : ℝ) * (x - ϕ))) Γ volume :=
    hc.integrableOn_Icc.mono_set hΓ
  have hj : IntegrableOn (fun _ : ℝ => Real.cos (Real.pi * α)) Γ volume :=
    continuous_const.integrableOn_Icc.mono_set hΓ
  rw [integral_phaseScore_pos ha hm]
  unfold phaseScore
  rw [integral_sub hi hj, setIntegral_const,
    smul_eq_mul, Measure.real, hv, ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos ha.1).le]
  constructor <;> intro h <;> linarith only [h]
end SteklovOdd

end DiskStep3

open DiskStep3.SteklovOdd MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem OMA.solution : OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1.H3 := by
  intro m hm α ha Γ hs hmeas hv hmoment
  exact rotation_of_fourierSaturation hs hmeas ha hm
    ((fourierSaturation_iff hs hv ha hm).mpr hmoment)
