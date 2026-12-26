import OMAReductions.R_disk_minimization_conjecture_odd_stecklov_neumann_R1

/- Odd Steklov–Neumann disk minimization. Formal proof by randogelist with Codex.
Based on the conjecture of Kao, Osting, Tan and Viator (arXiv:2509.15975),
the work of Jihua Sun (arXiv:2612.11040), and the cited Left to Solve statement.
The original statement is copyright 2026 Guillaume Baud and the Left to Solve contributors.
Source development in SteklovOdd at revision 7bbd614ec2b9bf9eba6dba1052bae4b9bf038faf.
Apache-2.0. -/

namespace DiskStep1

namespace SteklovOdd
open MeasureTheory
private theorem angular_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (P : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, f x) = ∫ x in (0 : ℝ)..2 * Real.pi, f (x + P) := by
  rw [intervalIntegral.integral_comp_add_right f P, zero_add, add_comm (2 * Real.pi) P,
    hf.intervalIntegral_add_eq P 0, zero_add]
private theorem rotation_cancel {C S a b σ : ℝ}
    (hC : C = σ * (C * a - S * b)) (hS : S = σ * (S * a + C * b))
    (hne : σ * a ≠ 1) : C = 0 ∧ S = 0 := by
  have he : (1 - σ * a) * (C ^ 2 + S ^ 2) = 0 := by
    calc
      _ = C * (C - σ * (C * a - S * b)) + S * (S - σ * (S * a + C * b)) := by ring
      _ = 0 := by rw [← hC, ← hS, sub_self, sub_self, mul_zero, mul_zero, add_zero]
  have hz := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne.symm)
  exact ⟨sq_eq_zero_iff.mp (by linarith only [hz, sq_nonneg C, sq_nonneg S]),
    sq_eq_zero_iff.mp (by linarith only [hz, sq_nonneg C, sq_nonneg S])⟩
theorem weighted_trig_zero_of_shift {w : ℝ → ℝ} {P σ : ℝ} {n : ℕ}
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (ht : Function.Periodic w (2 * Real.pi)) (hp : ∀ x, w (x + P) = σ * w x)
    (hne : σ * Real.cos ((n : ℝ) * P) ≠ 1) :
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos ((n : ℝ) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin ((n : ℝ) * x)) = 0 := by
  let f (x : ℝ) := w x * Real.cos ((n : ℝ) * x)
  let g (x : ℝ) := w x * Real.sin ((n : ℝ) * x)
  let a := Real.cos ((n : ℝ) * P)
  let b := Real.sin ((n : ℝ) * P)
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro x
    simp only [f, ht x, mul_add, Real.cos_add_nat_mul_two_pi]
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro x
    simp only [g, ht x, mul_add, Real.sin_add_nat_mul_two_pi]
  have hc : Continuous (fun x : ℝ => (n : ℝ) * x) := continuous_const.mul continuous_id
  have hfi : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    (hi _ _).mul_continuousOn (Real.continuous_cos.comp hc).continuousOn
  have hgi : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    (hi _ _).mul_continuousOn (Real.continuous_sin.comp hc).continuousOn
  have hfc : (fun x => f (x + P)) = (fun x => σ * (f x * a - g x * b)) := by
    funext x
    simp only [f, g, a, b, hp x, mul_add, Real.cos_add]
    ring
  have hgc : (fun x => g (x + P)) = (fun x => σ * (g x * a + f x * b)) := by
    funext x
    simp only [f, g, a, b, hp x, mul_add, Real.sin_add]
    ring
  change (∫ x in (0 : ℝ)..2 * Real.pi, f x) = 0 ∧ (∫ x in (0 : ℝ)..2 * Real.pi, g x) = 0
  refine rotation_cancel (a := a) (b := b) (σ := σ) ?_ ?_ hne
  · have h := angular_shift hf P
    rw [hfc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hfi.mul_const a) (hgi.mul_const b),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at h
    exact h
  · have h := angular_shift hg P
    rw [hgc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hgi.mul_const a) (hfi.mul_const b),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at h
    exact h
theorem weighted_trig_zero {m : ℕ} {w : ℝ → ℝ} (hm : 0 < m)
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (hp : Function.Periodic w (2 * Real.pi / (m : ℝ)))
    {n : ℕ} (hn : 0 < n) (hnm : n < m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos ((n : ℝ) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin ((n : ℝ) * x)) = 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht := hp.nat_mul m
  rw [mul_div_cancel₀ _ hm'.ne'] at ht
  refine weighted_trig_zero_of_shift (P := 2 * Real.pi / (m : ℝ)) (σ := 1) hi ht
    (fun x => by rw [one_mul, hp x]) ?_
  have h₀ := mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) (div_pos Real.two_pi_pos hm')
  have h₁ : (n : ℝ) * (2 * Real.pi / (m : ℝ)) < 2 * Real.pi := by
    have h := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hnm : (n : ℝ) < m)
      (div_pos Real.two_pi_pos hm')
    rwa [mul_div_cancel₀ _ hm'.ne'] at h
  rw [one_mul]
  exact fun h => h₀.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
    ((neg_neg_of_pos Real.two_pi_pos).trans h₀) h₁).mp h)
theorem weighted_antitrig_zero {m : ℕ} {w : ℝ → ℝ} (hm : 0 < m)
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (hp : ∀ x, w (x + 2 * Real.pi / (m : ℝ)) = -w x) (he : Even m)
    {n : ℕ} (hnm : 2 * n < m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos ((n : ℝ) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin ((n : ℝ) * x)) = 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha : Function.Antiperiodic w (2 * Real.pi / (m : ℝ)) := hp
  have ht : Function.Periodic w (2 * Real.pi) := by
    obtain ⟨r, hr⟩ := he
    have h := ha.even_nsmul_periodic r
    rw [two_mul r, ← hr, nsmul_eq_mul, mul_div_cancel₀ _ hm'.ne'] at h
    exact h
  refine weighted_trig_zero_of_shift (P := 2 * Real.pi / (m : ℝ)) (σ := -1) hi ht
    (fun x => by rw [neg_one_mul, hp x]) ?_
  have h₀ := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (div_pos Real.two_pi_pos hm').le
  have h₁ : (n : ℝ) * (2 * Real.pi / (m : ℝ)) < Real.pi := by
    have h := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hnm : ((2 * n : ℕ) : ℝ) < m)
      (div_pos Real.two_pi_pos hm')
    rw [mul_div_cancel₀ _ hm'.ne', Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h
    linarith only [h]
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi h₀ le_rfl h₁
  rw [Real.cos_pi] at h
  intro heq
  linarith only [h, heq]
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def angularSupport (p : TrigPoly) : Finset ℕ :=
  p.1.support ∪ p.2.support.image Nat.succ
noncomputable def sineCoeff (p : TrigPoly) (n : ℕ) : ℝ :=
  if n = 0 then 0 else p.2 (n - 1)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def radialCoeff (p : TrigPoly) (x : ℝ) (n : ℕ) : ℝ :=
  p.1 n * Real.cos (n * x) + sineCoeff p n * Real.sin (n * x)
noncomputable def tangentialCoeff (p : TrigPoly) (x : ℝ) (n : ℕ) : ℝ :=
  sineCoeff p n * Real.cos (n * x) - p.1 n * Real.sin (n * x)
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {k : ℕ} {Γ : Set ℝ} {L : ℝ}
def TrialInjective (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) : Prop :=
  ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
    0 < bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)
noncomputable def trialQuot (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly)
    (c : Fin (k + 1) → ℝ) : ℝ :=
  dirichletEnergy (∑ j : Fin (k + 1), c j • u j) /
    bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)
def trialValues (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) : Set ℝ :=
  {r | ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧ r = trialQuot Γ u c}
def trialMaxima (k : ℕ) (Γ : Set ℝ) : Set ℝ :=
  {m | ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u ∧ m = rayleighMax k Γ u}
theorem steklovEig_lower
    (hne : ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u)
    (hbd : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      BddAbove (trialValues Γ u))
    (hw : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧ L ≤ trialQuot Γ u c) :
    L ≤ steklovEig k Γ := by
  change L ≤ sInf (trialMaxima k Γ)
  obtain ⟨v, hv⟩ := hne
  refine le_csInf ⟨rayleighMax k Γ v, v, hv, rfl⟩ ?_
  rintro m ⟨u, hu, rfl⟩
  obtain ⟨c, hc, hq⟩ := hw u hu
  change L ≤ sSup (trialValues Γ u)
  exact hq.trans (le_csSup (hbd u hu) ⟨c, hc, rfl⟩)
theorem steklovEig_upper
    (hbd : BddBelow (trialMaxima k Γ))
    (hw : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      TrialInjective Γ u ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → trialQuot Γ u c ≤ L + ε) :
    steklovEig k Γ ≤ L := by
  change sInf (trialMaxima k Γ) ≤ L
  by_contra hn
  have hlt : L < sInf (trialMaxima k Γ) := lt_of_not_ge hn
  let ε := (sInf (trialMaxima k Γ) - L) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨u, hu, hq⟩ := hw ε hε
  have hmin : sInf (trialMaxima k Γ) ≤ rayleighMax k Γ u :=
    csInf_le hbd ⟨u, hu, rfl⟩
  have hmax : rayleighMax k Γ u ≤ L + ε := by
    change sSup (trialValues Γ u) ≤ L + ε
    have hc : (fun _ : Fin (k + 1) => (1 : ℝ)) ≠ 0 := by
      intro h
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun h 0)
    refine csSup_le ⟨trialQuot Γ u (fun _ => 1), (fun _ => 1), hc, rfl⟩ ?_
    rintro r ⟨c, hc', rfl⟩
    exact hq c hc'
  unfold ε at hmax
  linarith
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem energy_nonneg (p : TrigPoly) : 0 ≤ dirichletEnergy p := by
  unfold dirichletEnergy Finsupp.sum
  refine mul_nonneg Real.pi_pos.le (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg (n + 1)) (sq_nonneg _)
theorem mass_nonneg (Γ : Set ℝ) (p : TrigPoly) : 0 ≤ bdryL2 Γ p := by
  unfold bdryL2
  exact integral_nonneg fun _ => sq_nonneg _
theorem mass_pos_iff_support (Γ : Set ℝ) (p : TrigPoly)
    (hi : IntegrableOn (fun θ => (trigEval p θ) ^ 2) Γ volume) :
    0 < bdryL2 Γ p ↔ 0 < volume (Function.support (fun θ => (trigEval p θ) ^ 2) ∩ Γ) := by
  unfold bdryL2
  exact setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun θ => sq_nonneg (trigEval p θ)) hi
theorem trigEval_scale (p : TrigPoly) {a : ℝ} (ha : a ≠ 0) (θ : ℝ) :
    trigEval (a • p) θ = a * trigEval p θ := by
  have h₁ : (a • p).1 = a • p.1 := rfl
  have h₂ : (a • p).2 = a • p.2 := rfl
  simp only [trigEval, h₁, h₂, Finsupp.sum, Finsupp.support_smul_eq ha,
    Finsupp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
theorem mass_scale (Γ : Set ℝ) (p : TrigPoly) {a : ℝ} (ha : a ≠ 0) :
    bdryL2 Γ (a • p) = a ^ 2 * bdryL2 Γ p := by
  unfold bdryL2
  simp only [trigEval_scale p ha, mul_pow]
  exact integral_const_mul _ _
private theorem scale_weighted (p : ℕ →₀ ℝ) (w : ℕ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    (a • p).sum (fun n x => w n * x ^ 2) = a ^ 2 * p.sum (fun n x => w n * x ^ 2) := by
  simp only [Finsupp.sum, Finsupp.support_smul_eq ha, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_pow]
  refine Finset.sum_congr rfl ?_
  intro n _
  exact mul_left_comm _ _ _
theorem energy_scale (p : TrigPoly) {a : ℝ} (ha : a ≠ 0) :
    dirichletEnergy (a • p) = a ^ 2 * dirichletEnergy p := by
  have h₁ : (a • p).1 = a • p.1 := rfl
  have h₂ : (a • p).2 = a • p.2 := rfl
  unfold dirichletEnergy
  rw [h₁, h₂, scale_weighted p.1 (fun n => (n : ℝ)) ha,
    scale_weighted p.2 (fun n => ((n + 1 : ℕ) : ℝ)) ha, ← mul_add, mul_left_comm]
variable {k : ℕ} {Γ : Set ℝ}
theorem trialQuot_scale (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly)
    (c : Fin (k + 1) → ℝ) {a : ℝ} (ha : a ≠ 0) :
    trialQuot Γ u (a • c) = trialQuot Γ u c := by
  have he : (∑ j, (a • c) j • u j) = a • ∑ j, c j • u j := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
  unfold trialQuot
  rw [he, energy_scale _ ha, mass_scale Γ _ ha, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
theorem trialValues_bdd_of_continuous (u : Fin (k + 1) → TrigPoly)
    (hc : ContinuousOn (trialQuot Γ u) (Metric.sphere 0 1)) :
    BddAbove (trialValues Γ u) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Fin (k + 1) → ℝ) 1).bddAbove_image hc
  refine ⟨M, ?_⟩
  rintro r ⟨c, hne, rfl⟩
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hne
  have hs : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  exact hM ⟨_, hs, trialQuot_scale Γ u c (inv_pos.mpr hp).ne'⟩
theorem rayleighMax_nonneg (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) :
    0 ≤ rayleighMax k Γ u := by
  change 0 ≤ sSup (trialValues Γ u)
  apply Real.sSup_nonneg
  rintro r ⟨c, _, rfl⟩
  exact div_nonneg (energy_nonneg _) (mass_nonneg Γ _)
theorem trialMaxima_bddBelow (k : ℕ) (Γ : Set ℝ) : BddBelow (trialMaxima k Γ) := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, rfl⟩
  exact rayleighMax_nonneg Γ u
theorem steklovEig_upper_of_trials {L : ℝ}
    (hw : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u ∧
      ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → trialQuot Γ u c ≤ L + ε) :
    steklovEig k Γ ≤ L :=
  steklovEig_upper (trialMaxima_bddBelow k Γ) hw
end SteklovOdd

namespace SteklovOdd
open Filter MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem analyticOnNhd_trigEval (p : TrigPoly) :
    AnalyticOnNhd ℝ (trigEval p) Set.univ := by
  intro x _
  have hlin (a : ℝ) : AnalyticAt ℝ (fun θ : ℝ => a * θ) x :=
    (analyticAt_const (v := a)).mul analyticAt_id
  unfold trigEval Finsupp.sum
  apply AnalyticAt.fun_add
  · apply Finset.analyticAt_fun_sum
    intro n _
    exact (analyticAt_const (v := p.1 n)).mul (Real.analyticAt_cos.comp (hlin n))
  · apply Finset.analyticAt_fun_sum
    intro n _
    exact (analyticAt_const (v := p.2 n)).mul (Real.analyticAt_sin.comp (hlin ↑(n + 1)))
theorem finite_trigEval_exceptions (p : TrigPoly) (hp : trigEval p ≠ 0) :
    (Set.Icc (0 : ℝ) (2 * Real.pi) \ Function.support (fun θ => (trigEval p θ) ^ 2)).Finite := by
  rcases (analyticOnNhd_trigEval p).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ with hz | hn
  · exact (hp (funext fun θ => hz (Set.mem_univ θ))).elim
  · apply isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
    change ∀ᶠ θ in Filter.codiscreteWithin (Set.Icc (0 : ℝ) (2 * Real.pi)),
      (trigEval p θ) ^ 2 ≠ 0
    exact (hn.mono fun _ h => pow_ne_zero 2 h).filter_mono
      (Filter.codiscreteWithin_mono (Set.subset_univ _))
theorem mass_pos_of_trigEval_ne_zero {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hpos : 0 < volume Γ)
    (p : TrigPoly) (hp : trigEval p ≠ 0) : 0 < bdryL2 Γ p := by
  let S := Function.support (fun θ => (trigEval p θ) ^ 2)
  let K := Set.Icc (0 : ℝ) (2 * Real.pi)
  have hsub : Γ ⊆ K := hΓ.trans Set.Ico_subset_Icc_self
  have hi : IntegrableOn (fun θ => (trigEval p θ) ^ 2) Γ volume :=
    ((analyticOnNhd_trigEval p).continuous.pow 2).integrableOn_Icc.mono_set hsub
  have hcover : Γ ⊆ (S ∩ Γ) ∪ (K \ S) := by
    intro θ hθ
    by_cases h : θ ∈ S
    · exact Or.inl ⟨h, hθ⟩
    · exact Or.inr ⟨hsub hθ, h⟩
  apply (mass_pos_iff_support Γ p hi).mpr
  calc
    0 < volume Γ := hpos
    _ ≤ volume ((S ∩ Γ) ∪ (K \ S)) := measure_mono hcover
    _ ≤ volume (S ∩ Γ) + volume (K \ S) := measure_union_le _ _
    _ = volume (S ∩ Γ) := by
      have hz : volume (K \ S) = 0 := (finite_trigEval_exceptions p hp).measure_zero volume
      rw [hz, add_zero]
theorem TrialInjective.transfer {k : ℕ} {Γ Δ : Set ℝ} {u : Fin (k + 1) → TrigPoly}
    (hu : TrialInjective Δ u) (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hpos : 0 < volume Γ) : TrialInjective Γ u := by
  intro c hc
  apply mass_pos_of_trigEval_ne_zero hΓ hpos
  intro hz
  have h := hu c hc
  simp [bdryL2, hz] at h
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {k : ℕ} {Γ : Set ℝ}
private theorem continuous_frequency_sum {X : Type*} [TopologicalSpace X]
    (u : Fin (k + 1) → TrigPoly) (P : TrigPoly →ₗ[ℝ] (ℕ →₀ ℝ))
    (c : X → Fin (k + 1) → ℝ) (hc : Continuous c)
    (g : ℕ → X → ℝ → ℝ) (hz : ∀ n x, g n x 0 = 0)
    (hg : ∀ n (v : X → ℝ), Continuous v → Continuous (fun x => g n x (v x))) :
    Continuous (fun x => (P (∑ j, c x j • u j)).sum (fun n a => g n x a)) := by
  let s := Finset.univ.biUnion (fun j => (P (u j)).support)
  have hs (x : X) : (P (∑ j, c x j • u j)).support ⊆ s := by
    simp only [map_sum, map_smul]
    refine Finsupp.support_finsetSum.trans ?_
    intro n hn
    obtain ⟨j, hj, hjn⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finsupp.support_smul hjn⟩
  have heq : (fun x => (P (∑ j, c x j • u j)).sum (fun n a => g n x a)) =
      (fun x => ∑ n ∈ s, g n x (P (∑ j, c x j • u j) n)) := by
    funext x
    exact Finsupp.sum_of_support_subset _ (hs x) (fun n a => g n x a) (fun n _ => hz n x)
  rw [heq]
  refine continuous_finsetSum s ?_
  intro n _
  apply hg n
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ ?_
  intro j _
  exact ((continuous_apply j).comp hc).mul continuous_const
theorem continuous_trialEnergy (u : Fin (k + 1) → TrigPoly) :
    Continuous (fun c : Fin (k + 1) → ℝ => dirichletEnergy (∑ j, c j • u j)) := by
  unfold dirichletEnergy
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · exact continuous_frequency_sum u (LinearMap.fst ℝ _ _) id continuous_id
      (fun n _ a => (n : ℝ) * a ^ 2) (by simp)
      (fun _ _ hv => continuous_const.mul (hv.pow 2))
  · exact continuous_frequency_sum u (LinearMap.snd ℝ _ _) id continuous_id
      (fun n _ b => ((n + 1 : ℕ) : ℝ) * b ^ 2) (by simp)
      (fun _ _ hv => continuous_const.mul (hv.pow 2))
theorem continuous_trialEval (u : Fin (k + 1) → TrigPoly) :
    Continuous (fun x : (Fin (k + 1) → ℝ) × ℝ => trigEval (∑ j, x.1 j • u j) x.2) := by
  unfold trigEval
  refine Continuous.add ?_ ?_
  · exact continuous_frequency_sum u (LinearMap.fst ℝ _ _) Prod.fst continuous_fst
      (fun n x a => a * Real.cos ((n : ℝ) * x.2)) (by simp)
      (fun _ _ hv => hv.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))
  · exact continuous_frequency_sum u (LinearMap.snd ℝ _ _) Prod.fst continuous_fst
      (fun n x b => b * Real.sin (((n + 1 : ℕ) : ℝ) * x.2)) (by simp)
      (fun _ _ hv => hv.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
theorem continuous_trialMass (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (u : Fin (k + 1) → TrigPoly) :
    Continuous (fun c : Fin (k + 1) → ℝ => bdryL2 Γ (∑ j, c j • u j)) := by
  have hsub : Γ ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) := hΓ.trans Set.Ico_subset_Icc_self
  have h := continuous_parametric_integral_of_continuous
    (μ := volume.restrict Γ) (s := Set.Icc (0 : ℝ) (2 * Real.pi))
    (f := fun (c : Fin (k + 1) → ℝ) (θ : ℝ) => (trigEval (∑ j, c j • u j) θ) ^ 2)
    (by
      unfold Function.uncurry
      exact (continuous_pow 2).comp (continuous_trialEval u)) isCompact_Icc
  simp only [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub] at h
  exact h
theorem continuousOn_trialQuot (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (u : Fin (k + 1) → TrigPoly) (hu : TrialInjective Γ u) :
    ContinuousOn (trialQuot Γ u) (Metric.sphere 0 1) := by
  refine (continuous_trialEnergy u).continuousOn.div (continuous_trialMass hΓ u).continuousOn ?_
  intro c hc
  refine (hu c ?_).ne'
  intro hzero
  rw [Metric.mem_sphere, hzero, dist_self] at hc
  exact zero_ne_one hc
theorem trialValues_bdd (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (u : Fin (k + 1) → TrigPoly) (hu : TrialInjective Γ u) :
    BddAbove (trialValues Γ u) :=
  trialValues_bdd_of_continuous u (continuousOn_trialQuot hΓ u hu)
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def energyPair (p v : TrigPoly) : ℝ :=
  Real.pi *
    (v.1.sum (fun n a => (n : ℝ) * (a * p.1 n)) +
      v.2.sum (fun n b => ((n + 1 : ℕ) : ℝ) * (b * p.2 n)))
theorem energyPair_self (p : TrigPoly) :
    energyPair p p = dirichletEnergy p := by
  simp only [energyPair, dirichletEnergy, Finsupp.sum, pow_two]
theorem energyPair_comm (p v : TrigPoly) :
    energyPair p v = energyPair v p := by
  have h (f g : ℕ →₀ ℝ) (w : ℕ → ℝ) :
      f.sum (fun n a => w n * (a * g n)) = g.sum (fun n a => w n * (a * f n)) := by
    refine Finsupp.sum_congr_of_eq_on_union ?_ ?_ ?_
    · intro n _
      rw [mul_comm (f n) (g n)]
    · simp
    · simp
  unfold energyPair
  rw [h v.1 p.1 (fun n => (n : ℝ)), h v.2 p.2 (fun n => ((n + 1 : ℕ) : ℝ))]
theorem energyPair_sum {k : ℕ} (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ)
    (v : TrigPoly) :
    energyPair (∑ j, c j • u j) v = ∑ j, c j * energyPair (u j) v := by
  have h (P : TrigPoly →ₗ[ℝ] (ℕ →₀ ℝ)) (f : ℕ →₀ ℝ) (w : ℕ → ℝ) :
      f.sum (fun n a => w n * (a * P (∑ j, c j • u j) n)) =
        ∑ j, c j * f.sum (fun n a => w n * (a * P (u j) n)) := by
    simp only [Finsupp.sum, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [mul_left_comm (f n) (c j), mul_left_comm (w n) (c j)]
  have h₁ := h (LinearMap.fst ℝ _ _) v.1 (fun n => (n : ℝ))
  have h₂ := h (LinearMap.snd ℝ _ _) v.2 (fun n => ((n + 1 : ℕ) : ℝ))
  simp only [LinearMap.fst_apply, LinearMap.snd_apply] at h₁ h₂
  unfold energyPair
  rw [h₁, h₂, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← mul_add, mul_left_comm]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {k : ℕ} {ρ : ℝ → ℝ}
theorem trigEval_periodic (p : TrigPoly) :
    Function.Periodic (trigEval p) (2 * Real.pi) := by
  intro x
  simp only [trigEval, mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
theorem trialColumn_integrable (hi : ∀ a b, IntervalIntegrable ρ volume a b)
    (p : TrigPoly) (a b : ℝ) :
    IntervalIntegrable (fun x => ρ x * trigEval p x) volume a b :=
  (hi a b).mul_continuousOn (analyticOnNhd_trigEval p).continuous.continuousOn
theorem trigEval_trialSum (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ) (x : ℝ) :
    trigEval (∑ j, c j • u j) x = ∑ j, c j * trigEval (u j) x := by
  have hadd (f g : ℕ →₀ ℝ) (w : ℕ → ℝ) :
      (f + g).sum (fun n a => a * w n) =
        f.sum (fun n a => a * w n) + g.sum (fun n a => a * w n) :=
    Finsupp.sum_add_index' (h := fun n a => a * w n)
      (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  let L : TrigPoly →ₗ[ℝ] ℝ :=
    { toFun := fun p => trigEval p x
      map_add' := by
        intro p q
        have h₁ : (p + q).1 = p.1 + q.1 := rfl
        have h₂ : (p + q).2 = p.2 + q.2 := rfl
        unfold trigEval
        rw [h₁, h₂, hadd p.1 q.1 (fun n => Real.cos ((n : ℝ) * x)),
          hadd p.2 q.2 (fun n => Real.sin (((n + 1 : ℕ) : ℝ) * x))]
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro a p
        change trigEval (a • p) x = a * trigEval p x
        by_cases ha : a = 0
        · subst a
          simp [trigEval]
        exact trigEval_scale p ha x }
  change L (∑ j, c j • u j) = ∑ j, c j * L (u j)
  simp only [map_sum, map_smul, smul_eq_mul]
theorem trialMoment_sum (hi : ∀ a b, IntervalIntegrable ρ volume a b)
    (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ) (a b : ℝ) :
    (∫ x in a..b, ρ x * trigEval (∑ j, c j • u j) x) =
      ∑ j, (∫ x in a..b, ρ x * trigEval (u j) x) * c j := by
  have hpoint : (fun x => ρ x * trigEval (∑ j, c j • u j) x) =
      (fun x => ∑ j, ρ x * trigEval (u j) x * c j) := by
    funext x
    rw [trigEval_trialSum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_comm (c j), mul_assoc]
  calc
    _ = ∫ x in a..b, ∑ j, ρ x * trigEval (u j) x * c j :=
      congrArg (fun f : ℝ → ℝ => ∫ x in a..b, f x) hpoint
    _ = ∑ j, ∫ x in a..b, ρ x * trigEval (u j) x * c j :=
      intervalIntegral.integral_finsetSum
        (f := fun j x => ρ x * trigEval (u j) x * c j)
        (fun j _ => (trialColumn_integrable hi (u j) a b).mul_const (c j))
    _ = _ := Finset.sum_congr rfl fun j _ =>
      intervalIntegral.integral_mul_const (c j) (fun x => ρ x * trigEval (u j) x)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def diskDensity (Γ : Set ℝ) (x : ℝ) : ℝ :=
  Γ.indicator (fun _ => (1 : ℝ)) (toIcoMod Real.two_pi_pos 0 x)
theorem diskDensity_periodic (Γ : Set ℝ) :
    Function.Periodic (diskDensity Γ) (2 * Real.pi) := by
  intro x
  unfold diskDensity
  rw [toIcoMod_add_right]
theorem diskDensity_range (Γ : Set ℝ) (x : ℝ) :
    diskDensity Γ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : toIcoMod Real.two_pi_pos 0 x ∈ Γ <;> simp [diskDensity, hx]
theorem diskDensity_eqOn (Γ : Set ℝ) :
    Set.EqOn (diskDensity Γ) (Γ.indicator (fun _ => (1 : ℝ)))
      (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro x hx
  have h : toIcoMod Real.two_pi_pos 0 x = x :=
    (toIcoMod_eq_self Real.two_pi_pos).mpr (by simpa only [zero_add] using hx)
  unfold diskDensity
  rw [h]
theorem diskDensity_integrable {Γ : Set ℝ} (hm : MeasurableSet Γ) (a b : ℝ) :
    IntervalIntegrable (diskDensity Γ) volume a b := by
  refine (diskDensity_periodic Γ).intervalIntegrable₀ Real.two_pi_pos.ne' ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le,
    integrableOn_congr_fun (diskDensity_eqOn Γ) measurableSet_Ico]
  have h : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le] at h
  exact h.indicator hm
theorem diskDensity_mul_integrable {Γ : Set ℝ} (hm : MeasurableSet Γ)
    {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun x => diskDensity Γ x * g x) volume a b :=
  (diskDensity_integrable hm a b).mul_continuousOn hg.continuousOn
theorem diskDensity_mul_integral {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * g x) = ∫ x in Γ, g x := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc]
  have he : Set.EqOn (fun x => diskDensity Γ x * g x) (Γ.indicator g)
      (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    intro x hx
    change diskDensity Γ x * g x = Γ.indicator g x
    rw [diskDensity_eqOn Γ hx]
    by_cases h : x ∈ Γ <;> simp [h]
  rw [setIntegral_congr_fun measurableSet_Ico he, setIntegral_indicator hm,
    Set.inter_eq_self_of_subset_right hΓ]
theorem diskDensity_integral {Γ : Set ℝ} {α : ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α)) (hα : 0 < α) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x) = 2 * Real.pi * α := by
  simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real, hv,
    ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos hα).le] using
    diskDensity_mul_integral hΓ hm (fun _ => (1 : ℝ))
theorem diskDensity_bdryL2 {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ) (p : TrigPoly) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * (trigEval p x) ^ 2) =
      bdryL2 Γ p :=
  diskDensity_mul_integral hΓ hm (fun x => (trigEval p x) ^ 2)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def massPair (Γ : Set ℝ) (p v : TrigPoly) : ℝ :=
  ∫ x in Γ, trigEval p x * trigEval v x
theorem massPair_self (Γ : Set ℝ) (p : TrigPoly) : massPair Γ p p = bdryL2 Γ p := by
  simp only [massPair, bdryL2, pow_two]
theorem massPair_comm (Γ : Set ℝ) (p v : TrigPoly) : massPair Γ p v = massPair Γ v p := by
  unfold massPair
  simp only [mul_comm (trigEval p _)]
theorem massPair_sum {k : ℕ} {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ) (v : TrigPoly) :
    massPair Γ (∑ j, c j • u j) v = ∑ j, c j * massPair Γ (u j) v := by
  let ρ (x : ℝ) := diskDensity Γ x * trigEval v x
  have he (p : TrigPoly) :
      (∫ x in (0 : ℝ)..2 * Real.pi, ρ x * trigEval p x) = massPair Γ p v := by
    rw [massPair_comm]
    unfold ρ massPair
    simp only [mul_assoc]
    exact diskDensity_mul_integral hΓ hm (fun x => trigEval v x * trigEval p x)
  have hi : ∀ a b, IntervalIntegrable ρ volume a b :=
    trialColumn_integrable (diskDensity_integrable hm) v
  rw [← he, trialMoment_sum hi]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [he, mul_comm]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {k : ℕ} {Γ : Set ℝ} {L : ℝ}
theorem pair_diagonal (B : TrigPoly → TrigPoly → ℝ)
    (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ)
    (hs : ∀ p v, B p v = B v p)
    (hl : ∀ v, B (∑ j, c j • u j) v = ∑ j, c j * B (u j) v)
    (ho : ∀ i j, i ≠ j → B (u i) (u j) = 0) :
    B (∑ j, c j • u j) (∑ j, c j • u j) = ∑ i, c i ^ 2 * B (u i) (u i) := by
  rw [hl]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hs (u i), hl, Finset.sum_eq_single i, pow_two, mul_assoc]
  · intro j _ hji
    rw [ho j i hji, mul_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim
def OrthogonalTrial (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) (L : ℝ) : Prop :=
  (∀ i j, i ≠ j → massPair Γ (u i) (u j) = 0) ∧
  (∀ i j, i ≠ j → energyPair (u i) (u j) = 0) ∧
  (∀ i, 0 < bdryL2 Γ (u i)) ∧
  ∀ i, dirichletEnergy (u i) ≤ L * bdryL2 Γ (u i)
theorem OrthogonalTrial.toTrial {u : Fin (k + 1) → TrigPoly}
    (h : OrthogonalTrial Γ u L) (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) :
    TrialInjective Γ u ∧ ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → trialQuot Γ u c ≤ L := by
  obtain ⟨hb, he, hp, hl⟩ := h
  have hmass (c : Fin (k + 1) → ℝ) :
      bdryL2 Γ (∑ j, c j • u j) = ∑ i, c i ^ 2 * bdryL2 Γ (u i) := by
    simpa only [massPair_self] using
      pair_diagonal (massPair Γ) u c (massPair_comm Γ) (massPair_sum hΓ hm u c) hb
  have henergy (c : Fin (k + 1) → ℝ) :
      dirichletEnergy (∑ j, c j • u j) = ∑ i, c i ^ 2 * dirichletEnergy (u i) := by
    simpa only [energyPair_self] using
      pair_diagonal energyPair u c energyPair_comm (energyPair_sum u c) he
  have hinj : TrialInjective Γ u := by
    intro c hc
    rw [hmass]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hp j).le)
      ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hi) (hp i)⟩
  refine ⟨hinj, ?_⟩
  intro c hc
  apply (div_le_iff₀ (hinj c hc)).mpr
  rw [henergy, hmass, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (hl i) (sq_nonneg _)
theorem measurableSet_symArcs (α : ℝ) (m : ℕ) : MeasurableSet (symArcs α m) := by
  have he : symArcs α m = Set.Ico (0 : ℝ) (2 * Real.pi) ∩
      ⋃ j : ℤ, {θ : ℝ | |θ - 2 * Real.pi * (j : ℝ) / (m : ℝ)| ≤ Real.pi * α / (m : ℝ)} := by
    ext x
    simp only [symArcs, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
  rw [he]
  refine measurableSet_Ico.inter (MeasurableSet.iUnion fun j => ?_)
  exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
theorem symmetric_upper_trials {α : ℝ}
    (ho : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      OrthogonalTrial (symArcs α (k + 1)) u (L + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      TrialInjective (symArcs α (k + 1)) u ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → trialQuot (symArcs α (k + 1)) u c ≤ L + ε := by
  intro ε hε
  obtain ⟨u, hu⟩ := ho ε hε
  exact ⟨u, hu.toTrial (fun _ hx => hx.1) (measurableSet_symArcs _ _)⟩
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
def arcWindow (α : ℝ) : Set ℝ :=
  {y | ∃ j : ℤ, |y - 2 * Real.pi * (j : ℝ)| ≤ Real.pi * α}
noncomputable def arcWindowDensity (α : ℝ) (y : ℝ) : ℝ :=
  (arcWindow α).indicator (fun _ => (1 : ℝ)) y
theorem arcWindowDensity_periodic (α : ℝ) :
    Function.Periodic (arcWindowDensity α) (2 * Real.pi) := by
  intro y
  have h : y + 2 * Real.pi ∈ arcWindow α ↔ y ∈ arcWindow α := by
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j - 1, ?_⟩
      rw [Int.cast_sub, Int.cast_one,
        show y - 2 * Real.pi * ((j : ℝ) - 1) =
          y + 2 * Real.pi - 2 * Real.pi * (j : ℝ) by ring]
      exact hj
    · rintro ⟨j, hj⟩
      refine ⟨j + 1, ?_⟩
      rw [Int.cast_add, Int.cast_one,
        show y + 2 * Real.pi - 2 * Real.pi * ((j : ℝ) + 1) =
          y - 2 * Real.pi * (j : ℝ) by ring]
      exact hj
  unfold arcWindowDensity
  by_cases hy : y ∈ arcWindow α
  · rw [Set.indicator_of_mem (h.mpr hy), Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem (mt h.mp hy), Set.indicator_of_notMem hy]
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
theorem diskDensity_symArcs_window (α : ℝ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    diskDensity (symArcs α m) x = arcWindowDensity α ((m : ℝ) * x) := by
  have hp : Function.Periodic (fun t : ℝ => arcWindowDensity α ((m : ℝ) * t))
      (2 * Real.pi) := by
    intro t
    change arcWindowDensity α ((m : ℝ) * (t + 2 * Real.pi)) =
      arcWindowDensity α ((m : ℝ) * t)
    rw [mul_add]
    exact (arcWindowDensity_periodic α).nat_mul m ((m : ℝ) * t)
  have he : arcWindowDensity α ((m : ℝ) * x) =
      arcWindowDensity α ((m : ℝ) * toIcoMod Real.two_pi_pos 0 x) := by
    simpa only [toIcoMod_add_toIcoDiv_zsmul] using
      hp.zsmul (toIcoDiv Real.two_pi_pos 0 x) (toIcoMod Real.two_pi_pos 0 x)
  have hy : toIcoMod Real.two_pi_pos 0 x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 x
  have h := mem_symArcs_iff_window α hm hy
  rw [he]
  unfold diskDensity arcWindowDensity
  by_cases hmem : toIcoMod Real.two_pi_pos 0 x ∈ symArcs α m
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (h.mp hmem)]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt h.mpr hmem)]
theorem diskDensity_symArcs_periodic (α : ℝ) {m : ℕ} (hm : 0 < m) :
    Function.Periodic (diskDensity (symArcs α m)) (2 * Real.pi / (m : ℝ)) := by
  intro x
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [diskDensity_symArcs_window α hm, diskDensity_symArcs_window α hm,
    mul_add, mul_div_cancel₀ _ hm'.ne']
  exact arcWindowDensity_periodic α _
theorem diskDensity_symArcs_dilate (α : ℝ) {r : ℕ} (hr : 0 < r) (x : ℝ) :
    diskDensity (symArcs α (2 * r)) x = diskDensity (symArcs α 2) ((r : ℝ) * x) := by
  rw [diskDensity_symArcs_window α (Nat.mul_pos (Nat.succ_pos 1) hr),
    diskDensity_symArcs_window α (Nat.succ_pos 1), Nat.cast_mul, mul_assoc]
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
theorem symArcs_integral_dilate (α : ℝ) {r : ℕ} (hr : 0 < r) {g : ℝ → ℝ}
    (hc : Continuous g) (hp : Function.Periodic g (2 * Real.pi)) :
    (∫ x in symArcs α (2 * r), g ((r : ℝ) * x)) = ∫ x in symArcs α 2, g x := by
  have hs (m : ℕ) : symArcs α m ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  rw [← diskDensity_mul_integral (hs (2 * r)) (measurableSet_symArcs α (2 * r))
      (fun x => g ((r : ℝ) * x)),
    ← diskDensity_mul_integral (hs 2) (measurableSet_symArcs α 2) g]
  simp_rw [diskDensity_symArcs_dilate α hr]
  exact integral_periodic_nat_dilate hr ((diskDensity_periodic (symArcs α 2)).mul hp)
    (diskDensity_mul_integrable (measurableSet_symArcs α 2) hc)
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
def modeFreq (r l : ℕ) : ℕ := (2 * l + 1) * r
theorem le_modeFreq (r l : ℕ) : r ≤ modeFreq r l :=
  Nat.le_mul_of_pos_left r (Nat.succ_pos _)
noncomputable def modeCoeffs (a : ℕ →₀ ℝ) (f : ℕ → ℕ) (g : ℝ → ℝ) : ℕ →₀ ℝ :=
  ∑ l ∈ a.support, Finsupp.single (f l) (g (a l))
noncomputable def baseMode (r : ℕ) (a : ℕ →₀ ℝ) : TrigPoly :=
  (modeCoeffs a (modeFreq r) id, 0)
noncomputable def cosMode (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) : TrigPoly :=
  (modeCoeffs a (fun l => modeFreq r l + j) (fun x => x / 2) +
    modeCoeffs a (fun l => modeFreq r l - j) (fun x => x / 2), 0)
noncomputable def sinMode (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) : TrigPoly :=
  (0, modeCoeffs a (fun l => modeFreq r l + j - 1) (fun x => x / 2) +
    modeCoeffs a (fun l => modeFreq r l - j - 1) (fun x => -(x / 2)))
theorem modeCoeffs_sum (a : ℕ →₀ ℝ) (f : ℕ → ℕ) (g : ℝ → ℝ) (w : ℕ → ℝ) :
    (modeCoeffs a f g).sum (fun n x => x * w n) =
      ∑ l ∈ a.support, g (a l) * w (f l) := by
  unfold modeCoeffs
  rw [← Finsupp.sum_finsetSum_index (h := fun n x => x * w n)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl ?_
  intro l _
  exact Finsupp.sum_single_index (h := fun n x => x * w n) (zero_mul _)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
theorem weighted_trig_block {w : ℝ → ℝ} {i j : ℕ} (hij : i ≤ j)
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (hplus : (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos (((i + j : ℕ) : ℝ) * x)) = 0 ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin (((i + j : ℕ) : ℝ) * x)) = 0)
    {D : ℝ}
    (hminus : (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos (((j - i : ℕ) : ℝ) * x)) = D ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin (((j - i : ℕ) : ℝ) * x)) = 0) :
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * (Real.cos (i * x) * Real.cos (j * x))) = D / 2 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * (Real.sin (i * x) * Real.sin (j * x))) = D / 2 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * (Real.cos (i * x) * Real.sin (j * x))) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * (Real.sin (i * x) * Real.cos (j * x))) = 0 := by
  have hc (n : ℕ) : Continuous (fun x : ℝ => Real.cos ((n : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hs (n : ℕ) : Continuous (fun x : ℝ => Real.sin ((n : ℝ) * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcc := (hi 0 (2 * Real.pi)).mul_continuousOn ((hc i).mul (hc j)).continuousOn
  have hss := (hi 0 (2 * Real.pi)).mul_continuousOn ((hs i).mul (hs j)).continuousOn
  have hcs := (hi 0 (2 * Real.pi)).mul_continuousOn ((hc i).mul (hs j)).continuousOn
  have hsc := (hi 0 (2 * Real.pi)).mul_continuousOn ((hs i).mul (hc j)).continuousOn
  have pc := intervalIntegral.integral_sub hcc hss
  have ps := intervalIntegral.integral_add hsc hcs
  have mc := intervalIntegral.integral_add hcc hss
  have ms := intervalIntegral.integral_sub hcs hsc
  have e₁ (x : ℝ) : w x * Real.cos (((i + j : ℕ) : ℝ) * x) =
      w x * (Real.cos (i * x) * Real.cos (j * x)) - w x * (Real.sin (i * x) * Real.sin (j * x)) := by
    rw [Nat.cast_add, add_mul, Real.cos_add, mul_sub]
  have e₂ (x : ℝ) : w x * Real.sin (((i + j : ℕ) : ℝ) * x) =
      w x * (Real.sin (i * x) * Real.cos (j * x)) + w x * (Real.cos (i * x) * Real.sin (j * x)) := by
    rw [Nat.cast_add, add_mul, Real.sin_add]
    ring
  have e₃ (x : ℝ) : w x * Real.cos (((j - i : ℕ) : ℝ) * x) =
      w x * (Real.cos (i * x) * Real.cos (j * x)) + w x * (Real.sin (i * x) * Real.sin (j * x)) := by
    rw [Nat.cast_sub hij, sub_mul, Real.cos_sub]
    ring
  have e₄ (x : ℝ) : w x * Real.sin (((j - i : ℕ) : ℝ) * x) =
      w x * (Real.cos (i * x) * Real.sin (j * x)) - w x * (Real.sin (i * x) * Real.cos (j * x)) := by
    rw [Nat.cast_sub hij, sub_mul, Real.sin_sub]
    ring
  obtain ⟨hp₁, hp₂⟩ := hplus
  obtain ⟨hm₁, hm₂⟩ := hminus
  simp only [e₁] at hp₁
  simp only [e₂] at hp₂
  simp only [e₃] at hm₁
  simp only [e₄] at hm₂
  have c₁ := pc.symm.trans hp₁
  have c₂ := ps.symm.trans hp₂
  have c₃ := mc.symm.trans hm₁
  have c₄ := ms.symm.trans hm₂
  simp only [Pi.mul_apply] at c₁ c₂ c₃ c₄
  exact ⟨by linarith only [c₁, c₃], by linarith only [c₁, c₃],
    by linarith only [c₂, c₄], by linarith only [c₂, c₄]⟩
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem eval_baseMode (r : ℕ) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode r a) x =
      ∑ l ∈ a.support, a l * Real.cos ((modeFreq r l : ℝ) * x) := by
  simp only [trigEval, baseMode, Finsupp.sum_zero_index, add_zero]
  exact modeCoeffs_sum a (modeFreq r) id (fun n => Real.cos ((n : ℝ) * x))
theorem eval_baseMode_dilate (r : ℕ) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode r a) x = trigEval (baseMode 1 a) (r * x) := by
  simp only [eval_baseMode, modeFreq, Nat.mul_one, Nat.cast_mul, mul_assoc]
theorem eval_baseMode_anti {r : ℕ} (hr : 0 < r) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode r a) (x + 2 * Real.pi / ((2 * r : ℕ) : ℝ)) =
      -trigEval (baseMode r a) x := by
  rw [eval_baseMode, eval_baseMode, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have he : (modeFreq r l : ℝ) * (x + 2 * Real.pi / ((2 * r : ℕ) : ℝ)) =
      (modeFreq r l : ℝ) * x + Real.pi + l * (2 * Real.pi) := by
    simp only [modeFreq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, mul_neg]
private theorem weighted_add (f g : ℕ →₀ ℝ) (w : ℕ → ℝ) :
    (f + g).sum (fun n a => a * w n) =
      f.sum (fun n a => a * w n) + g.sum (fun n a => a * w n) :=
  Finsupp.sum_add_index' (h := fun n a => a * w n)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
theorem eval_cosMode {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (cosMode r a j) x = trigEval (baseMode r a) x * Real.cos (j * x) := by
  rw [eval_baseMode]
  simp only [trigEval, cosMode, Finsupp.sum_zero_index, add_zero]
  let w : ℕ → ℝ := fun n => Real.cos ((n : ℝ) * x)
  rw [weighted_add _ _ w, modeCoeffs_sum, modeCoeffs_sum, ← Finset.sum_add_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro l _
  unfold w
  rw [Nat.cast_add, Nat.cast_sub (hj.le.trans (le_modeFreq r l)), add_mul, sub_mul,
    Real.cos_add, Real.cos_sub]
  ring
theorem eval_sinMode {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (sinMode r a j) x = trigEval (baseMode r a) x * Real.sin (j * x) := by
  rw [eval_baseMode]
  simp only [trigEval, sinMode, Finsupp.sum_zero_index, zero_add]
  let w : ℕ → ℝ := fun n => Real.sin (((n + 1 : ℕ) : ℝ) * x)
  rw [weighted_add _ _ w, modeCoeffs_sum, modeCoeffs_sum, ← Finset.sum_add_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro l _
  have h := hj.trans_le (le_modeFreq r l)
  have he₁ : 1 ≤ modeFreq r l + j := by omega
  have he₂ : 1 ≤ modeFreq r l - j := by omega
  unfold w
  rw [Nat.sub_add_cancel he₁, Nat.sub_add_cancel he₂, Nat.cast_add, Nat.cast_sub h.le,
    add_mul, sub_mul, Real.sin_add, Real.sin_sub]
  ring
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def oneMode : TrigPoly := (Finsupp.single 0 1, 0)
theorem eval_oneMode (x : ℝ) : trigEval oneMode x = 1 := by
  simp [trigEval, oneMode]
theorem energyPair_oneMode (p : TrigPoly) : energyPair oneMode p = 0 := by
  rw [energyPair_comm]
  simp [energyPair, oneMode]
theorem energy_oneMode : dirichletEnergy oneMode = 0 := by
  rw [← energyPair_self, energyPair_oneMode]
theorem mass_oneMode_pos {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {p : TrigPoly} (hp : 0 < bdryL2 Γ p) : 0 < bdryL2 Γ oneMode := by
  have hpos : 0 < volume Γ := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have hr : volume.restrict Γ = 0 := Measure.restrict_eq_zero.mpr hz
    simp [bdryL2, hr] at hp
  apply mass_pos_of_trigEval_ne_zero hΓ hpos
  intro h
  exact one_ne_zero ((eval_oneMode 0).symm.trans (congrFun h 0))
private theorem massPair_oneMode_integral (α : ℝ) (m : ℕ) (p : TrigPoly) :
    massPair (symArcs α m) oneMode p =
      ∫ x in (0 : ℝ)..2 * Real.pi, diskDensity (symArcs α m) x * trigEval p x := by
  have hs : symArcs α m ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  rw [diskDensity_mul_integral hs (measurableSet_symArcs α m) (trigEval p)]
  simp only [massPair, eval_oneMode, one_mul]
private theorem oneMode_moments (α : ℝ) {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi,
      diskDensity (symArcs α (2 * r)) x * trigEval (baseMode r a) x * Real.cos (j * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi,
      diskDensity (symArcs α (2 * r)) x * trigEval (baseMode r a) x * Real.sin (j * x)) = 0 := by
  have hr : 0 < r := (Nat.zero_le j).trans_lt hj
  have hm : 0 < 2 * r := Nat.mul_pos (Nat.succ_pos 1) hr
  have he : Even (2 * r) := ⟨r, two_mul r⟩
  have hi := trialColumn_integrable (diskDensity_integrable (measurableSet_symArcs α (2 * r)))
    (baseMode r a)
  refine weighted_antitrig_zero hm hi ?_ he (mul_lt_mul_of_pos_left hj (Nat.succ_pos 1))
  intro x
  simp only [diskDensity_symArcs_periodic α hm x, eval_baseMode_anti hr a x, mul_neg]
theorem massPair_oneMode_baseMode (α : ℝ) {r : ℕ} (hr : 0 < r) (a : ℕ →₀ ℝ) :
    massPair (symArcs α (2 * r)) oneMode (baseMode r a) = 0 := by
  rw [massPair_oneMode_integral]
  simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] using (oneMode_moments α hr a).1
theorem massPair_oneMode_cosMode (α : ℝ) {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) :
    massPair (symArcs α (2 * r)) oneMode (cosMode r a j) = 0 := by
  rw [massPair_oneMode_integral]
  simp only [eval_cosMode hj a]
  simpa only [mul_assoc] using (oneMode_moments α hj a).1
theorem massPair_oneMode_sinMode (α : ℝ) {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) :
    massPair (symArcs α (2 * r)) oneMode (sinMode r a j) = 0 := by
  rw [massPair_oneMode_integral]
  simp only [eval_sinMode hj a]
  simpa only [mul_assoc] using (oneMode_moments α hj a).2
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def oddCosQuot (α : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  dirichletEnergy (baseMode 1 a) / bdryL2 (symArcs α 2) (baseMode 1 a)
def oddCosValues (α : ℝ) : Set ℝ :=
  {q | ∃ a : ℕ →₀ ℝ, 0 < bdryL2 (symArcs α 2) (baseMode 1 a) ∧ q = oddCosQuot α a}
noncomputable def oddCosInf (α : ℝ) : ℝ := sInf (oddCosValues α)
theorem volume_two_arcs_pos {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < volume (symArcs α 2) := by
  have hpos : 0 < Real.pi * α / 2 := div_pos (mul_pos Real.pi_pos ha.1) zero_lt_two
  have hsub : Set.Ioo (0 : ℝ) (Real.pi * α / 2) ⊆ symArcs α 2 := by
    intro x hx
    have hlt : Real.pi * α < Real.pi * 1 := mul_lt_mul_of_pos_left ha.2 Real.pi_pos
    have hbound : Real.pi * α / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
    refine ⟨⟨hx.1.le, hx.2.trans hbound⟩, (0 : ℤ), ?_⟩
    simpa only [Int.cast_zero, mul_zero, zero_div, sub_zero, abs_of_pos hx.1,
      Nat.cast_ofNat] using hx.2.le
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr hpos
theorem oddCos_single_mass_pos {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bdryL2 (symArcs α 2) (baseMode 1 (Finsupp.single 0 1)) := by
  apply mass_pos_of_trigEval_ne_zero (Γ := symArcs α 2) (fun _ hx => hx.1)
    (volume_two_arcs_pos ha)
  intro hz
  have h : trigEval (baseMode 1 (Finsupp.single 0 1)) 0 = 1 := by
    simp [baseMode, modeCoeffs, trigEval, Finsupp.sum]
  exact one_ne_zero (h.symm.trans (congrFun hz 0))
theorem oddCosValues_nonempty {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    (oddCosValues α).Nonempty :=
  ⟨oddCosQuot α (Finsupp.single 0 1), Finsupp.single 0 1, oddCos_single_mass_pos ha, rfl⟩
theorem oddCosQuot_nonneg (α : ℝ) (a : ℕ →₀ ℝ) : 0 ≤ oddCosQuot α a :=
  div_nonneg (energy_nonneg _) (mass_nonneg _ _)
theorem exists_oddCosQuot_lt {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {L : ℝ} (h : oddCosInf α < L) :
    ∃ a : ℕ →₀ ℝ, 0 < bdryL2 (symArcs α 2) (baseMode 1 a) ∧ oddCosQuot α a < L := by
  obtain ⟨q, ⟨a, hp, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (oddCosValues_nonempty ha) h
  exact ⟨a, hp, hq⟩
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {r i j : ℕ}
theorem mass_baseMode_dilate (α : ℝ) (hr : 0 < r) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α (2 * r)) (baseMode r a) = bdryL2 (symArcs α 2) (baseMode 1 a) := by
  let g (x : ℝ) := (trigEval (baseMode 1 a) x) ^ 2
  have hc : Continuous g := (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hp : Function.Periodic g (2 * Real.pi) := by
    intro x
    simp only [g, trigEval_periodic (baseMode 1 a) x]
  unfold bdryL2
  simp only [eval_baseMode_dilate r]
  exact symArcs_integral_dilate α hr hc hp
private theorem weighted_mode_pair {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {p u v : TrigPoly} {f g : ℝ → ℝ}
    (hf : ∀ x, trigEval u x = trigEval p x * f x)
    (hg : ∀ x, trigEval v x = trigEval p x * g x) :
    massPair Γ u v = ∫ x in (0 : ℝ)..2 * Real.pi,
      (diskDensity Γ x * (trigEval p x) ^ 2) * (f x * g x) := by
  unfold massPair
  rw [← diskDensity_mul_integral hΓ hm (fun x => trigEval u x * trigEval v x)]
  apply congrArg (fun h : ℝ → ℝ => ∫ x in (0 : ℝ)..2 * Real.pi, h x)
  funext x
  rw [hf, hg]
  ring
theorem mode_mass_block (α : ℝ) (hij : i ≤ j) (hj : 0 < j) (hjr : j < r)
    (a : ℕ →₀ ℝ) :
    let Γ := symArcs α (2 * r)
    let D := if i = j then bdryL2 Γ (baseMode r a) else 0
    massPair Γ (cosMode r a i) (cosMode r a j) = D / 2 ∧
    massPair Γ (sinMode r a i) (sinMode r a j) = D / 2 ∧
    massPair Γ (cosMode r a i) (sinMode r a j) = 0 ∧
    massPair Γ (sinMode r a i) (cosMode r a j) = 0 := by
  intro Γ D
  let p := baseMode r a
  let w (x : ℝ) := diskDensity Γ x * (trigEval p x) ^ 2
  have hr := hj.trans hjr
  have hm : 0 < 2 * r := by omega
  have hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hg : MeasurableSet Γ := measurableSet_symArcs _ _
  have hw : ∀ a b, IntervalIntegrable w volume a b :=
    diskDensity_mul_integrable hg
      (show Continuous (fun x => (trigEval p x) ^ 2) from
        (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous)
  have hp : Function.Periodic w (2 * Real.pi / ((2 * r : ℕ) : ℝ)) := by
    intro x
    unfold w p Γ
    rw [diskDensity_symArcs_periodic α hm x, eval_baseMode_anti hr, neg_sq]
  have hplus := weighted_trig_zero hm hw hp (n := i + j) (by omega) (by omega)
  have hminus :
      (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos (((j - i : ℕ) : ℝ) * x)) = D ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin (((j - i : ℕ) : ℝ) * x)) = 0 := by
    by_cases h : i = j
    · simp only [D, h, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul,
        Real.cos_zero, Real.sin_zero, mul_one, mul_zero, intervalIntegral.integral_zero,
        and_true]
      exact diskDensity_bdryL2 hΓ hg p
    · unfold D
      rw [if_neg h]
      exact weighted_trig_zero hm hw hp (by omega) (by omega)
  have hir := hij.trans_lt hjr
  rw [weighted_mode_pair hΓ hg (eval_cosMode hir a) (eval_cosMode hjr a),
    weighted_mode_pair hΓ hg (eval_sinMode hir a) (eval_sinMode hjr a),
    weighted_mode_pair hΓ hg (eval_cosMode hir a) (eval_sinMode hjr a),
    weighted_mode_pair hΓ hg (eval_sinMode hir a) (eval_cosMode hjr a)]
  exact weighted_trig_block hij hw hplus hminus
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {r i j d l n : ℕ}
private def inBand (r l n : ℕ) : Prop :=
  modeFreq r l ≤ n + r ∧ n < modeFreq r l + r
private theorem band_base (hr : 0 < r) (l : ℕ) : inBand r l (modeFreq r l) := by
  unfold inBand
  omega
private theorem band_plus (hj : j < r) (hd : d ≤ 1) (l : ℕ) :
    inBand r l (modeFreq r l + j - d) := by
  unfold inBand
  omega
private theorem band_minus (hj : j < r) (hd : d ≤ 1) (l : ℕ) :
    inBand r l (modeFreq r l - j - d) := by
  unfold inBand
  omega
private theorem band_gap {m : ℕ} (h : l < m) :
    modeFreq r l + 2 * r ≤ modeFreq r m := by
  unfold modeFreq
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
private theorem band_unique {m : ℕ} (h : inBand r l n) (h' : inBand r m n) : l = m := by
  unfold inBand at h h'
  rcases lt_trichotomy l m with hlt | heq | hgt
  · have := band_gap (r := r) hlt
    omega
  · exact heq
  · have := band_gap (r := r) hgt
    omega
private theorem coeff_in_band {a : ℕ →₀ ℝ} {f : ℕ → ℕ} (g : ℝ → ℝ)
    (hf : ∀ t, inBand r t (f t)) (hn : inBand r l n) (hl : l ∈ a.support) :
    modeCoeffs a f g n = if f l = n then g (a l) else 0 := by
  rw [modeCoeffs, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem l hl]
  · exact Finsupp.single_apply
  · intro t _ ht
    apply Finsupp.single_eq_of_ne
    intro he
    exact ht (band_unique (hf t) (he ▸ hn))
private theorem sideband_values {a : ℕ →₀ ℝ} (g h : ℝ → ℝ)
    (hi : 0 < i) (hir : i < r) (hj : 0 < j) (hjr : j < r) (hd : d ≤ 1)
    (hl : l ∈ a.support) :
    let b := modeCoeffs a (fun t => modeFreq r t + i - d) g +
      modeCoeffs a (fun t => modeFreq r t - i - d) h
    b (modeFreq r l + j - d) = (if i = j then g (a l) else 0) ∧
      b (modeFreq r l - j - d) = (if i = j then h (a l) else 0) := by
  have hr := le_modeFreq r l
  have e₁ : modeFreq r l + i - d = modeFreq r l + j - d ↔ i = j := by omega
  have e₂ : modeFreq r l - i - d = modeFreq r l - j - d ↔ i = j := by omega
  have ne₁ : modeFreq r l + i - d ≠ modeFreq r l - j - d := by omega
  have ne₂ : modeFreq r l - i - d ≠ modeFreq r l + j - d := by omega
  constructor
  · rw [Finsupp.add_apply, coeff_in_band g (band_plus hir hd) (band_plus hjr hd l) hl,
      coeff_in_band h (band_minus hir hd) (band_plus hjr hd l) hl]
    simp only [e₁, if_neg ne₂, add_zero]
  · rw [Finsupp.add_apply, coeff_in_band g (band_plus hir hd) (band_minus hjr hd l) hl,
      coeff_in_band h (band_minus hir hd) (band_minus hjr hd l) hl]
    simp only [e₂, if_neg ne₁, zero_add]
private theorem weighted_modes (a : ℕ →₀ ℝ) (f : ℕ → ℕ) (g : ℝ → ℝ) (w v : ℕ → ℝ) :
    (modeCoeffs a f g).sum (fun n x => w n * (x * v n)) =
      ∑ l ∈ a.support, w (f l) * (g (a l) * v (f l)) := by
  unfold modeCoeffs
  rw [← Finsupp.sum_finsetSum_index (h := fun n (x : ℝ) => w n * (x * v n))
    (by simp) (by intros; rw [add_mul, mul_add])]
  refine Finset.sum_congr rfl ?_
  intro t _
  exact Finsupp.sum_single_index (h := fun n (x : ℝ) => w n * (x * v n)) (by simp)
private theorem weighted_sides (a : ℕ →₀ ℝ) (f f' : ℕ → ℕ) (g g' : ℝ → ℝ) (w v : ℕ → ℝ) :
    (modeCoeffs a f g + modeCoeffs a f' g').sum (fun n x => w n * (x * v n)) =
      ∑ l ∈ a.support, (w (f l) * (g (a l) * v (f l)) +
        w (f' l) * (g' (a l) * v (f' l))) := by
  rw [Finsupp.sum_add_index' (h := fun n (x : ℝ) => w n * (x * v n))
    (by simp) (by intros; rw [add_mul, mul_add]), weighted_modes, weighted_modes,
    Finset.sum_add_distrib]
private theorem pair_base (p : TrigPoly) (r : ℕ) (a : ℕ →₀ ℝ) :
    energyPair p (baseMode r a) = Real.pi *
      ∑ l ∈ a.support, (modeFreq r l : ℝ) * (a l * p.1 (modeFreq r l)) := by
  simp only [energyPair, baseMode, Finsupp.sum_zero_index, add_zero]
  exact congrArg (Real.pi * ·) (weighted_modes a (modeFreq r) id (fun n => (n : ℝ)) p.1)
private theorem pair_cos (p : TrigPoly) (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) :
    energyPair p (cosMode r a j) = Real.pi *
      ∑ l ∈ a.support, ((((modeFreq r l + j : ℕ) : ℝ) * (a l / 2 * p.1 (modeFreq r l + j))) +
        ((modeFreq r l - j : ℕ) : ℝ) * (a l / 2 * p.1 (modeFreq r l - j))) := by
  simp only [energyPair, cosMode, Finsupp.sum_zero_index, add_zero]
  exact congrArg (Real.pi * ·) (weighted_sides a (fun t => modeFreq r t + j)
    (fun t => modeFreq r t - j) (fun x => x / 2) (fun x => x / 2) (fun n => (n : ℝ)) p.1)
private theorem pair_sin (p : TrigPoly) (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) :
    energyPair p (sinMode r a j) = Real.pi *
      ∑ l ∈ a.support,
        (((modeFreq r l + j - 1 + 1 : ℕ) : ℝ) * (a l / 2 * p.2 (modeFreq r l + j - 1)) +
         ((modeFreq r l - j - 1 + 1 : ℕ) : ℝ) * (-(a l / 2) * p.2 (modeFreq r l - j - 1))) := by
  simp only [energyPair, sinMode, Finsupp.sum_zero_index, zero_add]
  exact congrArg (Real.pi * ·) (weighted_sides a (fun t => modeFreq r t + j - 1)
    (fun t => modeFreq r t - j - 1) (fun x => x / 2) (fun x => -(x / 2))
    (fun n => ((n + 1 : ℕ) : ℝ)) p.2)
private theorem cos_values {a : ℕ →₀ ℝ} (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hl : l ∈ a.support) :
    (cosMode r a i).1 (modeFreq r l + j) = (if i = j then a l / 2 else 0) ∧
    (cosMode r a i).1 (modeFreq r l - j) = (if i = j then a l / 2 else 0) := by
  simpa only [cosMode, Nat.sub_zero] using
    sideband_values (fun x => x / 2) (fun x => x / 2) hi hir hj hjr (d := 0) (by decide) hl
private theorem sin_values {a : ℕ →₀ ℝ} (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hl : l ∈ a.support) :
    (sinMode r a i).2 (modeFreq r l + j - 1) = (if i = j then a l / 2 else 0) ∧
    (sinMode r a i).2 (modeFreq r l - j - 1) = (if i = j then -(a l / 2) else 0) :=
  sideband_values (fun x => x / 2) (fun x => -(x / 2)) hi hir hj hjr (d := 1) le_rfl hl
theorem energy_baseMode_formula (hr : 0 < r) (a : ℕ →₀ ℝ) :
    dirichletEnergy (baseMode r a) = Real.pi *
      ∑ l ∈ a.support, (modeFreq r l : ℝ) * (a l) ^ 2 := by
  rw [← energyPair_self, pair_base]
  refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
  intro t ht
  have he : (baseMode r a).1 (modeFreq r t) = a t := by
    change modeCoeffs a (modeFreq r) id (modeFreq r t) = a t
    simpa using coeff_in_band id (band_base hr) (band_base hr t) ht
  rw [he, pow_two]
theorem energy_baseMode (hr : 0 < r) (a : ℕ →₀ ℝ) :
    dirichletEnergy (baseMode r a) = (r : ℝ) * dirichletEnergy (baseMode 1 a) := by
  rw [energy_baseMode_formula hr, energy_baseMode_formula (by decide : 0 < 1),
    mul_left_comm (r : ℝ) Real.pi, Finset.mul_sum (s := a.support) (a := (r : ℝ))]
  refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
  intro t _
  simp only [modeFreq, mul_one, Nat.cast_mul]
  ring
theorem energy_cosMode (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    dirichletEnergy (cosMode r a j) = dirichletEnergy (baseMode r a) / 2 := by
  rw [← energyPair_self, pair_cos, energy_baseMode_formula (hj.trans hjr),
    mul_div_assoc, Finset.sum_div]
  refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
  intro t ht
  obtain ⟨hp, hm⟩ := cos_values hj hjr hj hjr ht
  rw [if_pos (rfl : j = j)] at hp hm
  rw [hp, hm]
  rw [Nat.cast_add, Nat.cast_sub (hjr.le.trans (le_modeFreq r t))]
  ring
theorem energy_sinMode (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    dirichletEnergy (sinMode r a j) = dirichletEnergy (baseMode r a) / 2 := by
  rw [← energyPair_self, pair_sin, energy_baseMode_formula (hj.trans hjr),
    mul_div_assoc, Finset.sum_div]
  refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
  intro t ht
  obtain ⟨hp, hm⟩ := sin_values hj hjr hj hjr ht
  have hr := le_modeFreq r t
  have h₁ : 1 ≤ modeFreq r t + j := by omega
  have h₂ : 1 ≤ modeFreq r t - j := by omega
  rw [if_pos (rfl : j = j)] at hp hm
  rw [hp, hm]
  rw [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂,
    Nat.cast_add, Nat.cast_sub (hjr.le.trans hr)]
  ring
theorem energyPair_baseMode_cosMode (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    energyPair (baseMode r a) (cosMode r a j) = 0 := by
  rw [pair_cos]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
  intro t ht
  have h := band_base (hj.trans hjr)
  have he₁ := coeff_in_band id h (band_plus hjr (d := 0) (by decide) t) ht
  have he₂ := coeff_in_band id h (band_minus hjr (d := 0) (by decide) t) ht
  have hr := le_modeFreq r t
  have h₁ : modeFreq r t ≠ modeFreq r t + j := by omega
  have h₂ : modeFreq r t ≠ modeFreq r t - j := by omega
  simp only [Nat.sub_zero, if_neg h₁, if_neg h₂] at he₁ he₂
  simp only [baseMode, he₁, he₂, mul_zero, add_zero]
theorem energyPair_cosMode_cosMode (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hne : i ≠ j) (a : ℕ →₀ ℝ) :
    energyPair (cosMode r a i) (cosMode r a j) = 0 := by
  rw [pair_cos]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
  intro t ht
  obtain ⟨hp, hm⟩ := cos_values hi hir hj hjr ht
  simp only [hp, hm, if_neg hne, mul_zero, add_zero]
theorem energyPair_sinMode_sinMode (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hne : i ≠ j) (a : ℕ →₀ ℝ) :
    energyPair (sinMode r a i) (sinMode r a j) = 0 := by
  rw [pair_sin]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
  intro t ht
  obtain ⟨hp, hm⟩ := sin_values hi hir hj hjr ht
  simp only [hp, hm, if_neg hne, mul_zero, add_zero]
theorem energyPair_baseMode_sinMode (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) :
    energyPair (baseMode r a) (sinMode r a j) = 0 := by
  simp [pair_sin, baseMode]
theorem energyPair_cosMode_sinMode (r : ℕ) (a : ℕ →₀ ℝ) (i j : ℕ) :
    energyPair (cosMode r a i) (sinMode r a j) = 0 := by
  simp [pair_sin, cosMode]
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {r i j k : ℕ} {Γ : Set ℝ} {p v : TrigPoly}
def PairZero (Γ : Set ℝ) (p v : TrigPoly) : Prop :=
  massPair Γ p v = 0 ∧ energyPair p v = 0
theorem PairZero.symm (h : PairZero Γ p v) : PairZero Γ v p := by
  unfold PairZero
  rw [massPair_comm, energyPair_comm]
  exact h
theorem base_shift_orthogonal (α : ℝ) (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    PairZero (symArcs α (2 * r)) (baseMode r a) (cosMode r a j) ∧
    PairZero (symArcs α (2 * r)) (baseMode r a) (sinMode r a j) := by
  have hc := mode_mass_block α (Nat.zero_le j) hj hjr a
  have hzero (x : ℝ) : trigEval (cosMode r a 0) x = trigEval (baseMode r a) x := by
    rw [eval_cosMode (hj.trans hjr), Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have h (u : TrigPoly) : massPair (symArcs α (2 * r)) (cosMode r a 0) u =
      massPair (symArcs α (2 * r)) (baseMode r a) u := by
    simp only [massPair, hzero]
  simp only [h, if_neg hj.ne, zero_div] at hc
  exact ⟨⟨hc.1, energyPair_baseMode_cosMode hj hjr a⟩,
    ⟨hc.2.2.1, energyPair_baseMode_sinMode r a j⟩⟩
theorem same_shift_mass (α : ℝ) (hi : 0 < i) (hir : i < r) (a : ℕ →₀ ℝ) :
    let Γ := symArcs α (2 * r)
    bdryL2 Γ (cosMode r a i) = bdryL2 Γ (baseMode r a) / 2 ∧
      bdryL2 Γ (sinMode r a i) = bdryL2 Γ (baseMode r a) / 2 := by
  have h := mode_mass_block α (le_refl i) hi hir a
  simpa only [massPair_self, ↓reduceIte] using And.intro h.1 h.2.1
theorem distinct_shift_orthogonal (α : ℝ) (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hne : i ≠ j) (a : ℕ →₀ ℝ) :
    let Γ := symArcs α (2 * r)
    PairZero Γ (cosMode r a i) (cosMode r a j) ∧
      PairZero Γ (sinMode r a i) (sinMode r a j) := by
  refine ⟨⟨?_, energyPair_cosMode_cosMode hi hir hj hjr hne a⟩,
    ⟨?_, energyPair_sinMode_sinMode hi hir hj hjr hne a⟩⟩
  · rcases le_total i j with hij | hji
    · simpa only [if_neg hne, zero_div] using (mode_mass_block α hij hj hjr a).1
    · rw [massPair_comm]
      simpa only [if_neg hne.symm, zero_div] using (mode_mass_block α hji hi hir a).1
  · rcases le_total i j with hij | hji
    · simpa only [if_neg hne, zero_div] using (mode_mass_block α hij hj hjr a).2.1
    · rw [massPair_comm]
      simpa only [if_neg hne.symm, zero_div] using (mode_mass_block α hji hi hir a).2.1
theorem mixed_shift_orthogonal (α : ℝ) (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    PairZero (symArcs α (2 * r)) (cosMode r a i) (sinMode r a j) := by
  refine ⟨?_, energyPair_cosMode_sinMode r a i j⟩
  rcases le_total i j with hij | hji
  · exact (mode_mass_block α hij hj hjr a).2.2.1
  · rw [massPair_comm]
    exact (mode_mass_block α hji hi hir a).2.2.2
abbrev ModeIndex (r : ℕ) := Option (Option (Fin (r - 1) ⊕ Fin (r - 1)))
theorem card_modeIndex (hr : 0 < r) : Fintype.card (ModeIndex r) = 2 * r := by
  simp only [ModeIndex, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega
noncomputable def realMode (r : ℕ) (a : ℕ →₀ ℝ) : ModeIndex r → TrigPoly
  | none => oneMode
  | some none => baseMode r a
  | some (some (.inl i)) => cosMode r a (i.val + 1)
  | some (some (.inr i)) => sinMode r a (i.val + 1)
private theorem shift_lt (i : Fin (r - 1)) : i.val + 1 < r := by omega
theorem realMode_orthogonal (α : ℝ) (hr : 0 < r) (a : ℕ →₀ ℝ)
    (x y : ModeIndex r) (hne : x ≠ y) :
    PairZero (symArcs α (2 * r)) (realMode r a x) (realMode r a y) := by
  have h₀ (z : Option (Fin (r - 1) ⊕ Fin (r - 1))) :
      PairZero (symArcs α (2 * r)) oneMode (realMode r a (some z)) := by
    refine ⟨?_, energyPair_oneMode _⟩
    rcases z with _ | (i | j)
    · exact massPair_oneMode_baseMode α hr a
    · exact massPair_oneMode_cosMode α (shift_lt i) a
    · exact massPair_oneMode_sinMode α (shift_lt j) a
  have h₁ (z : Fin (r - 1) ⊕ Fin (r - 1)) :
      PairZero (symArcs α (2 * r)) (baseMode r a) (realMode r a (some (some z))) := by
    rcases z with i | i
    · exact (base_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) a).1
    · exact (base_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) a).2
  rcases x with _ | x <;> rcases y with _ | y
  · exact (hne rfl).elim
  · exact h₀ y
  · exact (h₀ x).symm
  rcases x with _ | x <;> rcases y with _ | y
  · exact (hne rfl).elim
  · exact h₁ y
  · exact (h₁ x).symm
  rcases x with i | i <;> rcases y with j | j
  · have h : i.val + 1 ≠ j.val + 1 := fun e => hne (by rw [show i = j from Fin.ext (Nat.add_right_cancel e)])
    exact (distinct_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) (Nat.succ_pos _)
      (shift_lt j) h a).1
  · exact mixed_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) (Nat.succ_pos _) (shift_lt j) a
  · exact (mixed_shift_orthogonal α (Nat.succ_pos _) (shift_lt j) (Nat.succ_pos _) (shift_lt i) a).symm
  · have h : i.val + 1 ≠ j.val + 1 := fun e => hne (by rw [show i = j from Fin.ext (Nat.add_right_cancel e)])
    exact (distinct_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) (Nat.succ_pos _)
      (shift_lt j) h a).2
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {α L : ℝ} {a : ℕ →₀ ℝ} {k r : ℕ}
theorem realMode_diagonal (hr : 0 < r)
    (hp : 0 < bdryL2 (symArcs α 2) (baseMode 1 a))
    (hL : (r : ℝ) * oddCosQuot α a ≤ L) (x : ModeIndex r) :
    let Γ := symArcs α (2 * r)
    let p := realMode r a x
    0 < bdryL2 Γ p ∧ dirichletEnergy p ≤ L * bdryL2 Γ p := by
  let Γ := symArcs α (2 * r)
  have hmass : 0 < bdryL2 Γ (baseMode r a) := by
    unfold Γ
    rwa [mass_baseMode_dilate α hr]
  have hbase : dirichletEnergy (baseMode r a) ≤ L * bdryL2 Γ (baseMode r a) := by
    unfold Γ
    rw [energy_baseMode hr, mass_baseMode_dilate α hr]
    apply (div_le_iff₀ hp).mp
    rw [mul_div_assoc]
    exact hL
  have hL₀ : 0 ≤ L := (mul_nonneg (Nat.cast_nonneg r) (oddCosQuot_nonneg α a)).trans hL
  have hh : dirichletEnergy (baseMode r a) / 2 ≤ L * (bdryL2 Γ (baseMode r a) / 2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase zero_le_two
  rcases x with _ | (_ | (i | i))
  · have h₁ := mass_oneMode_pos (Γ := Γ) (fun _ hx => hx.1) hmass
    exact ⟨h₁, energy_oneMode.le.trans (mul_nonneg hL₀ h₁.le)⟩
  · exact ⟨hmass, hbase⟩
  · have hi : i.val + 1 < r := by omega
    change 0 < bdryL2 Γ (cosMode r a (i.val + 1)) ∧
      dirichletEnergy (cosMode r a (i.val + 1)) ≤ L * bdryL2 Γ (cosMode r a (i.val + 1))
    unfold Γ
    rw [(same_shift_mass α (Nat.succ_pos _) hi a).1, energy_cosMode (Nat.succ_pos _) hi]
    exact ⟨div_pos hmass zero_lt_two, hh⟩
  · have hi : i.val + 1 < r := by omega
    change 0 < bdryL2 Γ (sinMode r a (i.val + 1)) ∧
      dirichletEnergy (sinMode r a (i.val + 1)) ≤ L * bdryL2 Γ (sinMode r a (i.val + 1))
    unfold Γ
    rw [(same_shift_mass α (Nat.succ_pos _) hi a).2, energy_sinMode (Nat.succ_pos _) hi]
    exact ⟨div_pos hmass zero_lt_two, hh⟩
theorem orthogonalTrial_of_oddCos (hr : 0 < r) (hk : k + 1 = 2 * r)
    (hp : 0 < bdryL2 (symArcs α 2) (baseMode 1 a))
    (hL : (r : ℝ) * oddCosQuot α a ≤ L) :
    ∃ u : Fin (k + 1) → TrigPoly, OrthogonalTrial (symArcs α (k + 1)) u L := by
  let e : Fin (k + 1) ≃ ModeIndex r :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_modeIndex hr, hk])
  have hz (i j : Fin (k + 1)) (h : i ≠ j) :=
    realMode_orthogonal α hr a (e i) (e j) (e.injective.ne h)
  have hd (i : Fin (k + 1)) := realMode_diagonal hr hp hL (e i)
  refine ⟨fun i => realMode r a (e i), ?_⟩
  rw [show symArcs α (k + 1) = symArcs α (2 * r) by rw [hk]]
  exact ⟨fun i j h => (hz i j h).1, fun i j h => (hz i j h).2,
    fun i => (hd i).1, fun i => (hd i).2⟩
theorem orthogonalTrials_of_oddCosInf (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hr : 0 < r) (hk : k + 1 = 2 * r) (hb : (r : ℝ) * oddCosInf α ≤ L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : Fin (k + 1) → TrigPoly, OrthogonalTrial (symArcs α (k + 1)) u (L + ε) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  obtain ⟨a, hp, hq⟩ := exists_oddCosQuot_lt ha
    (lt_add_of_pos_right _ (div_pos hε hr'))
  have h := mul_lt_mul_of_pos_left hq hr'
  rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h
  exact orthogonalTrial_of_oddCos hr hk hp (h.le.trans (add_le_add hb le_rfl))
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def oddCosRecip (t : ℝ) : ℝ :=
  if t = 0 then 0 else if t = 1 then 1 else (oddCosInf t)⁻¹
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
theorem integral_arcWindowDensity {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..2 * Real.pi, arcWindowDensity α x) = 2 * Real.pi * α := by
  have hr : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hpos : 0 < Real.pi * α := mul_pos Real.pi_pos ha.1
  have hsub : Set.Icc (-(Real.pi * α)) (Real.pi * α) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun _ hx => ⟨(neg_lt_neg hr).trans_le hx.1, hx.2.trans hr.le⟩
  have he : Set.EqOn (arcWindowDensity α)
      ((Set.Icc (-(Real.pi * α)) (Real.pi * α)).indicator (fun _ => (1 : ℝ)))
      (Set.Ioc (-Real.pi) Real.pi) := by
    intro x hx
    have h := mem_arcWindow_centered ha.2 hx
    unfold arcWindowDensity
    by_cases hm : x ∈ arcWindow α
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (h.mp hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt h.mpr hm)]
  have ht := (arcWindowDensity_periodic α).intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at ht
  have hpi : -Real.pi ≤ Real.pi := (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  have hpa : -(Real.pi * α) ≤ Real.pi * α := (neg_nonpos.mpr hpos.le).trans hpos.le
  rw [ht, intervalIntegral.integral_of_le hpi,
    setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le hpa]
  ring
theorem integral_diskDensity_symArcs {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity (symArcs α m) x) = 2 * Real.pi * α := by
  have he : diskDensity (symArcs α 1) = arcWindowDensity α := by
    funext x
    simpa only [Nat.cast_one, one_mul] using diskDensity_symArcs_window α Nat.one_pos x
  have hi : ∀ a b, IntervalIntegrable (arcWindowDensity α) volume a b := by
    rw [← he]
    exact diskDensity_integrable (measurableSet_symArcs α 1)
  simp_rw [diskDensity_symArcs_window α hm]
  exact (integral_periodic_nat_dilate hm (arcWindowDensity_periodic α) hi).trans
    (integral_arcWindowDensity ha)
theorem volume_symArcs {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    volume (symArcs α m) = ENNReal.ofReal (2 * Real.pi * α) := by
  have hs : symArcs α m ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hfin : volume (symArcs α m) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono hs) ?_
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have he : (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity (symArcs α m) x) =
      (volume (symArcs α m)).toReal := by
    simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real] using
      diskDensity_mul_integral hs (measurableSet_symArcs α m) (fun _ => (1 : ℝ))
  exact (ENNReal.ofReal_toReal hfin).symm.trans
    (congrArg ENNReal.ofReal (he.symm.trans (integral_diskDensity_symArcs ha hm)))
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem two_arc_window_integral {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f Real.pi) :
    (∫ x in symArcs α 2, f x) =
      2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), f x) := by
  let g (y : ℝ) := arcWindowDensity α y * f (y / 2)
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro y
    unfold g
    rw [arcWindowDensity_periodic α y,
      show (y + 2 * Real.pi) / 2 = y / 2 + Real.pi by ring, hp (y / 2)]
  have hi : ∀ a b, IntervalIntegrable g volume a b := by
    have he : diskDensity (symArcs α 1) = arcWindowDensity α := by
      funext y
      simpa only [Nat.cast_one, one_mul] using diskDensity_symArcs_window α Nat.one_pos y
    unfold g
    rw [← he]
    exact diskDensity_mul_integrable (g := fun y => f (y / 2)) (measurableSet_symArcs α 1)
      (hc.comp (continuous_id.div_const 2))
  have hd : (∫ x in symArcs α 2, f x) = ∫ y in (0 : ℝ)..2 * Real.pi, g y := by
    have hs : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
    have htwo : 0 < (2 : ℕ) := Nat.succ_pos 1
    rw [← diskDensity_mul_integral hs (measurableSet_symArcs α 2) f,
      ← integral_periodic_nat_dilate htwo hg hi]
    apply congrArg (fun h : ℝ → ℝ => ∫ x in (0 : ℝ)..2 * Real.pi, h x)
    funext x
    unfold g
    rw [diskDensity_symArcs_window α htwo, Nat.cast_ofNat,
      show 2 * x / 2 = x by ring]
  have hr : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hpos : 0 < Real.pi * α := mul_pos Real.pi_pos ha.1
  have hsub : Set.Icc (-(Real.pi * α)) (Real.pi * α) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun _ hx => ⟨(neg_lt_neg hr).trans_le hx.1, hx.2.trans hr.le⟩
  have he : Set.EqOn g
      ((Set.Icc (-(Real.pi * α)) (Real.pi * α)).indicator (fun y => f (y / 2)))
      (Set.Ioc (-Real.pi) Real.pi) := by
    intro y hy
    have h := mem_arcWindow_centered ha.2 hy
    unfold g arcWindowDensity
    by_cases hm : y ∈ arcWindow α
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (h.mp hm), one_mul]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt h.mpr hm), zero_mul]
  have ht := hg.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at ht
  have hpi : -Real.pi ≤ Real.pi := (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  have hpa : -(Real.pi * α) ≤ Real.pi * α := (neg_nonpos.mpr hpos.le).trans hpos.le
  rw [hd, ht, intervalIntegral.integral_of_le hpi,
    setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hpa, intervalIntegral.integral_comp_div f two_ne_zero,
    neg_div, smul_eq_mul]
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def polarTrace (p : TrigPoly) (r x : ℝ) : ℝ :=
  ∑ n ∈ angularSupport p, r ^ n * radialCoeff p x n
theorem polarTrace_one (p : TrigPoly) (x : ℝ) : polarTrace p 1 x = trigEval p x := by
  have hc : (∑ n ∈ angularSupport p, p.1 n * Real.cos (n * x)) =
      p.1.sum (fun n a => a * Real.cos ((n : ℝ) * x)) :=
    (Finsupp.sum_of_support_subset p.1
      (show p.1.support ⊆ angularSupport p from Finset.subset_union_left)
      (fun n a => a * Real.cos ((n : ℝ) * x)) (by simp)).symm
  have hs : (∑ n ∈ angularSupport p, sineCoeff p n * Real.sin (n * x)) =
      p.2.sum (fun n b => b * Real.sin (((n + 1 : ℕ) : ℝ) * x)) := by
    calc
      _ = ∑ n ∈ p.2.support.image Nat.succ, sineCoeff p n * Real.sin (n * x) := by
        symm
        refine Finset.sum_subset (show p.2.support.image Nat.succ ⊆ angularSupport p from
          Finset.subset_union_right) ?_
        intro n _ hn
        cases n with
        | zero => simp [sineCoeff]
        | succ j =>
          have hj : j ∉ p.2.support := fun h => hn (Finset.mem_image_of_mem Nat.succ h)
          simp [sineCoeff, Finsupp.notMem_support_iff.mp hj]
      _ = _ := by
        rw [Finset.sum_image (g := Nat.succ) (fun _ _ _ _ h => Nat.succ.inj h)]
        simp [Finsupp.sum, sineCoeff]
  simp only [polarTrace, one_pow, one_mul, radialCoeff, Finset.sum_add_distrib, hc, hs, trigEval]
theorem continuous_radialCoeff_angle (p : TrigPoly) (n : ℕ) :
    Continuous (fun x : ℝ => radialCoeff p x n) := by
  have h : Continuous (fun x : ℝ => (n : ℝ) * x) := continuous_const.mul continuous_id
  exact (continuous_const.mul (Real.continuous_cos.comp h)).add
    (continuous_const.mul (Real.continuous_sin.comp h))
theorem continuous_tangentialCoeff_angle (p : TrigPoly) (n : ℕ) :
    Continuous (fun x : ℝ => tangentialCoeff p x n) := by
  have h : Continuous (fun x : ℝ => (n : ℝ) * x) := continuous_const.mul continuous_id
  exact (continuous_const.mul (Real.continuous_cos.comp h)).sub
    (continuous_const.mul (Real.continuous_sin.comp h))
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem first_mul_mass_le {Γ : Set ℝ} (hsub : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (_hv : 0 < volume Γ) (p : TrigPoly)
    (hz : (∫ x in Γ, trigEval p x) = 0) :
    steklovEig 1 Γ * bdryL2 Γ p ≤ dirichletEnergy p := by
  rcases (mass_nonneg Γ p).eq_or_lt with hzero | hp
  · rw [← hzero, mul_zero]
    exact energy_nonneg p
  have hconst := mass_oneMode_pos hsub hp
  have hcross : massPair Γ oneMode p = 0 := by
    simpa only [massPair, eval_oneMode, one_mul] using hz
  let u : Fin (1 + 1) → TrigPoly := fun i => if i = 0 then oneMode else p
  have hoff (B : TrigPoly → TrigPoly → ℝ) (hs : ∀ a b, B a b = B b a)
      (hc : B oneMode p = 0) : ∀ i j, i ≠ j → B (u i) (u j) = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      simpa only [u, if_pos hi, if_neg hj] using hc
    · have hj : j = 0 := by omega
      simpa only [u, if_neg hi, if_pos hj] using (hs p oneMode).trans hc
  apply (le_div_iff₀ hp).mp
  apply steklovEig_upper_of_trials
  intro ε hε
  have trial : OrthogonalTrial Γ u (dirichletEnergy p / bdryL2 Γ p + ε) := by
    refine ⟨hoff _ (massPair_comm Γ) hcross, hoff _ energyPair_comm (energyPair_oneMode p),
      ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · simpa only [u, if_pos hi] using hconst
      · simpa only [u, if_neg hi] using hp
    · intro i
      by_cases hi : i = 0
      · simp only [u, if_pos hi, energy_oneMode]
        exact mul_nonneg (add_nonneg (div_nonneg (energy_nonneg p) hp.le) hε.le) hconst.le
      · simp only [u, if_neg hi]
        exact (div_le_iff₀ hp).mp (le_add_of_nonneg_right hε.le)
  exact ⟨u, trial.toTrial hsub hm⟩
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

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
structure WXCut (k : ℕ) (Γ : Set ℝ) (α q : ℝ) where
  d : ℝ
  s : ℝ
  X : ℝ → ℝ
  z₀ : ℝ
  z : ℕ → ℝ
  p : ℕ → TrigPoly
  hd : 0 < d
  hs : 0 < s
  support : ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t
  touch : d + s * α = oddCosRecip α
  continuous : Continuous X
  strictMono : StrictMono X
  origin : X 0 = 0
  period : ∀ y, X (y + ((k : ℝ) + 1) * q) = X y + 2 * Real.pi
  step : ∀ y : ℝ, ∃ t ∈ Icc (0 : ℝ) 1,
    (∫ x in X y..X (y + q), diskDensity Γ x) = (X (y + q) - X y) * t ∧
    (X (y + q) - X y) * (d + s * t) = q
  phase : z₀ ∈ Icc (0 : ℝ) q
  phase_mem : ∀ j, z j ∈ Icc (0 : ℝ) q
  tendsto_phase : Tendsto z atTop (𝓝 z₀)
  mass : ∀ j, bdryL2 Γ (p j) = 1
  zero : ∀ j (i : Fin (k + 1)),
    (∫ x in X (z j + (i.val : ℝ) * q)..X (z j + (i.val : ℝ) * q + q),
      diskDensity Γ x * trigEval (p j) x) = 0
  tendsto_energy : Tendsto (fun j => dirichletEnergy (p j)) atTop (𝓝 (Real.pi / q))
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem second_moment_of_symmetric {E : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : volume (E \ symArcs α 2) = 0) (h₂ : volume (symArcs α 2 \ E) = 0) :
    (∫ x in E, Real.cos (2*x)) = 2 * Real.sin (Real.pi * α) := by
  have he : E =ᵐ[volume] symArcs α 2 := by
    have hl : ∀ᵐ x ∂volume, x ∉ E \ symArcs α 2 := by
      apply ae_iff.mpr
      exact measure_mono_null (fun _ hx => Classical.byContradiction hx) h₁
    have hr : ∀ᵐ x ∂volume, x ∉ symArcs α 2 \ E := by
      apply ae_iff.mpr
      exact measure_mono_null (fun _ hx => Classical.byContradiction hx) h₂
    filter_upwards [hl, hr] with x hx hy
    exact propext ⟨fun h => Classical.byContradiction fun hn => hx ⟨h, hn⟩,
      fun h => Classical.byContradiction fun hn => hy ⟨h, hn⟩⟩
  have hc : Continuous (fun x : ℝ => Real.cos (2*x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hp : Function.Periodic (fun x : ℝ => Real.cos (2*x)) Real.pi := by
    intro x
    simp only [mul_add, Real.cos_add_two_pi]
  rw [setIntegral_congr_set he, two_arc_window_integral ha hc hp,
    intervalIntegral.integral_comp_mul_left Real.cos two_ne_zero,
    mul_neg, show 2 * (Real.pi * α / 2) = Real.pi * α by ring, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable _ _), Real.sin_neg]
  ring
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def wxDegree (p : TrigPoly) := (angularSupport p).sup id + 1
theorem wxDegree_sub (p : TrigPoly) : angularSupport p ⊆ Finset.range (wxDegree p) := by
  intro i hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
theorem wx_coeff_zero (p : TrigPoly) (n : ℕ) (hn : n ∉ angularSupport p) :
    p.1 n = 0 ∧ sineCoeff p n = 0 := by
  have h₁ : n ∉ p.1.support := fun h => hn (Finset.mem_union_left _ h)
  refine ⟨Finsupp.notMem_support_iff.mp h₁, ?_⟩
  cases n with
  | zero => simp [sineCoeff]
  | succ j =>
    have hj : j ∉ p.2.support := fun h =>
      hn (Finset.mem_union_right _ (Finset.mem_image_of_mem Nat.succ h))
    simp [sineCoeff, Finsupp.notMem_support_iff.mp hj]
noncomputable def wxMode (p : TrigPoly) (n : ℕ) : ℝ := (p.1 n)^2 + (sineCoeff p n)^2
theorem wxMode_nonneg (p : TrigPoly) (n : ℕ) : 0 ≤ wxMode p n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)
private theorem wx_angular_sine_sum (p : TrigPoly) :
    (∑ n ∈ angularSupport p, (n : ℝ) * (sineCoeff p n) ^ 2) =
      p.2.sum (fun n b => ((n + 1 : ℕ) : ℝ) * b ^ 2) := by
  calc
    _ = ∑ n ∈ p.2.support.image Nat.succ, (n : ℝ) * (sineCoeff p n) ^ 2 := by
      symm
      refine Finset.sum_subset (show p.2.support.image Nat.succ ⊆ angularSupport p from
        Finset.subset_union_right) ?_
      intro n _ hn
      cases n with
      | zero => simp
      | succ j =>
        have hj : j ∉ p.2.support := fun h => hn (Finset.mem_image_of_mem Nat.succ h)
        simp [sineCoeff, Finsupp.notMem_support_iff.mp hj]
    _ = _ := by
      rw [Finset.sum_image (g := Nat.succ) (fun _ _ _ _ h => Nat.succ.inj h)]
      simp [Finsupp.sum, sineCoeff]
theorem wx_energy (p : TrigPoly) :
    dirichletEnergy p = Real.pi * ∑ n ∈ angularSupport p, (n : ℝ) * wxMode p n := by
  have hc : (∑ n ∈ angularSupport p, (n : ℝ) * (p.1 n) ^ 2) =
      p.1.sum (fun n a => (n : ℝ) * a ^ 2) :=
    (Finsupp.sum_of_support_subset p.1
      (show p.1.support ⊆ angularSupport p from Finset.subset_union_left)
      (fun n a => (n : ℝ) * a ^ 2) (by simp)).symm
  simp only [dirichletEnergy, wxMode, mul_add, Finset.sum_add_distrib, hc, wx_angular_sine_sum]
theorem wxMode_le (p : TrigPoly) {n : ℕ} (hn : 0 < n) :
    wxMode p n ≤ dirichletEnergy p / Real.pi := by
  rw [wx_energy, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  by_cases h : n ∈ angularSupport p
  · exact (le_mul_of_one_le_left (wxMode_nonneg p n) (Nat.one_le_cast.mpr hn)).trans
      (Finset.single_le_sum (f := fun m : ℕ => (m : ℝ) * wxMode p m)
        (fun m _ => mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg p m)) h)
  obtain ⟨hc, hs⟩ := wx_coeff_zero p n h
  rw [show wxMode p n = 0 by simp [wxMode, hc, hs]]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg p m)
theorem wx_rotate_sq (p : TrigPoly) (x : ℝ) (n : ℕ) :
    radialCoeff p x n ^ 2 + tangentialCoeff p x n ^ 2 = wxMode p n := by
  unfold radialCoeff tangentialCoeff
  calc
    _ = wxMode p n * (Real.sin (n*x)^2 + Real.cos (n*x)^2) := by unfold wxMode; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem wx_difference_zero {n m : ℕ} (hne : n ≠ m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos (((n : ℝ) - m) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (((n : ℝ) - m) * x)) = 0 := by
  have hpos (i j : ℕ) (h : j < i) :
      (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos (((i : ℝ) - j) * x)) = 0 ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (((i : ℝ) - j) * x)) = 0 := by
    let w : ℝ → ℝ := fun _ => 1
    have hw (a b : ℝ) : IntervalIntegrable w volume a b := intervalIntegrable_const
    have hp : Function.Periodic w (2 * Real.pi / ((i - j + 1 : ℕ) : ℝ)) := fun _ => rfl
    simpa only [w, one_mul, Nat.cast_sub h.le] using
      weighted_trig_zero (Nat.succ_pos (i - j)) hw hp (Nat.sub_pos_of_lt h) (Nat.lt_succ_self _)
  rcases lt_or_gt_of_ne hne with h | h
  · have he : (n : ℝ) - m = -((m : ℝ) - n) := (neg_sub _ _).symm
    obtain ⟨hc, hs⟩ := hpos m n h
    constructor
    · simp only [he, neg_mul, Real.cos_neg, hc]
    · simp only [he, neg_mul, Real.sin_neg, intervalIntegral.integral_neg, hs, neg_zero]
  · exact hpos n m h
private noncomputable def wxPair (p : TrigPoly) (n m : ℕ) (x : ℝ) : ℝ :=
  radialCoeff p x n * radialCoeff p x m + tangentialCoeff p x n * tangentialCoeff p x m
private theorem wxPair_offdiag (p : TrigPoly) {n m : ℕ} (hne : n ≠ m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, wxPair p n m x) = 0 := by
  obtain ⟨hc, hs⟩ := wx_difference_zero hne
  let A := p.1 n * p.1 m + sineCoeff p n * sineCoeff p m
  let B := sineCoeff p n * p.1 m - p.1 n * sineCoeff p m
  have he (x : ℝ) : wxPair p n m x =
      A * Real.cos (((n : ℝ) - m)*x) + B * Real.sin (((n : ℝ) - m)*x) := by
    rw [sub_mul, Real.cos_sub, Real.sin_sub]
    unfold wxPair A B radialCoeff tangentialCoeff
    ring
  have hC : Continuous (fun x : ℝ => A * Real.cos (((n : ℝ) - m) * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hS : Continuous (fun x : ℝ => B * Real.sin (((n : ℝ) - m) * x)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  simp only [he]
  rw [intervalIntegral.integral_add (hC.intervalIntegrable _ _) (hS.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc, hs,
    mul_zero, mul_zero, add_zero]
private theorem wxPair_sum (p : TrigPoly) (S : Finset ℕ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, ∑ n ∈ S, ∑ m ∈ S, wxPair p n m x) =
      2 * Real.pi * ∑ n ∈ S, wxMode p n := by
  have hc (n m : ℕ) : Continuous (wxPair p n m) :=
    ((continuous_radialCoeff_angle p n).mul (continuous_radialCoeff_angle p m)).add
      ((continuous_tangentialCoeff_angle p n).mul (continuous_tangentialCoeff_angle p m))
  have hrow (n : ℕ) : Continuous (fun x => ∑ m ∈ S, wxPair p n m x) :=
    continuous_finsetSum S (fun m _ => hc n m)
  rw [intervalIntegral.integral_finsetSum (s := S)
    (f := fun n x => ∑ m ∈ S, wxPair p n m x) (fun n _ => (hrow n).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [intervalIntegral.integral_finsetSum (s := S)
    (f := wxPair p n) (fun m _ => (hc n m).intervalIntegrable _ _),
    Finset.sum_eq_single_of_mem n hn]
  · have hd (x : ℝ) : wxPair p n n x = wxMode p n := by
      simpa only [wxPair, pow_two] using wx_rotate_sq p x n
    simp only [hd, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · exact fun m _ hmn => wxPair_offdiag p hmn.symm
theorem wx_trace_bound (p : TrigPoly) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval p x - p.1 0)^2) ≤
      2 * Real.pi * ∑ n ∈ (angularSupport p).erase 0, wxMode p n := by
  let S := (angularSupport p).erase 0
  have hr (x : ℝ) : trigEval p x - p.1 0 = ∑ n ∈ S, radialCoeff p x n := by
    have hh := polarTrace_one p x
    simp only [polarTrace, one_pow, one_mul] at hh
    rw [← hh]
    by_cases h : 0 ∈ angularSupport p
    · have h₀ : radialCoeff p x 0 = p.1 0 := by simp [radialCoeff]
      rw [← Finset.sum_erase_add _ (radialCoeff p x) h, h₀, add_sub_cancel_right]
    · simp only [S, Finset.erase_eq_of_notMem h, (wx_coeff_zero p 0 h).1, sub_zero]
  have hc (n m : ℕ) : Continuous (wxPair p n m) :=
    ((continuous_radialCoeff_angle p n).mul (continuous_radialCoeff_angle p m)).add
      ((continuous_tangentialCoeff_angle p n).mul (continuous_tangentialCoeff_angle p m))
  have hi : Continuous (fun x => ∑ n ∈ S, ∑ m ∈ S, wxPair p n m x) :=
    continuous_finsetSum S (fun n _ => continuous_finsetSum S (fun m _ => hc n m))
  have hg : Continuous (fun x => (trigEval p x - p.1 0)^2) :=
    ((analyticOnNhd_trigEval p).continuous.sub continuous_const).pow 2
  refine le_trans ?_ (wxPair_sum p S).le
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hg.intervalIntegrable _ _) (hi.intervalIntegrable _ _) ?_
  intro x _
  rw [hr]
  have h := le_add_of_nonneg_right (a := (∑ n ∈ S, radialCoeff p x n)^2)
    (sq_nonneg (∑ n ∈ S, tangentialCoeff p x n))
  have hs (a : ℕ → ℝ) : (∑ n ∈ S, a n)^2 = ∑ n ∈ S, ∑ m ∈ S, a n * a m := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [Finset.mul_sum]
  refine h.trans (le_of_eq ?_)
  rw [hs, hs]
  simp only [wxPair, Finset.sum_add_distrib]
namespace WXCut
variable {k : ℕ} {Γ : Set ℝ} {α q : ℝ} (C : WXCut k Γ α q)
theorem cut_off_modes (p : TrigPoly) (N : ℕ) :
    (N : ℝ) * (∑ n ∈ (angularSupport p).erase 0, wxMode p n) ≤
      (N : ℝ) * (∑ n ∈ (Finset.range N).erase 0, wxMode p n) +
      dirichletEnergy p / Real.pi := by
  let S := (angularSupport p).erase 0
  let B := (Finset.range N).erase 0
  have hh : S.filter (fun n => n < N) ⊆ B := by
    intro n hn
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1, Finset.mem_range.mpr hlt⟩
  have he : S ⊆ angularSupport p := Finset.erase_subset _ _
  rw [wx_energy, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  calc
    _ ≤ (N : ℝ) * (∑ n ∈ S.filter (fun n => n < N), wxMode p n) +
        ∑ n ∈ S, (n : ℝ) * wxMode p n := by
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro n _
      by_cases h : n < N
      · rw [if_pos h]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg _ _))
      · rw [if_neg h, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt h)) (wxMode_nonneg _ _)
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hh
        (fun n _ _ => wxMode_nonneg p n)) (Nat.cast_nonneg _))
      (Finset.sum_le_sum_of_subset_of_nonneg he
        (fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg p n)))
end WXCut
end SteklovOdd

namespace SteklovOdd
noncomputable def sunD (x y : ℝ) : ℝ :=
  Real.log (Real.sin ((x + y) / 2) / |Real.sin ((x - y) / 2)|)
noncomputable def sunR (d x : ℝ) : ℝ := Real.pi + d - x
noncomputable def sunC (d x y : ℝ) : ℝ := sunD x y - sunD (sunR d x) y
private theorem sun_sum_pos {x y : ℝ} (hx₀ : 0 < x) (hxπ : x < Real.pi)
    (hy₀ : 0 < y) (hyπ : y < Real.pi) : 0 < Real.sin ((x + y) / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
private theorem sun_diff_pos {x y : ℝ} (hx₀ : 0 < x) (hxπ : x < Real.pi)
    (hy₀ : 0 < y) (hyπ : y < Real.pi) (hne : x ≠ y) :
    0 < |Real.sin ((x - y) / 2)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show (x-y)/2 = -((y-x)/2) by ring, Real.sin_neg, abs_neg]
    exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
theorem sunD_pos {x y : ℝ} (hx₀ : 0 < x) (hxπ : x < Real.pi)
    (hy₀ : 0 < y) (hyπ : y < Real.pi) (hne : x ≠ y) : 0 < sunD x y := by
  have hsx : 0 < Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsy : 0 < Real.sin (y/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcx : 0 < Real.cos (x/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcy : 0 < Real.cos (y/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  apply Real.log_pos
  apply (lt_div_iff₀ (sun_diff_pos hx₀ hxπ hy₀ hyπ hne)).mpr
  rw [one_mul]
  rw [add_div, sub_div, Real.sin_add, Real.sin_sub, abs_lt]
  constructor <;> linarith only [mul_pos hsx hcy, mul_pos hcx hsy]
private theorem sun_prod (s t : ℝ) :
    2 * (Real.sin s * Real.sin t) = Real.cos (s-t) - Real.cos (s+t) := by
  rw [Real.cos_sub, Real.cos_add]
  ring
private theorem sun_center {d x : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) :
    (Real.pi+d)/2 < Real.pi ∧ (Real.pi+d)/2 < sunR d x ∧ sunR d x < Real.pi ∧
    0 < Real.sin ((Real.pi+d)/2-x) ∧ 0 < Real.cos ((Real.pi+d)/2-x) := by
  unfold sunR
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
private theorem sun_cross_lt {d x y : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) (hy : 0 < y) (hy' : y < (Real.pi+d)/2) :
    Real.sin ((sunR d x + y)/2) * |Real.sin ((x-y)/2)| <
      Real.sin ((x+y)/2) * Real.sin ((sunR d x-y)/2) := by
  obtain ⟨ha, hx', hxπ, hsr, hcr⟩ := sun_center hd hdx hx
  let A := (Real.pi+d)/2
  let r := A-x
  have h₁ : 0 < Real.sin ((sunR d x+y)/2) :=
    sun_sum_pos (hy.trans (hy'.trans hx')) hxπ hy (hy'.trans ha)
  have h₂ : Real.cos A < Real.cos y := Real.cos_lt_cos_of_nonneg_of_le_pi hy.le ha.le hy'
  have h₃ : Real.cos A < 0 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi Real.pi_div_two_pos.le ha.le
      (show Real.pi/2 < (Real.pi+d)/2 by linarith)
    rwa [Real.cos_pi_div_two] at h
  have h₄ : Real.cos A < Real.cos y * Real.cos r :=
    (show Real.cos A ≤ Real.cos A * Real.cos r by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left (Real.cos_le_one r) h₃.le).trans_lt
      (mul_lt_mul_of_pos_right h₂ hcr)
  have h₅ : 0 < Real.sin y * Real.sin r :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hy (hy'.trans ha)) hsr
  have he : Real.sin ((sunR d x+y)/2) * |Real.sin ((x-y)/2)| =
      |Real.sin ((sunR d x+y)/2) * Real.sin ((x-y)/2)| := by
    rw [abs_mul, abs_of_pos h₁]
  rw [he, abs_lt]
  have hL := sun_prod ((sunR d x+y)/2) ((x-y)/2)
  have hR := sun_prod ((x+y)/2) ((sunR d x-y)/2)
  rw [show (sunR d x+y)/2 - (x-y)/2 = y+r by unfold r A sunR; ring,
    show (sunR d x+y)/2 + (x-y)/2 = A by unfold A sunR; ring, Real.cos_add] at hL
  rw [show (x+y)/2 - (sunR d x-y)/2 = y-r by unfold r A sunR; ring,
    show (x+y)/2 + (sunR d x-y)/2 = A by unfold A sunR; ring, Real.cos_sub] at hR
  constructor <;> linarith only [hL, hR, h₄, h₅]
theorem sunC_pos {d x y : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) (hy : 0 < y) (hy' : y < (Real.pi+d)/2)
    (hne : x ≠ y) : 0 < sunC d x y := by
  obtain ⟨ha, hx', hxπ, _, _⟩ := sun_center hd hdx hx
  have h₁ := sun_sum_pos (hy.trans (hy'.trans hx')) hxπ hy (hy'.trans ha)
  have h₂ : 0 < Real.sin ((sunR d x-y)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h₃ := sun_diff_pos (hd.trans hdx) (hx.trans ha) hy (hy'.trans ha) hne
  unfold sunC sunD
  rw [sub_pos, abs_of_pos h₂]
  exact Real.log_lt_log (div_pos h₁ h₂) ((div_lt_div_iff₀ h₂ h₃).mpr
    (sun_cross_lt hd hdx hx hy hy'))
private theorem sun_pair_lt {d x : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) (y : ℝ) :
    Real.sin ((sunR d x+y)/2) * Real.sin ((sunR d x+sunR d y)/2) <
      Real.sin ((x+y)/2) * Real.sin ((x+sunR d y)/2) := by
  obtain ⟨ha, _, _, hsr, _⟩ := sun_center hd hdx hx
  let A := (Real.pi+d)/2
  let r := A-x
  have hp : 0 < Real.sin d * Real.sin r :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hd (by linarith)) hsr
  have hh (u : ℝ) : 2 * (Real.sin ((u+y)/2) * Real.sin ((u+sunR d y)/2)) =
      Real.cos (y-A) - Real.cos (u+A) := by
    rw [sun_prod, show (u+y)/2 - (u+sunR d y)/2 = y-A by unfold A sunR; ring,
      show (u+y)/2 + (u+sunR d y)/2 = u+A by unfold A sunR; ring]
  have hL := hh (sunR d x)
  have hR := hh x
  rw [show sunR d x + A = (d+r)+Real.pi by unfold r A sunR; ring,
    Real.cos_add_pi, Real.cos_add] at hL
  rw [show x + A = (d-r)+Real.pi by unfold r A; ring,
    Real.cos_add_pi, Real.cos_sub d r] at hR
  linarith only [hL, hR, hp]
theorem sunC_pair_pos {d x y : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) (hdy : d < y) (hy' : y < (Real.pi+d)/2)
    (hne : x ≠ y) : 0 < sunC d x y + sunC d x (sunR d y) := by
  obtain ⟨ha, hx', hxπ, _, _⟩ := sun_center hd hdx hx
  obtain ⟨_, hyR, hyπ, _, _⟩ := sun_center hd hdy hy'
  have hx₀ := hd.trans hdx
  have hy₀ := hd.trans hdy
  have hxR₀ := hx₀.trans (hx.trans hx')
  have hyR₀ := hy₀.trans (hy'.trans hyR)
  have h₁ := sun_sum_pos hx₀ (hx.trans ha) hy₀ (hy'.trans ha)
  have h₂ := sun_sum_pos hx₀ (hx.trans ha) hyR₀ hyπ
  have h₃ := sun_sum_pos hxR₀ hxπ hy₀ (hy'.trans ha)
  have h₄ := sun_sum_pos hxR₀ hxπ hyR₀ hyπ
  have hxy := sun_diff_pos hx₀ (hx.trans ha) hy₀ (hy'.trans ha) hne
  have hxRy := sun_diff_pos hxR₀ hxπ hy₀ (hy'.trans ha) (hy'.trans hx').ne'
  have hprod := Real.log_lt_log (mul_pos h₃ h₄) (sun_pair_lt hd hdx hx y)
  rw [Real.log_mul h₃.ne' h₄.ne', Real.log_mul h₁.ne' h₂.ne'] at hprod
  have he₁ : |Real.sin ((sunR d x-sunR d y)/2)| = |Real.sin ((x-y)/2)| := by
    rw [show (sunR d x-sunR d y)/2 = -((x-y)/2) by unfold sunR; ring, Real.sin_neg, abs_neg]
  have he₂ : |Real.sin ((x-sunR d y)/2)| = |Real.sin ((sunR d x-y)/2)| := by
    rw [show (x-sunR d y)/2 = -((sunR d x-y)/2) by unfold sunR; ring, Real.sin_neg, abs_neg]
  unfold sunC sunD
  rw [he₁, he₂, Real.log_div h₁.ne' hxy.ne', Real.log_div h₂.ne' hxRy.ne',
    Real.log_div h₃.ne' hxRy.ne', Real.log_div h₄.ne' hxy.ne']
  linarith only [hprod]
end SteklovOdd

namespace SteklovOdd
open Filter MeasureTheory
noncomputable def sunNeg (q : ℝ → ℝ) (x : ℝ) : ℝ := max (-q x) 0
structure SunRowIntegrable (μ : Measure ℝ) (D C : ℝ → ℝ → ℝ) (q : ℝ → ℝ) : Prop where
  rowC : ∀ᵐ x ∂μ, Integrable (fun y => C x y * q y) μ
  rowD : ∀ᵐ x ∂μ, Integrable (fun y => D x y * sunNeg q y) μ
  square : Integrable (fun x => sunNeg q x ^ 2) μ
  quad : Integrable (fun x => sunNeg q x * ∫ y, D x y * sunNeg q y ∂μ) μ
structure SunDualData (μ : Measure ℝ) (D C : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (k : ℝ) : Prop
    extends SunRowIntegrable μ D C q where
  dual : (∫ x, sunNeg q x * (∫ y, D x y * sunNeg q y ∂μ) ∂μ) ≤
    k * ∫ x, sunNeg q x ^ 2 ∂μ
theorem sun_nonneg_of_kernel {μ : Measure ℝ} {D C : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {k : ℝ}
    (_hk : 0 < k)
    (hker : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ C x y ∧ C x y ≤ D x y)
    (hstrict : ∀ᵐ x ∂μ, (∫ y, C x y * q y ∂μ) < k * q x)
    (h : SunDualData μ D C q k) :
    ∀ᵐ x ∂μ, 0 ≤ q x := by
  let w := sunNeg q
  let T (x : ℝ) := ∫ y, D x y * w y ∂μ
  let g (x : ℝ) := w x * T x - k * w x ^ 2
  have hw (x : ℝ) : 0 ≤ w x := le_max_right _ _
  have hs : ∀ᵐ x ∂μ, q x < 0 → 0 < g x := by
    filter_upwards [hker, hstrict, h.rowC, h.rowD] with x hx hlt hc hd
    intro hn
    have hu : (∫ y, -(C x y * q y) ∂μ) ≤ T x := by
      refine integral_mono_ae hc.neg hd ?_
      filter_upwards [hx] with y hy
      change -(C x y * q y) ≤ D x y * w y
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left (show -q y ≤ w y from le_max_left _ _) hy.1).trans
        (mul_le_mul_of_nonneg_right hy.2 (hw y))
    rw [integral_neg] at hu
    have he : w x = -q x := max_eq_left (neg_nonneg.mpr hn.le)
    have hw' : 0 < w x := (neg_pos.mpr hn).trans_eq he.symm
    have ht : k * w x < T x := by
      rw [he, mul_neg]
      exact (neg_lt_neg hlt).trans_le hu
    have hh := mul_lt_mul_of_pos_left ht hw'
    unfold g
    linarith only [hh]
  have hg : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hs] with x hx
    rcases lt_or_ge (q x) 0 with hn | hp
    · exact (hx hn).le
    · have he : w x = 0 := max_eq_right (neg_nonpos.mpr hp)
      simp [g, he]
  have h₁ : Integrable (fun x => w x * T x) μ := h.quad
  have h₂ : Integrable (fun x => k * w x ^ 2) μ := h.square.const_mul k
  have hi : Integrable g μ := h₁.sub h₂
  have hz : (∫ x, |g x| ∂μ) = 0 := by
    have he : (∫ x, |g x| ∂μ) = ∫ x, g x ∂μ :=
      integral_congr_ae (hg.mono fun _ hx => abs_of_nonneg hx)
    refine le_antisymm ?_ (integral_nonneg (fun _ => abs_nonneg _))
    rw [he]
    unfold g
    rw [integral_sub h₁ h₂, integral_const_mul]
    exact sub_nonpos.mpr h.dual
  have habs : (0 : ℝ → ℝ) ≤ fun x => |g x| := fun x => abs_nonneg (g x)
  have hz' : ∀ᵐ x ∂μ, |g x| = 0 :=
    (integral_eq_zero_iff_of_nonneg habs hi.abs).mp hz
  filter_upwards [hz', hs] with x hx hsx
  exact le_of_not_gt fun hn => (hsx hn).ne' (abs_eq_zero.mp hx)
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
structure SunArcTrace (d a τ : ℝ) (u z : ℝ → ℝ) : Prop where
  gap : 0 < d
  width : d < a
  separated : a < (Real.pi+d)/2
  threshold : 0 < τ
  continuous : Continuous u
  monotone : AntitoneOn u (Icc 0 Real.pi)
  left : u a = τ
  right : u (sunR d a) = -τ
  mean : (∫ x in (0 : ℝ)..a, u x) + (∫ x in sunR d a..Real.pi, u x) = 0
  integrable : ∀ l r, IntervalIntegrable z volume l r
  primitive : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi →
    (∫ x in l..r, z x) = u l - u r
noncomputable def sunGapMeasure (d a : ℝ) : Measure ℝ := volume.restrict (Ioo d a)
noncomputable def sunSlopeDiff (d : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ := z x - z (sunR d x)
namespace SunArcTrace
variable {d a τ : ℝ} {u z : ℝ → ℝ}
theorem paired_nonneg (h : SunArcTrace d a τ u z)
    (hq : ∀ᵐ x ∂sunGapMeasure d a, 0 ≤ sunSlopeDiff d z x)
    {x : ℝ} (hx : x ∈ Icc d a) : 0 ≤ u x + u (sunR d x) := by
  have ha := h.separated
  have hd := h.width
  have hx₀ := h.gap.le.trans hx.1
  have haπ : a < Real.pi := by linarith
  have hi : IntervalIntegrable (fun y => z (sunR d y)) volume x a := by
    have hh := (h.integrable (Real.pi+d-x) (Real.pi+d-a)).comp_sub_left (Real.pi+d)
    rw [sub_sub_cancel, sub_sub_cancel] at hh
    exact hh
  have hn : 0 ≤ ∫ y in x..a, sunSlopeDiff d z y := by
    rw [intervalIntegral.integral_of_le hx.2, ← restrict_Ioo_eq_restrict_Ioc]
    exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo hx.1 le_rfl) hq)
  unfold sunSlopeDiff at hn
  rw [intervalIntegral.integral_sub (h.integrable x a) hi] at hn
  unfold sunR at hn
  rw [intervalIntegral.integral_comp_sub_left, h.primitive x a hx₀ hx.2 haπ.le,
    h.primitive (Real.pi+d-a) (Real.pi+d-x) (by linarith [h.gap])
      (sub_le_sub_left hx.2 _) (by linarith [hx.1])] at hn
  change 0 ≤ (u x - u a) - (u (sunR d a) - u (sunR d x)) at hn
  rw [h.left, h.right] at hn
  linarith only [hn]
theorem impossible_of_slope (h : SunArcTrace d a τ u z)
    (hq : ∀ᵐ x ∂sunGapMeasure d a, 0 ≤ sunSlopeDiff d z x) : False := by
  have hc := h.continuous
  have hd := h.gap
  have ha := h.width
  have haπ : a < Real.pi := by linarith [h.separated]
  have hp : 0 < ∫ x in (0 : ℝ)..d, u x := by
    have hl := intervalIntegral.integral_mono_on (μ := volume) hd.le
      (f := fun _ => τ) intervalIntegrable_const (hc.intervalIntegrable _ _)
      (fun x hx => h.left.ge.trans (h.monotone ⟨hx.1, hx.2.trans (ha.trans haπ).le⟩
        ⟨(hd.trans ha).le, haπ.le⟩ (hx.2.trans ha.le)))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hl
    exact (mul_pos hd h.threshold).trans_le hl
  have hi : Continuous (fun x => u (Real.pi+d-x)) := hc.comp (continuous_const.sub continuous_id)
  have hn : 0 ≤ ∫ x in d..a, u x + u (Real.pi+d-x) := by
    exact intervalIntegral.integral_nonneg ha.le (fun _ hx => h.paired_nonneg hq hx)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_right] at hn
  have he := h.mean
  unfold sunR at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 d) (hc.intervalIntegrable d a)] at he
  linarith only [he, hn, hp]
end SunArcTrace
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem sun_cancel_row (m : Fin 2 → ℝ) :
    ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∑ j, m j * c j = 0 := by
  by_cases hm : m 0 = 0
  · let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    refine ⟨c, ?_, ?_⟩
    · intro he
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun he 0)
    · simp [c, hm]
  · let c : Fin 2 → ℝ := fun i => if i = 0 then m 1 else -m 0
    refine ⟨c, ?_, ?_⟩
    · intro he
      apply hm
      simpa [c] using congrFun he 1
    · rw [Fin.sum_univ_two]
      change m 0 * m 1 + m 1 * (-m 0) = 0
      ring
theorem first_lower_iff_centered {Γ : Set ℝ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : 0 < volume Γ) {L : ℝ} :
    L ≤ steklovEig 1 Γ ↔ ∀ p : TrigPoly, (∫ x in Γ, trigEval p x) = 0 →
      L * bdryL2 Γ p ≤ dirichletEnergy p := by
  constructor
  · intro h p hz
    exact (mul_le_mul_of_nonneg_right h (mass_nonneg Γ p)).trans
      (first_mul_mass_le hs hm hv p hz)
  intro h
  have ha : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨v, hvi, _⟩ := symmetric_upper_trials
    (orthogonalTrials_of_oddCosInf (k := 1) (r := 1) ha one_pos rfl le_rfl) 1 one_pos
  refine steklovEig_lower ⟨v, hvi.transfer hs hv⟩ (trialValues_bdd hs) ?_
  intro u hu
  let m (j : Fin 2) := ∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * trigEval (u j) x
  obtain ⟨c, hc, hz⟩ := sun_cancel_row m
  refine ⟨c, hc, (le_div_iff₀ (hu c hc)).mpr (h _ ?_)⟩
  rw [← diskDensity_mul_integral hs hm, trialMoment_sum (diskDensity_integrable hm) u c]
  exact hz
theorem sun_shift_trial (p : TrigPoly) (d : ℝ) :
    ∃ q : TrigPoly, (∀ x, trigEval q x = trigEval p x - d) ∧
      dirichletEnergy q = dirichletEnergy p := by
  let u : Fin 2 → TrigPoly := fun i => if i = 0 then p else oneMode
  let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else -d
  let q := ∑ j, c j • u j
  refine ⟨q, ?_, ?_⟩
  · intro x
    unfold q
    rw [trigEval_trialSum (k := 1) u c, Fin.sum_univ_two]
    change 1 * trigEval p x + -d * trigEval oneMode x = _
    rw [eval_oneMode, one_mul, mul_one, sub_eq_add_neg]
  · have he (v : TrigPoly) : energyPair q v = energyPair p v := by
      unfold q
      rw [energyPair_sum (k := 1) u c, Fin.sum_univ_two]
      change 1 * energyPair p v + -d * energyPair oneMode v = _
      rw [energyPair_oneMode, mul_zero, one_mul, add_zero]
    rw [← energyPair_self, he, energyPair_comm, he, energyPair_self]
noncomputable def sunMean (Γ : Set ℝ) (p : TrigPoly) : ℝ :=
  (∫ x in Γ, trigEval p x) / volume.real Γ
noncomputable def sunVariance (Γ : Set ℝ) (p : TrigPoly) : ℝ :=
  ∫ x in Γ, (trigEval p x - sunMean Γ p)^2
theorem first_lower_iff_variance {Γ : Set ℝ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : 0 < volume Γ) {L : ℝ} :
    L ≤ steklovEig 1 Γ ↔ ∀ p : TrigPoly, L * sunVariance Γ p ≤ dirichletEnergy p := by
  rw [first_lower_iff_centered hs hm hv]
  constructor
  · intro h p
    have hfin : volume Γ ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono hs) ?_)
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hpos : 0 < volume.real Γ := ENNReal.toReal_pos hv.ne' hfin
    have hsub := hs.trans Set.Ico_subset_Icc_self
    have hi : IntegrableOn (trigEval p) Γ volume :=
      (analyticOnNhd_trigEval p).continuous.integrableOn_Icc.mono_set hsub
    have hj : IntegrableOn (fun _ : ℝ => sunMean Γ p) Γ volume :=
      continuous_const.integrableOn_Icc.mono_set hsub
    obtain ⟨q, hq, he⟩ := sun_shift_trial p (sunMean Γ p)
    have hz : (∫ x in Γ, trigEval q x) = 0 := by
      simp only [hq]
      rw [integral_sub hi hj, setIntegral_const, smul_eq_mul, sunMean,
        mul_div_cancel₀ _ hpos.ne', sub_self]
    have hl := h q hz
    simpa only [bdryL2, hq, he, sunVariance] using hl
  · intro h p hz
    simpa only [sunVariance, sunMean, hz, zero_div, sub_zero, bdryL2] using h p
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
def SunLogRow (d a τ k : ℝ) (z : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ l r, IntervalIntegrable (fun y => sunD x y * z y) volume l r) ∧
  k * z x = (∫ y in (0 : ℝ)..a, sunD x y * z y) +
    (∫ y in sunR d a..Real.pi, sunD x y * z y) +
    τ * (sunD x a + sunD x (sunR d a))
namespace SunArcTrace
variable {d a τ k : ℝ} {u z : ℝ → ℝ}
theorem reflected_ae (h : SunArcTrace d a τ u z)
    {P : ℝ → Prop} (hp : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), P x) :
    ∀ᵐ x ∂sunGapMeasure d a, P x ∧ P (sunR d x) := by
  have he := (ae_restrict_iff' measurableSet_Ioo).mp hp
  have hr := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
    (Real.pi+d)).quasiMeasurePreserving.ae he
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [he, hr] with x hx hx'
  intro hi
  have hd := h.gap
  have ha := h.separated
  have h₁ := hi.1
  have h₂ := hi.2
  exact ⟨hx ⟨by linarith, by linarith⟩, hx' ⟨by linarith, by linarith⟩⟩
theorem kernel_bounds (h : SunArcTrace d a τ u z) :
    ∀ᵐ x ∂sunGapMeasure d a, ∀ᵐ y ∂sunGapMeasure d a,
      0 ≤ sunC d x y ∧ sunC d x y ≤ sunD x y := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
    with x hx
  have hn : ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y := by
    have hh : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := Measure.ae_ne volume x
    exact hh.mono fun _ hy => Ne.symm hy
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a)),
    ae_restrict_of_ae hn] with y hy hne
  have hd := h.gap
  have hax := hx.2.trans h.separated
  have hay := hy.2.trans h.separated
  have hdy := hd.trans hy.1
  refine ⟨(sunC_pos hd hx.1 hax hdy hay hne).le, ?_⟩
  have hr : 0 < sunD (sunR d x) y := by
    have h₁ := hx.1
    have h₂ := hx.2
    have h₃ := hy.2
    unfold sunR
    apply sunD_pos _ _ hdy _ _
    all_goals linarith
  exact sub_le_self _ hr.le
end SunArcTrace
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
namespace SunArcTrace
variable {d a τ k : ℝ} {u z : ℝ → ℝ}
private theorem diff_row {x : ℝ}
    (hx : SunLogRow d a τ k z x) (hr : SunLogRow d a τ k z (sunR d x)) :
    k * sunSlopeDiff d z x =
      (∫ y in (0 : ℝ)..a, sunC d x y * z y) +
      (∫ y in sunR d a..Real.pi, sunC d x y * z y) +
      τ * (sunC d x a + sunC d x (sunR d a)) := by
  have he (l r : ℝ) : (∫ y in l..r, sunC d x y * z y) =
      (∫ y in l..r, sunD x y * z y) - ∫ y in l..r, sunD (sunR d x) y * z y := by
    simp only [sunC, sub_mul]
    exact intervalIntegral.integral_sub (hx.1 l r) (hr.1 l r)
  rw [sunSlopeDiff, mul_sub, hx.2, hr.2, he, he]
  unfold sunC
  ring
private theorem sunC_int {x : ℝ}
    (hx : SunLogRow d a τ k z x) (hr : SunLogRow d a τ k z (sunR d x)) (l r : ℝ) :
    IntervalIntegrable (fun y => sunC d x y * z y) volume l r := by
  simp only [sunC, sub_mul]
  exact (hx.1 l r).sub (hr.1 l r)
private theorem paired_bound (h : SunArcTrace d a τ u z)
    (hz : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ z y)
    {x : ℝ} (hI : x ∈ Ioo d a)
    (hx : SunLogRow d a τ k z x) (hr : SunLogRow d a τ k z (sunR d x))
    (hi : Integrable (fun y => sunC d x y * sunSlopeDiff d z y) (sunGapMeasure d a)) :
    (∫ y, sunC d x y * sunSlopeDiff d z y ∂sunGapMeasure d a) ≤
      (∫ y in d..a, sunC d x y * z y) +
        ∫ y in sunR d a..Real.pi, sunC d x y * z y := by
  let f (y : ℝ) := sunC d x y * z y
  have hf : ∀ l r, IntervalIntegrable f volume l r := sunC_int hx hr
  have hfr : IntervalIntegrable (fun y => f (sunR d y)) volume d a := by
    have hh := (hf (Real.pi+d-d) (Real.pi+d-a)).comp_sub_left (Real.pi+d)
    rw [sub_sub_cancel, sub_sub_cancel] at hh
    exact hh
  have hchange : (∫ y in sunR d a..Real.pi, f y) = ∫ y in d..a, f (sunR d y) := by
    unfold sunR
    rw [intervalIntegral.integral_comp_sub_left, add_sub_cancel_right]
  change _ ≤ (∫ y in d..a, f y) + ∫ y in sunR d a..Real.pi, f y
  rw [hchange, ← intervalIntegral.integral_add (hf d a) hfr,
    intervalIntegral.integral_of_le h.width.le, ← restrict_Ioo_eq_restrict_Ioc]
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le h.width.le).mp ((hf d a).add hfr)
  refine integral_mono_ae hi hi' ?_
  have hn : ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y := by
    have hh : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := Measure.ae_ne volume x
    exact hh.mono fun _ hy => Ne.symm hy
  filter_upwards [h.reflected_ae hz, ae_restrict_of_ae hn,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))] with y hy hne hY
  have hp := sunC_pair_pos h.gap hI.1 (hI.2.trans h.separated) hY.1
    (hY.2.trans h.separated) hne
  change sunC d x y * (z y - z (sunR d y)) ≤
    sunC d x y * z y + sunC d x (sunR d y) * z (sunR d y)
  linarith only [mul_nonneg hp.le hy.2]
theorem gap_strict (h : SunArcTrace d a τ u z)
    (hz : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ z y)
    (he : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), SunLogRow d a τ k z x)
    (hu : SunDualData (sunGapMeasure d a) sunD (sunC d) (sunSlopeDiff d z) k) :
    ∀ᵐ x ∂sunGapMeasure d a,
      (∫ y, sunC d x y * sunSlopeDiff d z y ∂sunGapMeasure d a) < k * sunSlopeDiff d z x := by
  filter_upwards [h.reflected_ae he, hu.rowC,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))] with x hx hi hI
  have ht := sunC_pair_pos h.gap hI.1 (hI.2.trans h.separated) h.width h.separated hI.2.ne
  have hp := mul_pos h.threshold ht
  have hb := h.paired_bound hz hI hx.1 hx.2 hi
  have hd := h.width
  have ha := h.separated
  have hn : 0 ≤ ∫ y in (0 : ℝ)..d, sunC d x y * z y := by
    rw [intervalIntegral.integral_of_le h.gap.le, ← restrict_Ioo_eq_restrict_Ioc]
    apply integral_nonneg_of_ae
    have hz' := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo le_rfl (show d ≤ Real.pi by linarith)) hz
    filter_upwards [hz', ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := d))]
      with y hy hY
    exact mul_nonneg (sunC_pos h.gap hI.1 (hI.2.trans ha) hY.1
      (hY.2.trans (hd.trans ha)) (hY.2.trans hI.1).ne').le hy
  rw [diff_row hx.1 hx.2, ← intervalIntegral.integral_add_adjacent_intervals
    (sunC_int hx.1 hx.2 0 d) (sunC_int hx.1 hx.2 d a)]
  linarith only [hn, hb, hp]
theorem impossible_of_log (h : SunArcTrace d a τ u z) (hk : 0 < k)
    (hz : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ z y)
    (he : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), SunLogRow d a τ k z x)
    (hu : SunDualData (sunGapMeasure d a) sunD (sunC d) (sunSlopeDiff d z) k) : False :=
  h.impossible_of_slope (sun_nonneg_of_kernel hk h.kernel_bounds (h.gap_strict hz he hu) hu)
end SunArcTrace
end SteklovOdd

namespace SteklovOdd
open Filter MeasureTheory
theorem sunPolar_sort (k l a b c d : ℝ) :
    2 * ((k * (max a b * max c d + min a b * min c d) +
          l * (max a b * min c d + min a b * max c d)) -
         (k * (a*c + b*d) + l * (a*d + b*c))) =
      (k-l) * (|a-b| * |c-d| - (a-b)*(c-d)) := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    rcases le_total c d with hcd | hcd
    · rw [max_eq_right hcd, min_eq_left hcd, abs_of_nonpos (sub_nonpos.mpr hcd)]
      ring
    · rw [max_eq_left hcd, min_eq_right hcd, abs_of_nonneg (sub_nonneg.mpr hcd)]
      ring
  · rw [max_eq_left hab, min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    rcases le_total c d with hcd | hcd
    · rw [max_eq_right hcd, min_eq_left hcd, abs_of_nonpos (sub_nonpos.mpr hcd)]
      ring
    · rw [max_eq_left hcd, min_eq_right hcd, abs_of_nonneg (sub_nonneg.mpr hcd)]
      ring
variable {X : Type*}
noncomputable def sunPolarGap (K : X → X → ℝ) (Δ : X → ℝ) (p : X × X) : ℝ :=
  K p.1 p.2 * (|Δ p.1| * |Δ p.2| - Δ p.1 * Δ p.2)
variable [MeasurableSpace X] {μ : Measure X} {Δ : X → ℝ}
theorem sunPolar_constant_sign [SFinite μ] {K : X → X → ℝ}
    (hk : ∀ᵐ p ∂μ.prod μ, 0 < K p.1 p.2)
    (hi : Integrable (sunPolarGap K Δ) (μ.prod μ))
    (hmax : (∫ p, sunPolarGap K Δ p ∂μ.prod μ) ≤ 0) :
    (∀ᵐ x ∂μ, 0 ≤ Δ x) ∨ (∀ᵐ x ∂μ, Δ x ≤ 0) := by
  have hn : ∀ᵐ p ∂μ.prod μ, 0 ≤ sunPolarGap K Δ p := by
    filter_upwards [hk] with p hp
    unfold sunPolarGap
    apply mul_nonneg hp.le
    apply sub_nonneg.mpr
    rw [← abs_mul]
    exact le_abs_self _
  have hz : (∫ p, sunPolarGap K Δ p ∂μ.prod μ) = 0 :=
    le_antisymm hmax (integral_nonneg_of_ae hn)
  have he : ∀ᵐ p ∂μ.prod μ, sunPolarGap K Δ p = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  have hs : ∀ᵐ p ∂μ.prod μ, 0 ≤ Δ p.1 * Δ p.2 := by
    filter_upwards [hk, he] with p hp hzero
    unfold sunPolarGap at hzero
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp.ne')
    exact (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans_eq hh
  by_cases h : ∀ᵐ x ∂μ, 0 ≤ Δ x
  · exact Or.inl h
  right
  have hf : ∃ᶠ x in ae μ, Δ x < 0 := by
    intro ht
    exact h (ht.mono fun _ hx => le_of_not_gt hx)
  obtain ⟨x, hx, hr⟩ := (hf.and_eventually (Measure.ae_ae_of_ae_prod hs)).exists
  filter_upwards [hr] with y hy
  exact le_of_not_gt fun hpos => (mul_neg_of_neg_of_pos hx hpos).not_ge hy
private theorem sunPolar_weighted_pos {w : X → ℝ}
    (hΔ : ∀ᵐ x ∂μ, 0 ≤ Δ x) (hne : ¬ ∀ᵐ x ∂μ, Δ x = 0)
    (hw : ∀ᵐ x ∂μ, 0 < w x) (hi : Integrable (fun x => w x * Δ x) μ) :
    0 < ∫ x, w x * Δ x ∂μ := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ w x * Δ x := by
    filter_upwards [hΔ, hw] with x hx hx'
    exact mul_nonneg hx'.le hx
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h
  have hz : ∀ᵐ x ∂μ, w x * Δ x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm
  apply hne
  filter_upwards [hw, hz] with x hx he
  exact (mul_eq_zero.mp he).resolve_left hx.ne'
private theorem sunPolar_weighted_neg {w : X → ℝ}
    (hΔ : ∀ᵐ x ∂μ, Δ x ≤ 0) (hne : ¬ ∀ᵐ x ∂μ, Δ x = 0)
    (hw : ∀ᵐ x ∂μ, 0 < w x) (hi : Integrable (fun x => w x * Δ x) μ) :
    (∫ x, w x * Δ x ∂μ) < 0 := by
  have h₁ : ∀ᵐ x ∂μ, 0 ≤ -Δ x := hΔ.mono fun _ hx => neg_nonneg.mpr hx
  have h₂ : ¬ ∀ᵐ x ∂μ, -Δ x = 0 := fun h =>
    hne (h.mono fun _ hx => neg_eq_zero.mp hx)
  have h₃ : Integrable (fun x => w x * -Δ x) μ := by
    simp only [mul_neg]
    exact hi.neg
  have h := sunPolar_weighted_pos (Δ := fun x => -Δ x) h₁ h₂ hw h₃
  simpa only [mul_neg, integral_neg, neg_pos] using h
theorem sunPolar_orientation {w v : X → ℝ}
    (hs : (∀ᵐ x ∂μ, 0 ≤ Δ x) ∨ (∀ᵐ x ∂μ, Δ x ≤ 0))
    (hw : ∀ᵐ x ∂μ, 0 < w x) (hv : ∀ᵐ x ∂μ, 0 < v x)
    (hi : Integrable (fun x => w x * Δ x) μ)
    (hj : Integrable (fun x => v x * Δ x) μ) :
    (0 < (∫ x, w x * Δ x ∂μ) ∧ 0 < (∫ x, v x * Δ x ∂μ)) ∨
    ((∀ᵐ x ∂μ, Δ x = 0) ∧ (∫ x, w x * Δ x ∂μ) = 0 ∧ (∫ x, v x * Δ x ∂μ) = 0) ∨
    ((∫ x, w x * Δ x ∂μ) < 0 ∧ (∫ x, v x * Δ x ∂μ) < 0) := by
  by_cases hz : ∀ᵐ x ∂μ, Δ x = 0
  · have he (f : X → ℝ) : (∫ x, f x * Δ x ∂μ) = 0 := by
      have hh : (fun x => f x * Δ x) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with x hx
        rw [hx, mul_zero]
      exact (integral_congr_ae hh).trans (integral_zero _ _)
    exact Or.inr (Or.inl ⟨hz, he w, he v⟩)
  rcases hs with hp | hn
  · exact Or.inl ⟨sunPolar_weighted_pos hp hz hw hi, sunPolar_weighted_pos hp hz hv hj⟩
  · exact Or.inr (Or.inr ⟨sunPolar_weighted_neg hn hz hw hi, sunPolar_weighted_neg hn hz hv hj⟩)
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
structure SunArcEquations (d a τ k : ℝ) (u z : ℝ → ℝ) : Prop where
  order : 0 ≤ d
  width : d < a
  separated : a < (Real.pi+d)/2
  threshold : 0 < τ
  continuous : Continuous u
  monotone : AntitoneOn u (Icc 0 Real.pi)
  left : u a = τ
  right : u (sunR d a) = -τ
  mean : (∫ x in (0 : ℝ)..a, u x) + (∫ x in sunR d a..Real.pi, u x) = 0
  integrable : ∀ l r, IntervalIntegrable z volume l r
  primitive : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi →
    (∫ x in l..r, z x) = u l - u r
  scale : 0 < k
  nonnegative : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ z y
  equation : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), SunLogRow d a τ k z x
structure SunArcSystem (d a τ k : ℝ) (u z : ℝ → ℝ) : Prop
    extends SunArcEquations d a τ k u z where
  dual : 0 < d → SunDualData (sunGapMeasure d a) sunD (sunC d) (sunSlopeDiff d z) k
theorem SunArcSystem.zero_gap {d a τ k : ℝ} {u z : ℝ → ℝ}
    (h : SunArcSystem d a τ k u z) : d = 0 := by
  rcases h.order.eq_or_lt with he | hd
  · exact he.symm
  have ht : SunArcTrace d a τ u z :=
    ⟨hd, h.width, h.separated, h.threshold, h.continuous, h.monotone,
      h.left, h.right, h.mean, h.integrable, h.primitive⟩
  exact (ht.impossible_of_log h.scale h.nonnegative h.equation (h.dual hd)).elim
theorem SunArcSystem.equal_widths {a b τ k α : ℝ} {u z : ℝ → ℝ}
    (h : SunArcSystem (a-b) a τ k u z) (hlen : a + b = Real.pi * α) :
    a = Real.pi * α / 2 ∧ b = Real.pi * α / 2 := by
  have he := h.zero_gap
  constructor <;> linarith only [he, hlen]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory Filter Set
structure SunDensity (μ : Measure ℝ) (m : ℝ) (f ρ : ℝ → ℝ) : Prop where
  bounds : ∀ᵐ x ∂μ, ρ x ∈ Icc (0 : ℝ) 1
  integrable : Integrable ρ μ
  mass : (∫ x, ρ x ∂μ) = m
  first : Integrable (fun x => ρ x * f x) μ
  second : Integrable (fun x => ρ x * f x ^ 2) μ
noncomputable def sunWeightedVariance (μ : Measure ℝ) (m : ℝ) (f ρ : ℝ → ℝ) : ℝ :=
  (∫ x, ρ x * f x ^ 2 ∂μ) - (∫ x, ρ x * f x ∂μ) ^ 2 / m
noncomputable def sunMix (ρ η : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1-t) * ρ x + t * η x
variable {μ : Measure ℝ} {m : ℝ} {f ρ η : ℝ → ℝ}
private theorem sunMix_product {g : ℝ → ℝ} (t : ℝ)
    (hρ : Integrable (fun x => ρ x * g x) μ) (hη : Integrable (fun x => η x * g x) μ) :
    Integrable (fun x => sunMix ρ η t x * g x) μ ∧
    (∫ x, sunMix ρ η t x * g x ∂μ) =
      (1-t) * (∫ x, ρ x * g x ∂μ) + t * (∫ x, η x * g x ∂μ) := by
  have hi := hρ.const_mul (1-t)
  have hj := hη.const_mul t
  simp only [sunMix, add_mul, mul_assoc]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, integral_const_mul, integral_const_mul]
theorem SunDensity.mix (hρ : SunDensity μ m f ρ) (hη : SunDensity μ m f η)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : SunDensity μ m f (sunMix ρ η t) := by
  have hi := hρ.integrable.const_mul (1-t)
  have hj := hη.integrable.const_mul t
  refine ⟨?_, hi.add hj, ?_, (sunMix_product t hρ.first hη.first).1,
    (sunMix_product t hρ.second hη.second).1⟩
  · filter_upwards [hρ.bounds, hη.bounds] with x hx hy
    have hu := sub_nonneg.mpr ht.2
    exact ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg ht.1 hy.1),
      (add_le_add (mul_le_of_le_one_right hu hx.2)
        (mul_le_of_le_one_right ht.1 hy.2)).trans (sub_add_cancel 1 t).le⟩
  · unfold sunMix
    rw [integral_add hi hj, integral_const_mul, integral_const_mul, hρ.mass, hη.mass]
    ring
private theorem sun_variance_slope {m d A B S T : ℝ} (hm : 0 < m) (hd : A = m*d)
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      (1-t)*S + t*T - ((1-t)*A + t*B)^2 / m ≤ S - A^2 / m) :
    T - 2*d*B ≤ S - 2*d*A := by
  let D := (T - 2*d*B) - (S - 2*d*A)
  let K := (B-A)^2 / m
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) hm.le
  have he (t : ℝ) :
      (1-t)*S + t*T - ((1-t)*A + t*B)^2 / m =
      S - A^2 / m + t * (D - t*K) := by
    unfold D K
    rw [hd]
    field_simp [hm.ne']
    ring
  by_contra! hlt
  have hD : 0 < D := sub_pos.mpr hlt
  have hp := add_pos_of_nonneg_of_pos hK one_pos
  let t := min 1 (D / (K+1))
  have ht : 0 < t := lt_min one_pos (div_pos hD hp)
  have hb : t * (K+1) ≤ D := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hs : 0 < D - t*K := by linarith only [ht, hb]
  have hu := h t ⟨ht.le, min_le_left _ _⟩
  rw [he] at hu
  exact (lt_add_of_pos_right _ (mul_pos ht hs)).not_ge hu
theorem SunDensity.score (hρ : SunDensity μ m f ρ) (d q : ℝ) :
    Integrable (fun x => ρ x * ((f x - d)^2 - q)) μ ∧
    (∫ x, ρ x * ((f x - d)^2 - q) ∂μ) =
      (∫ x, ρ x * f x^2 ∂μ) - 2*d * (∫ x, ρ x * f x ∂μ) + (d^2-q)*m := by
  have he (x : ℝ) : ρ x * ((f x - d)^2 - q) =
      ρ x * f x^2 - 2*d * (ρ x * f x) + (d^2-q) * ρ x := by ring
  have hi := hρ.first.const_mul (2*d)
  have hj := hρ.integrable.const_mul (d^2-q)
  simp only [he]
  have hsub : Integrable (fun x => ρ x * f x^2 - 2*d * (ρ x * f x)) μ := hρ.second.sub hi
  refine ⟨hsub.add hj, ?_⟩
  rw [integral_add hsub hj, integral_sub hρ.second hi,
    integral_const_mul, integral_const_mul, hρ.mass]
theorem sun_variance_first_variation (hm : 0 < m) (hρ : SunDensity μ m f ρ)
    (hopt : ∀ σ, SunDensity μ m f σ →
      sunWeightedVariance μ m f σ ≤ sunWeightedVariance μ m f ρ)
    {d : ℝ} (hd : (∫ x, ρ x * f x ∂μ) = m * d) (hη : SunDensity μ m f η) (q : ℝ) :
    (∫ x, η x * ((f x - d)^2 - q) ∂μ) ≤ (∫ x, ρ x * ((f x - d)^2 - q) ∂μ) := by
  rw [(hη.score d q).2, (hρ.score d q).2]
  refine add_le_add ?_ le_rfl
  refine sun_variance_slope hm hd ?_
  intro t ht
  have h := hopt _ (hρ.mix hη ht)
  unfold sunWeightedVariance at h
  rw [(sunMix_product t hρ.second hη.second).2, (sunMix_product t hρ.first hη.first).2] at h
  exact h
theorem sun_threshold_of_variance_max (hm : 0 < m) (hρ : SunDensity μ m f ρ)
    (hopt : ∀ σ, SunDensity μ m f σ →
      sunWeightedVariance μ m f σ ≤ sunWeightedVariance μ m f ρ)
    {d q : ℝ} (hd : (∫ x, ρ x * f x ∂μ) = m * d) (hη : SunDensity μ m f η)
    (hquantile : ∀ᵐ x ∂μ, (q < (f x - d)^2 → η x = 1) ∧ ((f x - d)^2 < q → η x = 0)) :
    ∀ᵐ x ∂μ, (q < (f x - d)^2 → ρ x = 1) ∧ ((f x - d)^2 < q → ρ x = 0) := by
  let g (x : ℝ) := (f x - d)^2 - q
  let Δ (x : ℝ) := η x * g x - ρ x * g x
  have hn : 0 ≤ᵐ[μ] Δ := by
    filter_upwards [hρ.bounds, hquantile] with x hx hq
    change 0 ≤ η x * g x - ρ x * g x
    rw [← sub_mul]
    rcases lt_trichotomy q ((f x-d)^2) with h | h | h
    · rw [hq.1 h]
      exact mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h.le)
    · rw [show g x = 0 from sub_eq_zero.mpr h.symm, mul_zero]
    · rw [hq.2 h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.1) (sub_nonpos.mpr h.le)
  have hi := (hη.score d q).1
  have hj := (hρ.score d q).1
  have hz : (∫ x, Δ x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    unfold Δ g
    rw [integral_sub hi hj]
    exact sub_nonpos.mpr (sun_variance_first_variation hm hρ hopt hd hη q)
  have he : Δ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hj)).mp hz
  filter_upwards [he, hquantile] with x hx hq
  change η x * g x - ρ x * g x = 0 at hx
  have heq (hg : g x ≠ 0) : ρ x = η x :=
    (mul_right_cancel₀ hg (sub_eq_zero.mp hx)).symm
  exact ⟨fun h => (heq (sub_pos.mpr h).ne').trans (hq.1 h),
    fun h => (heq (sub_neg.mpr h).ne).trans (hq.2 h)⟩
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
def SunArcMoments (Γ : Set ℝ) (a b β : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) →
    (∫ x in Γ, f x) = (∫ x in -a..a, f (x+β)) +
      ∫ x in Real.pi-b..Real.pi+b, f (x+β)
theorem sun_two_windows {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) :
    (∫ x in symArcs t 2, f x) =
      (∫ x in -(Real.pi*t/2)..(Real.pi*t/2), f x) +
      (∫ x in Real.pi-Real.pi*t/2..Real.pi+Real.pi*t/2, f x) := by
  let Γ := symArcs t 2
  let h := Real.pi*t/2
  let g (x : ℝ) := f (x+Real.pi)
  have hg : Continuous g := hc.comp (continuous_id.add continuous_const)
  have hm := measurableSet_symArcs t 2
  have hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hπ : Function.Periodic (diskDensity Γ) Real.pi := by
    have hper := diskDensity_symArcs_periodic t (show 0 < (2 : ℕ) from Nat.succ_pos 1)
    rw [Nat.cast_ofNat, show 2 * Real.pi / 2 = Real.pi by ring] at hper
    exact hper
  have hi : (∫ x in Γ, g x) = ∫ x in Γ, f x := by
    let w (x : ℝ) := diskDensity Γ x * f x
    have hw : Function.Periodic w (2 * Real.pi) := (diskDensity_periodic Γ).mul hp
    have he (x : ℝ) : diskDensity Γ x * g x = w (x+Real.pi) := by
      unfold w g
      rw [hπ x]
    have hi := hw.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hi
    rw [← diskDensity_mul_integral hs hm g, ← diskDensity_mul_integral hs hm f]
    simp only [he]
    rw [intervalIntegral.integral_comp_add_right w, zero_add, add_comm (2 * Real.pi), hi]
  have hfg : Function.Periodic (fun x => f x + g x) Real.pi := by
    intro x
    change f (x+Real.pi) + f (x+Real.pi+Real.pi) = f x + f (x+Real.pi)
    rw [add_assoc, ← two_mul Real.pi, hp x, add_comm]
  have he := two_arc_window_integral (f := fun x => f x + g x) ht (hc.add hg) hfg
  have hsub : Γ ⊆ Icc (0 : ℝ) (2 * Real.pi) := hs.trans Ico_subset_Icc_self
  have hfΓ : IntegrableOn f Γ volume := hc.integrableOn_Icc.mono_set hsub
  have hgΓ : IntegrableOn g Γ volume := hg.integrableOn_Icc.mono_set hsub
  rw [integral_add hfΓ hgΓ,
    hi, intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at he
  have he' : (∫ x in -h..h, g x) = ∫ x in Real.pi-h..Real.pi+h, f x := by
    rw [show Real.pi-h = -h+Real.pi by ring, add_comm Real.pi h]
    exact intervalIntegral.integral_comp_add_right f Real.pi
  change (∫ x in Γ, f x) = (∫ x in -h..h, f x) + (∫ x in Real.pi-h..Real.pi+h, f x)
  rw [← he']
  linarith only [he]
theorem sun_arc_transfer {Γ : Set ℝ} {α β : ℝ}
    (_hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (_hm : MeasurableSet Γ)
    (ha : α ∈ Ioo (0 : ℝ) 1) (he : SunArcMoments Γ (Real.pi*α/2) (Real.pi*α/2) β)
    (f : ℝ → ℝ) (hc : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) :
    (∫ x in Γ, f x) = ∫ x in symArcs α 2, f (x+β) := by
  have hc' : Continuous (fun x => f (x+β)) := hc.comp (continuous_id.add continuous_const)
  have hp' : Function.Periodic (fun x => f (x+β)) (2 * Real.pi) := by
    intro x
    change f (x + 2 * Real.pi + β) = f (x+β)
    rw [add_right_comm, hp (x+β)]
  exact (he f hc hp).trans (sun_two_windows ha hc' hp').symm
theorem sun_arc_second_moment {Γ : Set ℝ} {α β : ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (ha : α ∈ Ioo (0 : ℝ) 1) (he : SunArcMoments Γ (Real.pi*α/2) (Real.pi*α/2) β) :
    (∫ x in Γ, Real.cos (2 * (x-β))) = 2 * Real.sin (Real.pi * α) := by
  let f (x : ℝ) := Real.cos (2 * (x-β))
  have hc : Continuous f :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro x
    unfold f
    rw [show 2 * (x + 2 * Real.pi - β) = 2 * (x-β) + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  refine (sun_arc_transfer hs hm ha he f hc hp).trans ?_
  simp only [f, add_sub_cancel_right]
  exact second_moment_of_symmetric (E := symArcs α 2) ha (by simp) (by simp)
theorem sun_arc_rotation {Γ : Set ℝ} {α β : ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (ha : α ∈ Ioo (0 : ℝ) 1) (he : SunArcMoments Γ (Real.pi*α/2) (Real.pi*α/2) β) :
    ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α 2)) = 0 ∧
      volume (rotSet ϕ (symArcs α 2) \ Γ) = 0 := by
  have htwo : 0 < (2 : ℕ) := Nat.succ_pos 1
  apply rotation_of_fourierSaturation hs hm ha htwo
  apply (fourierSaturation_iff hs hv ha htwo).mpr
  refine ⟨β, ?_⟩
  rw [Nat.cast_ofNat]
  exact (sun_arc_second_moment hs hm ha he).ge
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem sun_eval_over (p : TrigPoly) {S : Finset ℕ}
    (hs : angularSupport p ⊆ S) (x : ℝ) :
    trigEval p x = ∑ n ∈ S, radialCoeff p x n := by
  rw [← polarTrace_one]
  simp only [polarTrace, one_pow, one_mul]
  refine Finset.sum_subset hs ?_
  intro n _ hn
  obtain ⟨hc, ht⟩ := wx_coeff_zero p n hn
  simp only [radialCoeff, hc, ht, zero_mul, add_zero]
private theorem sun_energy_over (p : TrigPoly) {S : Finset ℕ}
    (hs : angularSupport p ⊆ S) :
    dirichletEnergy p = Real.pi * ∑ n ∈ S, (n : ℝ) * wxMode p n := by
  rw [wx_energy]
  refine congrArg (Real.pi * ·) (Finset.sum_subset hs ?_)
  intro n _ hn
  obtain ⟨hc, ht⟩ := wx_coeff_zero p n hn
  simp [wxMode, hc, ht]
theorem sun_rotate_trial (p : TrigPoly) (β : ℝ) :
    ∃ q : TrigPoly, (∀ x, trigEval q x = trigEval p (x+β)) ∧
      dirichletEnergy q = dirichletEnergy p := by
  have hc : ∀ n, radialCoeff p β n ≠ 0 → n ∈ angularSupport p := by
    intro n hn
    by_contra h
    obtain ⟨ha, hb⟩ := wx_coeff_zero p n h
    exact hn (by simp [radialCoeff, ha, hb])
  have ht : ∀ n : ℕ, tangentialCoeff p β (n+1) ≠ 0 → n ∈ Finset.range (wxDegree p) := by
    intro n hn
    have hs : n+1 ∈ angularSupport p := by
      by_contra h
      obtain ⟨ha, hb⟩ := wx_coeff_zero p (n+1) h
      exact hn (by simp [tangentialCoeff, ha, hb])
    exact Finset.mem_range.mpr ((Nat.lt_succ_self n).trans (Finset.mem_range.mp (wxDegree_sub p hs)))
  let q : TrigPoly :=
    (Finsupp.onFinset (angularSupport p) (radialCoeff p β) hc,
      Finsupp.onFinset (Finset.range (wxDegree p)) (fun n => tangentialCoeff p β (n+1)) ht)
  have hcq (n : ℕ) : q.1 n = radialCoeff p β n := by
    simp only [q, Finsupp.onFinset_apply]
  have htq (n : ℕ) : sineCoeff q n = tangentialCoeff p β n := by
    cases n with
    | zero => simp [sineCoeff, tangentialCoeff]
    | succ j => simp [sineCoeff, q, Finsupp.onFinset_apply]
  let S := angularSupport q ∪ angularSupport p
  have hq : angularSupport q ⊆ S := Finset.subset_union_left
  have hp : angularSupport p ⊆ S := Finset.subset_union_right
  refine ⟨q, ?_, ?_⟩
  · intro x
    rw [sun_eval_over q hq, sun_eval_over p hp]
    refine Finset.sum_congr rfl ?_
    intro n _
    unfold radialCoeff
    rw [hcq, htq]
    unfold radialCoeff tangentialCoeff
    rw [mul_add (n : ℝ) x β, Real.cos_add, Real.sin_add]
    ring
  · rw [sun_energy_over q hq, sun_energy_over p hp]
    refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
    intro n _
    have he : wxMode q n = wxMode p n := by
      change q.1 n ^ 2 + sineCoeff q n ^ 2 = wxMode p n
      rw [hcq, htq, wx_rotate_sq]
    rw [he]
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
noncomputable def sunK (t : ℝ) : ℝ := -Real.log (2 * |Real.sin (t/2)|)
theorem sunK_neg (t : ℝ) : sunK (-t) = sunK t := by
  unfold sunK
  rw [neg_div, Real.sin_neg, abs_neg]
theorem sunK_sub_add {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) Real.pi)
    (hy : y ∈ Ioo (0 : ℝ) Real.pi) (hne : x ≠ y) :
    sunK (x-y) - sunK (x+y) = sunD x y := by
  obtain ⟨hx₀, hxπ⟩ := hx
  obtain ⟨hy₀, hyπ⟩ := hy
  have hp : 0 < Real.sin ((x+y)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hn : 0 < |Real.sin ((x-y)/2)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show (x-y)/2 = -((y-x)/2) by ring, Real.sin_neg, abs_neg]
      exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  unfold sunK sunD
  rw [abs_of_pos hp, Real.log_mul two_ne_zero hn.ne', Real.log_mul two_ne_zero hp.ne',
    Real.log_div hp.ne' hn.ne']
  ring
def sunOddDomain (d a : ℝ) := Ioo d a ∪ Ioo (-a) (-d)
noncomputable def sunOddTest (d a : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Ioo d a).indicator w x - (Ioo d a).indicator w (-x)
theorem sunOddTest_neg (d a : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    sunOddTest d a w (-x) = -sunOddTest d a w x := by
  unfold sunOddTest
  rw [neg_neg, neg_sub]
theorem sunOddTest_pos {d a x : ℝ} (hd : 0 ≤ d) (hx : x ∈ Ioo d a) (w : ℝ → ℝ) :
    sunOddTest d a w x = w x := by
  have hn : -x ∉ Ioo d a := fun h => by linarith only [hd, hx.1, h.1]
  rw [sunOddTest, indicator_of_mem hx, indicator_of_notMem hn, sub_zero]
theorem sunOdd_split {d a : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    {f : ℝ → ℝ} (hf : IntegrableOn f (sunOddDomain d a)) :
    (∫ x in sunOddDomain d a, f x) = ∫ x, f x + f (-x) ∂sunGapMeasure d a := by
  have h₁ : IntegrableOn f (Ioo d a) := hf.mono_set subset_union_left
  have h₂ : IntegrableOn f (Ioo (-a) (-d)) := hf.mono_set subset_union_right
  have hdis : Disjoint (Ioo d a) (Ioo (-a) (-d)) :=
    Set.disjoint_left.mpr fun _ hx hy => by linarith only [hd, hx.1, hy.2]
  have hi : IntervalIntegrable f volume (-a) (-d) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_neg ha)).mpr h₂
  have hs : IntervalIntegrable (fun x => f (-x)) volume d a := by
    simpa only [zero_sub, neg_neg] using hi.symm.comp_sub_left 0
  have h₃ := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp hs
  unfold sunOddDomain sunGapMeasure
  rw [setIntegral_union hdis measurableSet_Ioo h₁ h₂, integral_add h₁ h₃]
  have he := intervalIntegral.integral_comp_neg (a := d) (b := a) f
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le (neg_le_neg ha),
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc] at he
  exact congrArg ((∫ x in Ioo d a, f x) + ·) he.symm
theorem sunOddTest_square {d a : ℝ} (hd : 0 ≤ d) (ha : d ≤ a) {w : ℝ → ℝ}
    (hi : IntegrableOn (fun x => sunOddTest d a w x ^ 2) (sunOddDomain d a)) :
    (∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2) =
      2 * ∫ x, w x ^ 2 ∂sunGapMeasure d a := by
  rw [sunOdd_split hd ha hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
    with x hx
  rw [sunOddTest_neg, sunOddTest_pos hd hx]
  ring
noncomputable def sunOddPotential (d a : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in sunOddDomain d a, sunK (x-y) * sunOddTest d a w y
def SunOddRow (d a : ℝ) (w : ℝ → ℝ) (x : ℝ) : Prop :=
  IntegrableOn (fun y => sunK (x-y) * sunOddTest d a w y) (sunOddDomain d a)
theorem sunOddPotential_pair {d a x : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a ≤ Real.pi) (hx : x ∈ Ioo d a) {w : ℝ → ℝ}
    (hp : SunOddRow d a w x) (hn : SunOddRow d a w (-x)) :
    sunOddPotential d a w x = (∫ y, sunD x y * w y ∂sunGapMeasure d a) ∧
    sunOddPotential d a w (-x) = -(∫ y, sunD x y * w y ∂sunGapMeasure d a) := by
  have hx' : x ∈ Ioo (0 : ℝ) Real.pi := ⟨hd.trans_lt hx.1, hx.2.trans_le hπ⟩
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y :=
    (Measure.ae_ne volume x).mono fun _ hy => Ne.symm hy
  unfold sunOddPotential
  unfold SunOddRow at hp hn
  rw [sunOdd_split hd ha hp, sunOdd_split hd ha hn, ← integral_neg]
  constructor
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a)),
      ae_restrict_of_ae hne] with y hy hxy
    have hy' : y ∈ Ioo (0 : ℝ) Real.pi := ⟨hd.trans_lt hy.1, hy.2.trans_le hπ⟩
    rw [sunOddTest_neg, sunOddTest_pos hd hy, sub_neg_eq_add, ← sunK_sub_add hx' hy' hxy]
    ring
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a)),
      ae_restrict_of_ae hne] with y hy hxy
    have hy' : y ∈ Ioo (0 : ℝ) Real.pi := ⟨hd.trans_lt hy.1, hy.2.trans_le hπ⟩
    rw [sunOddTest_neg, sunOddTest_pos hd hy, show -x-y = -(x+y) by ring,
      show -x - -y = -(x-y) by ring, sunK_neg, sunK_neg, ← sunK_sub_add hx' hy' hxy]
    ring
structure SunOddIntegrable (d a : ℝ) (w : ℝ → ℝ) : Prop where
  rows : ∀ᵐ x ∂sunGapMeasure d a, SunOddRow d a w x ∧ SunOddRow d a w (-x)
  square : IntegrableOn (fun x => sunOddTest d a w x ^ 2) (sunOddDomain d a)
  quad : IntegrableOn (fun x => sunOddTest d a w x * sunOddPotential d a w x)
    (sunOddDomain d a)
theorem sunOddTest_quadratic {d a : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a ≤ Real.pi) {w : ℝ → ℝ} (hi : SunOddIntegrable d a w) :
    (∫ x in sunOddDomain d a, sunOddTest d a w x * sunOddPotential d a w x) =
      2 * ∫ x, w x * (∫ y, sunD x y * w y ∂sunGapMeasure d a) ∂sunGapMeasure d a := by
  rw [sunOdd_split hd ha hi.quad, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.rows, ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := d) (b := a))] with x hrow hx
  obtain ⟨hp, hn⟩ := sunOddPotential_pair hd ha hπ hx hrow.1 hrow.2
  rw [sunOddTest_neg, sunOddTest_pos hd hx, hp, hn]
  ring
def SunOddBound (d a : ℝ) (w : ℝ → ℝ) (k : ℝ) : Prop :=
  (∫ x in sunOddDomain d a, sunOddTest d a w x * sunOddPotential d a w x) ≤
    k * ∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2
theorem sun_dual_of_odd_test {d a k : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a ≤ Real.pi) {w : ℝ → ℝ} (hi : SunOddIntegrable d a w)
    (hb : SunOddBound d a w k) :
    (∫ x, w x * (∫ y, sunD x y * w y ∂sunGapMeasure d a) ∂sunGapMeasure d a) ≤
      k * ∫ x, w x ^ 2 ∂sunGapMeasure d a := by
  unfold SunOddBound at hb
  rw [sunOddTest_quadratic hd ha hπ hi, sunOddTest_square hd ha hi.square,
    mul_left_comm k] at hb
  exact le_of_mul_le_mul_left hb zero_lt_two
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem sun_middle_subset {s : ℝ} (hπ : s < Real.pi) :
    Set.Ioo (Real.pi-s) (Real.pi+s) ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  intro x hx
  exact ⟨(sub_pos.mpr hπ).le.trans hx.1.le, hx.2.trans (by linarith only [hπ])⟩
theorem sun_middle_window {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    let Γ := Set.Ioo (Real.pi-Real.pi*α) (Real.pi+Real.pi*α)
    Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet Γ ∧
      volume Γ = ENNReal.ofReal (2 * Real.pi * α) := by
  have hπ : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  refine ⟨sun_middle_subset hπ, measurableSet_Ioo, ?_⟩
  rw [Real.volume_Ioo, show Real.pi+Real.pi*α - (Real.pi-Real.pi*α) =
    2 * Real.pi * α by ring]
private theorem sun_window_translate {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ x in Set.Ioo (Real.pi-s) (Real.pi+s), f (x + -Real.pi)) =
      ∫ x in Set.Ioo (-s) s, f x := by
  have hu : Real.pi - s ≤ Real.pi + s := by linarith only [hs]
  have hv : -s ≤ s := by linarith only [hs]
  have h := intervalIntegral.integral_comp_add_right (a := Real.pi-s) (b := Real.pi+s)
    f (-Real.pi)
  rw [show Real.pi - s + -Real.pi = -s by ring, show Real.pi + s + -Real.pi = s by ring,
    intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hv,
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc] at h
  exact h
theorem sun_odd_trial_lower {s : ℝ} (hs : 0 < s) (hπ : s < Real.pi) (p : TrigPoly)
    (ho : ∀ x : ℝ, trigEval p (-x) = -trigEval p x) :
    steklovEig 1 (Set.Ioo (Real.pi-s) (Real.pi+s)) *
      (∫ x in Set.Ioo (-s) s, (trigEval p x)^2) ≤ dirichletEnergy p := by
  obtain ⟨q, hq, he⟩ := sun_rotate_trial p (-Real.pi)
  have hv : 0 < volume (Set.Ioo (Real.pi-s) (Real.pi+s)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hs])
  have hz : (∫ x in Set.Ioo (Real.pi-s) (Real.pi+s), trigEval q x) = 0 := by
    simp only [hq]
    rw [sun_window_translate hs (trigEval p)]
    have h := intervalIntegral.integral_comp_neg (a := -s) (b := s) (trigEval p)
    simp only [neg_neg, ho, intervalIntegral.integral_neg] at h
    rw [intervalIntegral.integral_of_le (show -s ≤ s by linarith only [hs]),
      ← restrict_Ioo_eq_restrict_Ioc] at h
    linarith only [h]
  have hm : bdryL2 (Set.Ioo (Real.pi-s) (Real.pi+s)) q =
      ∫ x in Set.Ioo (-s) s, (trigEval p x)^2 := by
    simp only [bdryL2, hq]
    exact sun_window_translate hs (fun y => (trigEval p y)^2)
  have h := first_mul_mass_le (sun_middle_subset hπ) measurableSet_Ioo hv q hz
  rwa [hm, he] at h
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def sunLogEnergy (d a : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ x in sunOddDomain d a, sunOddTest d a w x * sunOddPotential d a w x
private theorem sunDual_young {S : Set ℝ} {w v : ℝ → ℝ}
    (hw : IntegrableOn (fun x => w x ^ 2) S)
    (hv : IntegrableOn (fun x => v x ^ 2) S)
    (hi : IntegrableOn (fun x => w x * v x) S) (k : ℝ) :
    2*k * (∫ x in S, w x * v x) ≤
      k^2 * (∫ x in S, w x ^ 2) + ∫ x in S, v x ^ 2 := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hw.const_mul (k^2)) hv]
  refine integral_mono (hi.const_mul (2*k)) ((hw.const_mul (k^2)).add hv) ?_
  intro x
  change 2*k * (w x * v x) ≤ k^2 * w x ^ 2 + v x ^ 2
  linarith only [sq_nonneg (k * w x - v x)]
theorem sun_odd_trial_bound {d a s k : ℝ} (hd : 0 ≤ d)
    (hs : 0 < s) (ha : a ≤ s) (hπ : s < Real.pi) (hk : 0 < k)
    (hl : Real.pi ≤ k * steklovEig 1 (Ioo (Real.pi-s) (Real.pi+s)))
    {w : ℝ → ℝ} (hi : SunOddIntegrable d a w)
    (p : TrigPoly) (ho : ∀ x : ℝ, trigEval p (-x) = -trigEval p x)
    (hp : IntegrableOn (fun x => sunOddTest d a w x * trigEval p x) (sunOddDomain d a)) :
    Real.pi * (2*k * (∫ x in sunOddDomain d a, sunOddTest d a w x * trigEval p x)) ≤
      Real.pi * (k^2 * ∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2) +
      k * dirichletEnergy p := by
  have hsub : sunOddDomain d a ⊆ Ioo (-s) s := by
    rintro x (hx | hx)
    · exact ⟨by linarith [hx.1], hx.2.trans_le ha⟩
    · exact ⟨(neg_le_neg ha).trans_lt hx.1, by linarith [hx.2]⟩
  let W := sunOddTest d a w
  let V := trigEval p
  have hv : IntegrableOn (fun x => V x ^ 2) (Ioo (-s) s) :=
    ((analyticOnNhd_trigEval p).continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm := setIntegral_mono_set hv
    (Eventually.of_forall (fun x => sq_nonneg (V x))) (Eventually.of_forall (fun _ hx => hsub hx))
  have hb := sun_odd_trial_lower hs hπ p ho
  have hn : 0 ≤ ∫ x in Ioo (-s) s, V x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hl' := mul_le_mul_of_nonneg_right hl hn
  rw [mul_assoc] at hl'
  have hlast := hl'.trans (mul_le_mul_of_nonneg_left hb hk.le)
  have hy := sunDual_young (w := W) (v := V) hi.square (hv.mono_set hsub) hp k
  refine (mul_le_mul_of_nonneg_left hy Real.pi_pos.le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hm Real.pi_pos.le).trans hlast)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def sunSineMoment (S : Set ℝ) (W : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ x in S, W x * Real.sin (((i+1 : ℕ) : ℝ) * x)
noncomputable def sunSineSum (S : Set ℝ) (W : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (sunSineMoment S W i)^2 / ((i+1 : ℕ) : ℝ)
theorem sun_sine_polynomial {S : Set ℝ} {W : ℝ → ℝ}
    (hi : IntegrableOn W S) (N : ℕ) :
    ∃ p : TrigPoly, (∀ x, trigEval p (-x) = -trigEval p x) ∧
      IntegrableOn (fun x => W x * trigEval p x) S ∧
      (∫ x in S, W x * trigEval p x) = sunSineSum S W N ∧
      dirichletEnergy p = Real.pi * sunSineSum S W N := by
  let c (i : ℕ) := sunSineMoment S W i / ((i+1 : ℕ) : ℝ)
  let a : ℕ →₀ ℝ := Finsupp.onFinset (Finset.range N) (fun i => if i < N then c i else 0)
    (fun i h => Finset.mem_range.mpr (by by_contra hn; simp [hn] at h))
  have hs : a.support ⊆ Finset.range N := by
    intro i hi'
    have hh := Finsupp.mem_support_iff.mp hi'
    by_contra hn
    have hn' : ¬ i < N := fun h => hn (Finset.mem_range.mpr h)
    simp [a, Finsupp.onFinset_apply, hn'] at hh
  have ha (i : ℕ) (h : i ∈ Finset.range N) : a i = c i := by
    simp only [a, Finsupp.onFinset_apply, if_pos (Finset.mem_range.mp h)]
  let p : TrigPoly := (0, a)
  have he (x : ℝ) : trigEval p x =
      ∑ i ∈ Finset.range N, a i * Real.sin (((i+1 : ℕ) : ℝ) * x) := by
    simp only [p, trigEval, Finsupp.sum_zero_index, zero_add]
    exact Finsupp.sum_of_support_subset a hs
      (fun i b => b * Real.sin (((i+1 : ℕ) : ℝ) * x)) (by simp)
  have hw (i : ℕ) : IntegrableOn (fun x => W x * Real.sin (((i+1 : ℕ) : ℝ)*x)) S := by
    have hc : Continuous (fun x : ℝ => Real.sin (((i+1 : ℕ) : ℝ)*x)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact Integrable.mul_bdd (c := 1) hi hc.aestronglyMeasurable
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))
  have hf (x : ℝ) : W x * trigEval p x =
      ∑ i ∈ Finset.range N, a i * (W x * Real.sin (((i+1 : ℕ) : ℝ)*x)) := by
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [he, mul_neg, Real.sin_neg, Finset.sum_neg_distrib]
  · simp only [hf]
    exact integrable_finsetSum _ (fun i _ => (hw i).const_mul (a i))
  · simp only [hf]
    rw [integral_finsetSum _ (fun i _ => (hw i).const_mul (a i))]
    refine Finset.sum_congr rfl ?_
    intro i h
    rw [integral_const_mul, ha i h]
    change sunSineMoment S W i / ((i+1 : ℕ) : ℝ) * sunSineMoment S W i =
      sunSineMoment S W i ^ 2 / ((i+1 : ℕ) : ℝ)
    ring
  · simp only [p, dirichletEnergy, Finsupp.sum_zero_index, zero_add]
    rw [Finsupp.sum_of_support_subset a hs (fun i b => ((i+1 : ℕ) : ℝ) * b ^ 2) (by simp)]
    refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
    intro i h
    rw [ha i h]
    unfold c
    have hpos : 0 < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    field_simp
def SunSineExhaustion (d a : ℝ) (w : ℝ → ℝ) : Prop :=
  IntegrableOn (sunOddTest d a w) (sunOddDomain d a) ∧
  ∀ r : ℝ, r < sunLogEnergy d a w →
    ∃ N : ℕ, r < sunSineSum (sunOddDomain d a) (sunOddTest d a w) N
theorem sun_odd_bound_of_sine {d a s k : ℝ} (hd : 0 ≤ d)
    (hs : 0 < s) (ha : a ≤ s) (hπ : s < Real.pi) (hk : 0 < k)
    (hl : Real.pi ≤ k * steklovEig 1 (Ioo (Real.pi-s) (Real.pi+s)))
    {w : ℝ → ℝ} (hi : SunOddIntegrable d a w) (hA : SunSineExhaustion d a w) :
    SunOddBound d a w k := by
  change sunLogEnergy d a w ≤ k * ∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2
  by_contra! h
  obtain ⟨N, hN⟩ := hA.2 _ h
  obtain ⟨p, ho, hp, h₁, h₂⟩ := sun_sine_polynomial hA.1 N
  have hb := sun_odd_trial_bound hd hs ha hπ hk hl hi p ho hp
  rw [h₁, h₂] at hb
  have hlt := mul_lt_mul_of_pos_left hN (mul_pos Real.pi_pos hk)
  linarith only [hb, hlt]
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private theorem sunD_row_of_odd {d a x : ℝ} {w : ℝ → ℝ}
    (hd : 0 ≤ d) (hπ : a ≤ Real.pi) (hx : x ∈ Ioo d a)
    (hp : SunOddRow d a w x) (hn : SunOddRow d a w (-x)) :
    Integrable (fun y => sunD x y * w y) (sunGapMeasure d a) := by
  have hp' : IntegrableOn (fun y => sunK (x-y) * sunOddTest d a w y) (Ioo d a) :=
    IntegrableOn.mono_set hp subset_union_left
  have hn' : IntegrableOn (fun y => sunK (-x-y) * sunOddTest d a w y) (Ioo d a) :=
    IntegrableOn.mono_set hn subset_union_left
  refine Integrable.congr (hp'.sub hn') ?_
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y :=
    (Measure.ae_ne volume x).mono fun _ hy => Ne.symm hy
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a)),
    ae_restrict_of_ae hne] with y hy hxy
  change sunK (x-y) * sunOddTest d a w y - sunK (-x-y) * sunOddTest d a w y = _
  rw [← sub_mul, show -x-y = -(x+y) by ring, sunK_neg,
    sunK_sub_add ⟨hd.trans_lt hx.1, hx.2.trans_le hπ⟩
      ⟨hd.trans_lt hy.1, hy.2.trans_le hπ⟩ hxy, sunOddTest_pos hd hy]
private theorem sun_abs_slope_le {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) :
    |z-r| ≤ z + max (-(z-r)) 0 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hz, le_max_left (-(z-r)) (0 : ℝ)]
  · linarith only [hr, le_max_right (-(z-r)) (0 : ℝ)]
theorem SunArcEquations.rows {d a τ k : ℝ} {u z : ℝ → ℝ}
    (he : SunArcEquations d a τ k u z) (hd : 0 < d) (hπ : a ≤ Real.pi)
    (hi : SunOddIntegrable d a (sunNeg (sunSlopeDiff d z))) :
    SunRowIntegrable (sunGapMeasure d a) sunD (sunC d) (sunSlopeDiff d z) := by
  let w := sunNeg (sunSlopeDiff d z)
  have ht : SunArcTrace d a τ u z :=
    ⟨hd, he.width, he.separated, he.threshold, he.continuous, he.monotone,
      he.left, he.right, he.mean, he.integrable, he.primitive⟩
  have hmem : ∀ᵐ x ∂sunGapMeasure d a, x ∈ Ioo d a :=
    ae_restrict_mem measurableSet_Ioo
  have hD : ∀ᵐ x ∂sunGapMeasure d a, Integrable (fun y => sunD x y * w y)
      (sunGapMeasure d a) := by
    filter_upwards [hmem, hi.rows] with x hx hr
    exact sunD_row_of_odd hd.le hπ hx hr.1 hr.2
  refine ⟨?_, hD, ?_, ?_⟩
  · have hq : Integrable (sunSlopeDiff d z) (sunGapMeasure d a) := by
      have hh := (he.integrable (Real.pi+d-d) (Real.pi+d-a)).comp_sub_left (Real.pi+d)
      rw [sub_sub_cancel, sub_sub_cancel] at hh
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le he.width.le).mp
        ((he.integrable d a).sub hh)
    filter_upwards [ht.reflected_ae he.equation, hD, ht.kernel_bounds] with x hx hDx hK
    have hz : Integrable (fun y => sunD x y * z y) (sunGapMeasure d a) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le he.width.le).mp (hx.1.1 d a)
    have hC : Measurable (sunC d x) := by
      change Measurable (fun y => sunC d x y)
      unfold sunC sunD
      fun_prop
    refine (hz.add hDx).mono' (hC.aestronglyMeasurable.mul hq.aestronglyMeasurable) ?_
    filter_upwards [hK, ht.reflected_ae he.nonnegative] with y hy hzy
    change ‖sunC d x y * sunSlopeDiff d z y‖ ≤ sunD x y * z y + sunD x y * w y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1, ← mul_add]
    exact (mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (sun_abs_slope_le hzy.1 hzy.2) (hy.1.trans hy.2))
  · have hs : IntegrableOn (fun x => sunOddTest d a w x ^ 2) (Ioo d a) :=
      hi.square.mono_set subset_union_left
    refine Integrable.congr hs ?_
    filter_upwards [hmem] with x hx
    change sunOddTest d a w x ^ 2 = w x ^ 2
    rw [sunOddTest_pos hd.le hx]
  · have hs : IntegrableOn (fun x => sunOddTest d a w x * sunOddPotential d a w x)
        (Ioo d a) := hi.quad.mono_set subset_union_left
    refine Integrable.congr hs ?_
    filter_upwards [hmem, hi.rows] with x hx hr
    have hh := (sunOddPotential_pair hd.le he.width.le hπ hx hr.1 hr.2).1
    change sunOddTest d a w x * sunOddPotential d a w x =
      w x * (∫ y, sunD x y * w y ∂sunGapMeasure d a)
    rw [sunOddTest_pos hd.le hx]
    exact congrArg (w x * ·) hh
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology
noncomputable def sunAbelRadius (r t : ℝ) : ℝ :=
  ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖
noncomputable def sunAbelD (r x y : ℝ) : ℝ :=
  Real.log (sunAbelRadius r (x+y)) - Real.log (sunAbelRadius r (x-y))
theorem sunAbelRadius_sq {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    sunAbelRadius r t ^ 2 = 1 + r^2 - 2 * (r * Real.cos t) := by
  unfold sunAbelRadius
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
    norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one,
    one_mul, Complex.conj_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
theorem sunAbelRadius_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < sunAbelRadius r t := by
  unfold sunAbelRadius
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  intro h
  have hn := congrArg (fun z : ℂ => ‖z‖) h
  change ‖(1 : ℂ)‖ = ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ at hn
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hr.1.le,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hn
  exact hr.2.ne hn.symm
theorem sunAbelD_nonneg {r x y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) Real.pi) (hy : y ∈ Ioo (0 : ℝ) Real.pi) :
    0 ≤ sunAbelD r x y := by
  apply sub_nonneg.mpr
  apply Real.log_le_log (sunAbelRadius_pos hr _)
  have hs := mul_pos hr.1 (mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
    (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2))
  have hs' : sunAbelRadius r (x-y) ^ 2 ≤ sunAbelRadius r (x+y) ^ 2 := by
    rw [sunAbelRadius_sq hr.1.le, sunAbelRadius_sq hr.1.le, Real.cos_sub, Real.cos_add]
    linarith only [hs]
  exact (sq_le_sq₀ (sunAbelRadius_pos hr _).le (sunAbelRadius_pos hr _).le).mp hs'
theorem sunAbelRadius_one (t : ℝ) :
    sunAbelRadius 1 t = 2 * |Real.sin (t/2)| := by
  unfold sunAbelRadius
  rw [Complex.ofReal_one, one_mul, norm_sub_rev, mul_comm (t : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
theorem sunAbelD_tendsto {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) Real.pi) (hy : y ∈ Ioo (0 : ℝ) Real.pi) (hne : x ≠ y) :
    Tendsto (fun r => sunAbelD r x y) (𝓝[<] (1 : ℝ)) (𝓝 (sunD x y)) := by
  obtain ⟨hx₀, hxπ⟩ := hx
  obtain ⟨hy₀, hyπ⟩ := hy
  have hp : 0 < Real.sin ((x+y)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hn : 0 < |Real.sin ((x-y)/2)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show (x-y)/2 = -((y-x)/2) by ring, Real.sin_neg, abs_neg]
      exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have he : sunAbelD 1 x y = sunD x y := by
    rw [sunAbelD, sunAbelRadius_one, sunAbelRadius_one, abs_of_pos hp,
      Real.log_mul two_ne_zero hp.ne', Real.log_mul two_ne_zero hn.ne',
      sunD, Real.log_div hp.ne' hn.ne']
    ring
  have hc (t : ℝ) : Continuous (fun r => sunAbelRadius r t) := by
    unfold sunAbelRadius
    fun_prop
  have h₁ : sunAbelRadius 1 (x+y) ≠ 0 := by
    rw [sunAbelRadius_one, abs_of_pos hp]
    exact (mul_pos zero_lt_two hp).ne'
  have h₂ : sunAbelRadius 1 (x-y) ≠ 0 := by
    rw [sunAbelRadius_one]
    exact (mul_pos zero_lt_two hn).ne'
  have ht : ContinuousAt (fun r => sunAbelD r x y) 1 :=
    ((hc (x+y)).continuousAt.log h₁).sub ((hc (x-y)).continuousAt.log h₂)
  rw [← he]
  exact ht.continuousWithinAt
private theorem sunAbel_term (r t : ℝ) (n : ℕ) :
    (((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n / (n : ℂ)).re =
      r^n / (n : ℝ) * Real.cos ((n : ℝ) * t) := by
  have he : ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n / (n : ℂ) =
      ((r^n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * t : ℝ) : ℂ) * Complex.I) / ((n : ℝ) : ℂ) := by
    rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast, mul_assoc]
  rw [he, Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring
theorem sunAbel_cos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasSum (fun i : ℕ => r^(i+1) / ((i+1 : ℕ) : ℝ) *
      Real.cos (((i+1 : ℕ) : ℝ) * t)) (-Real.log (sunAbelRadius r t)) := by
  have hn : ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hs := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hn)
  rw [Complex.neg_re, Complex.log_re] at hs
  have he (i : ℕ) := sunAbel_term r t (i+1)
  simp only [Nat.cast_add, Nat.cast_one] at he ⊢
  simp only [he] at hs
  exact hs
theorem sunAbelD_hasSum {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (x y : ℝ) :
    HasSum (fun i : ℕ => 2 * r^(i+1) / ((i+1 : ℕ) : ℝ) *
      Real.sin (((i+1 : ℕ) : ℝ) * x) * Real.sin (((i+1 : ℕ) : ℝ) * y))
      (sunAbelD r x y) := by
  have hs := (sunAbel_cos hr (x-y)).sub (sunAbel_cos hr (x+y))
  rw [neg_sub_neg] at hs
  unfold sunAbelD
  convert! hs using 1
  funext i
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
theorem sunAbel_transfer {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {F : ℕ → X → ℝ} {f g : X → ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hg : Integrable g μ) (hp : ∀ x, 0 ≤ g x)
    (hb : ∀ i x, |F i x| ≤ r ^ i * g x) (ht : ∀ x, HasSum (fun i => F i x) (f x)) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, ∑ i ∈ Finset.range n, F i x ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  let P (n : ℕ) (x : X) := ∑ i ∈ Finset.range n, F i x
  let G (x : X) := (1-r)⁻¹ * g x
  have hm (n : ℕ) : AEStronglyMeasurable (P n) μ :=
    (integrable_finsetSum (Finset.range n) (fun i _ => hi i)).aestronglyMeasurable
  have hG : Integrable G μ := hg.const_mul _
  have bound (n : ℕ) (x : X) : ‖P n x‖ ≤ G x := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hb i x)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_le_hasSum (Finset.range n) (fun i _ => pow_nonneg hr.1.le i)
        (hasSum_geometric_of_lt_one hr.1.le hr.2)) (hp x)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => P n x) atTop (𝓝 (f x)) :=
    Eventually.of_forall fun x => (ht x).tendsto_sum_nat
  refine ⟨hG.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,
    tendsto_integral_of_dominated_convergence G hm hG
      (fun n => Eventually.of_forall (bound n)) hl⟩
  filter_upwards [hl] with x hx
  exact le_of_tendsto hx.norm (Eventually.of_forall fun n => bound n x)
private theorem sunAbel_sin_int {μ : Measure ℝ} {w : ℝ → ℝ}
    (hi : Integrable w μ) (i : ℕ) :
    Integrable (fun x => w x * Real.sin (((i+1 : ℕ) : ℝ) * x)) μ := by
  have hc : Continuous (fun x : ℝ => Real.sin (((i+1 : ℕ) : ℝ) * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact Integrable.mul_bdd (c := 1) hi hc.aestronglyMeasurable
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))
theorem sunAbel_sineMoment {d a : ℝ} {w : ℝ → ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hi : IntegrableOn (sunOddTest d a w) (sunOddDomain d a)) (i : ℕ) :
    sunSineMoment (sunOddDomain d a) (sunOddTest d a w) i =
      2 * ∫ x, w x * Real.sin (((i+1 : ℕ) : ℝ) * x) ∂sunGapMeasure d a := by
  unfold sunSineMoment
  rw [sunOdd_split hd ha (sunAbel_sin_int hi i), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
    with x hx
  rw [sunOddTest_neg, sunOddTest_pos hd hx, mul_neg, Real.sin_neg]
  ring
private theorem sunAbel_mode_bound {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (i : ℕ) (x y b c : ℝ) :
    |2 * r^(i+1) / ((i+1 : ℕ) : ℝ) *
      (b * Real.sin (((i+1 : ℕ) : ℝ) * x) * (c * Real.sin (((i+1 : ℕ) : ℝ) * y)))|
      ≤ r ^ i * (2 * (|b| * |c|)) := by
  have h₀ : 0 ≤ 2 * r^(i+1) := mul_nonneg zero_le_two (pow_nonneg hr.1.le _)
  have h₁ : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
  have hc : 0 ≤ 2 * r^(i+1) / ((i+1 : ℕ) : ℝ) := div_nonneg h₀ (zero_le_one.trans h₁)
  have hu : 2 * r^(i+1) / ((i+1 : ℕ) : ℝ) ≤ 2 * r^i := by
    refine (div_le_self h₀ h₁).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le
  rw [abs_mul, abs_of_nonneg hc, abs_mul, abs_mul, abs_mul,
    show r ^ i * (2 * (|b| * |c|)) = 2 * r^i * (|b| * |c|) by ring]
  exact mul_le_mul hu (mul_le_mul
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (hc.trans hu)
theorem sunAbel_pair_bound {d a r B : ℝ} {w : ℝ → ℝ}
    (hd : 0 ≤ d) (ha : d ≤ a) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hi : IntegrableOn (sunOddTest d a w) (sunOddDomain d a))
    (hb : ∀ N, sunSineSum (sunOddDomain d a) (sunOddTest d a w) N ≤ B) :
    Integrable (fun p : ℝ × ℝ => w p.1 * (sunAbelD r p.1 p.2 * w p.2))
      ((sunGapMeasure d a).prod (sunGapMeasure d a)) ∧
    2 * (∫ p : ℝ × ℝ, w p.1 * (sunAbelD r p.1 p.2 * w p.2)
      ∂(sunGapMeasure d a).prod (sunGapMeasure d a)) ≤ B := by
  let μ := sunGapMeasure d a
  have : SFinite μ := by unfold μ sunGapMeasure; infer_instance
  have hw : Integrable w μ := by
    have hu : IntegrableOn (sunOddTest d a w) (Ioo d a) := hi.mono_set subset_union_left
    refine Integrable.congr hu ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx using sunOddTest_pos hd hx w
  let v (i : ℕ) (x : ℝ) := w x * Real.sin (((i+1 : ℕ) : ℝ) * x)
  let c (i : ℕ) := 2 * r^(i+1) / ((i+1 : ℕ) : ℝ)
  let F (i : ℕ) (p : ℝ × ℝ) := c i * (v i p.1 * v i p.2)
  let G (p : ℝ × ℝ) := 2 * (|w p.1| * |w p.2|)
  let f (p : ℝ × ℝ) := w p.1 * (sunAbelD r p.1 p.2 * w p.2)
  have hF (i : ℕ) : Integrable (F i) (μ.prod μ) :=
    ((sunAbel_sin_int hw i).mul_prod (sunAbel_sin_int hw i)).const_mul (c i)
  have hG : Integrable G (μ.prod μ) := (hw.abs.mul_prod hw.abs).const_mul 2
  have hpos (p : ℝ × ℝ) : 0 ≤ G p :=
    mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hbound (i : ℕ) (p : ℝ × ℝ) : |F i p| ≤ r ^ i * G p :=
    sunAbel_mode_bound hr i p.1 p.2 (w p.1) (w p.2)
  have hsum (p : ℝ × ℝ) : HasSum (fun i => F i p) (f p) := by
    refine (((sunAbelD_hasSum hr p.1 p.2).mul_right (w p.2)).mul_left (w p.1)).congr_fun ?_
    intro i
    unfold F v c
    ring
  obtain ⟨hint, hlim⟩ := sunAbel_transfer hr hF hG hpos hbound hsum
  refine ⟨hint, le_of_tendsto (hlim.const_mul 2) (Eventually.of_forall ?_)⟩
  intro N
  refine le_trans ?_ (hb N)
  rw [integral_finsetSum _ (fun i _ => hF i), Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  change 2 * (∫ p, c i * (v i p.1 * v i p.2) ∂μ.prod μ) ≤ _
  rw [integral_const_mul, integral_prod_mul, sunAbel_sineMoment hd ha hi]
  change 2 * (c i * ((∫ x, v i x ∂μ) * ∫ x, v i x ∂μ)) ≤
    (2 * ∫ x, v i x ∂μ)^2 / ((i+1 : ℕ) : ℝ)
  let A := (2 * ∫ x, v i x ∂μ)^2 / ((i+1 : ℕ) : ℝ)
  have hA : 0 ≤ A := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  refine le_trans (b := r^(i+1) * A) ?_
    (mul_le_of_le_one_left hA (pow_le_one₀ hr.1.le hr.2.le))
  unfold c A
  exact le_of_eq (by ring)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} {t : ℝ}
theorem sun_quantile (hf : Measurable f) (ht : 0 < t) (hT : t < μ.real univ) :
    ∃ c : ℝ, μ.real {x | f x < c} ≤ t ∧ t ≤ μ.real {x | f x ≤ c} := by
  let F (c : ℝ) := {x | f x ≤ c}
  have hm : Monotone F := fun _ _ h _ hx => le_trans hx h
  have hme (c : ℝ) : MeasurableSet (F c) := measurableSet_le hf measurable_const
  let A := {c : ℝ | ENNReal.ofReal t ≤ μ (F c)}
  have hpos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  have ht' : ENNReal.ofReal t < μ univ := by
    rw [← ofReal_measureReal (μ := μ) (s := univ)]
    exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hT)).mpr hT
  have hne : A.Nonempty := by
    by_contra h
    have hu : (⋃ c, F c) = univ :=
      eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨f x, show f x ≤ f x from le_rfl⟩)
    apply ht'.not_ge
    rw [← hu, hm.measure_iUnion]
    exact iSup_le fun c => le_of_not_ge (fun hc => h ⟨c, hc⟩)
  have hlo : BddBelow A := by
    have hl : ∃ c, μ (F c) < ENNReal.ofReal t := by
      by_contra! h
      have hi : (⋂ c, F c) = ∅ := by
        ext x
        simp only [mem_iInter, F, mem_ofPred_eq, notMem_empty, iff_false]
        exact fun hx => (lt_irrefl (f x)) ((hx (f x - 1)).trans_lt (sub_lt_self _ one_pos))
      have hh := tendsto_measure_iInter_atBot (μ := μ)
        (fun i => (hme i).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
      rw [hi, measure_empty] at hh
      exact hpos.not_ge (ge_of_tendsto hh (Eventually.of_forall h))
    obtain ⟨c, hc⟩ := hl
    exact ⟨c, fun b hb => le_of_not_gt (fun h => hc.not_ge (le_trans hb (measure_mono (hm h.le))))⟩
  let c := sInf A
  refine ⟨c, ?_, ?_⟩
  · have hh : μ {x | f x < c} ≤ ENNReal.ofReal t := by
      let S (i : ℕ) := F (c - 1 / ((i : ℝ)+1))
      have hmon : Monotone S := by
        intro i j hij
        apply hm
        exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
          (by linarith only [show (i : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hij])) _
      have eq : {x | f x < c} = ⋃ i, S i := by
        ext x
        rw [mem_iUnion]
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := exists_nat_one_div_lt (sub_pos.mpr (show f x < c from hx))
          exact ⟨i, by change f x ≤ c - 1 / ((i : ℝ)+1); linarith⟩
        · rintro ⟨i, hi⟩
          exact lt_of_le_of_lt (show f x ≤ c - 1 / ((i : ℝ)+1) from hi)
            (sub_lt_self _ (by positivity))
      rw [eq, hmon.measure_iUnion]
      refine iSup_le (fun i => le_of_not_ge ?_)
      intro h
      have hc : c ≤ c - 1 / ((i : ℝ)+1) := csInf_le hlo h
      exact (sub_lt_self _ (show (0:ℝ) < 1 / ((i : ℝ)+1) by positivity)).not_ge hc
    simpa only [measureReal_def, ENNReal.toReal_ofReal ht.le] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh)
  · have hh := tendsto_measure_biInter_gt (μ := μ) (s := F) (a := c)
      (fun r _ => (hme r).nullMeasurableSet) (fun _ _ _ hij => hm hij)
      ⟨c+1, lt_add_one _, measure_ne_top _ _⟩
    have eq : (⋂ r > c, F r) = F c := by
      ext x
      simp only [F, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h => le_of_not_gt (fun h' => by
        obtain ⟨r, hr, hr'⟩ := exists_between h'
        exact hr'.not_ge (h r hr)), fun hx _ h => hx.trans h.le⟩
    rw [eq] at hh
    have hub : ENNReal.ofReal t ≤ μ (F c) := by
      refine ge_of_tendsto hh ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt hne (show sInf A < r from hr)
      exact le_trans hs (measure_mono (hm hsr.le))
    simpa only [measureReal_def, ENNReal.toReal_ofReal ht.le, F] using
      (ENNReal.toReal_mono (measure_ne_top μ _) hub)
structure SunLowerCut (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) (E : Set ℝ) : Prop where
  meas : MeasurableSet E
  mass : μ.real E = t
  lower : ∀ x ∈ E, ∀ y, f y < f x ∨ (f y = f x ∧ y ≤ x) → y ∈ E
  level : 0 < t → t < μ.real univ →
    ∃ c : ℝ, (∀ x ∈ E, f x ≤ c) ∧ (∀ x ∉ E, c ≤ f x)
  empty : t = 0 → E = ∅
  full : t = μ.real univ → E = univ
theorem sun_lower_cut [NullSingletonClass μ] (hf : Measurable f) (hμ : 0 < μ.real univ)
    (ht : t ∈ Icc 0 (μ.real univ)) : ∃ E, SunLowerCut μ f t E := by
  rcases ht.1.eq_or_lt with h | hp
  · subst t
    refine ⟨∅, MeasurableSet.empty, by simp, by simp, ?_, fun _ => rfl, ?_⟩
    · exact fun h => (lt_irrefl _ h).elim
    · exact fun h => (hμ.ne h).elim
  rcases ht.2.eq_or_lt with h | hT
  · subst t
    exact ⟨univ, MeasurableSet.univ, rfl, by simp,
      fun _ h => (lt_irrefl _ h).elim, fun h => (hμ.ne' h).elim, fun _ => rfl⟩
  obtain ⟨c, hl, hh⟩ := sun_quantile hf hp hT
  let L := {x | f x < c}
  let U := {x | f x = c}
  have hL : MeasurableSet L := measurableSet_lt hf measurable_const
  have hU : MeasurableSet U := hf (measurableSet_singleton c)
  have hd : Disjoint L U := disjoint_left.mpr fun x hl hu => (show f x < c from hl).ne hu
  have hu : t - μ.real L ≤ μ.real U := by
    have he : {x | f x ≤ c} = L ∪ U := by
      ext x
      change f x ≤ c ↔ f x < c ∨ f x = c
      exact le_iff_lt_or_eq
    rw [he, measureReal_union hd hU] at hh
    linarith
  have hex : ∃ V : Set ℝ, MeasurableSet V ∧ (∀ x ∈ V, ∀ y ≤ x, y ∈ V) ∧
      μ.real (U ∩ V) = t - μ.real L := by
    rcases (sub_nonneg.mpr hl).eq_or_lt with he | hpos
    · exact ⟨∅, MeasurableSet.empty, by simp, by simpa [L] using he⟩
    rcases hu.eq_or_lt with he | hlt
    · exact ⟨univ, MeasurableSet.univ, by simp, by simpa using he.symm⟩
    have he : (μ.restrict U).real univ = μ.real U := by simp [measureReal_def]
    obtain ⟨b, hb, hb'⟩ := sun_quantile (μ := μ.restrict U) (f := id) measurable_id hpos
      (by rw [he]; exact hlt)
    change (μ.restrict U).real (Iio b) ≤ _ at hb
    change _ ≤ (μ.restrict U).real (Iic b) at hb'
    rw [measureReal_def, measure_congr (Iio_ae_eq_Iic (μ := μ.restrict U) (a := b))] at hb
    have heq : (μ.restrict U).real (Iic b) = t - μ.real L := le_antisymm hb hb'
    refine ⟨Iic b, measurableSet_Iic, fun x hx _ hy => hy.trans (show x ≤ b from hx), ?_⟩
    rwa [measureReal_restrict_apply measurableSet_Iic, inter_comm] at heq
  obtain ⟨V, hV, hinit, hm⟩ := hex
  refine ⟨L ∪ (U ∩ V), hL.union (hU.inter hV), ?_, ?_, ?_,
    fun h => (hp.ne' h).elim, fun h => (hT.ne h).elim⟩
  · rw [measureReal_union (hd.mono_right inter_subset_left) (hU.inter hV), hm]
    ring
  · intro x hx y hy
    rcases hx with hx | ⟨hx,hv⟩
    · exact Or.inl (lt_of_le_of_lt (hy.elim le_of_lt (fun h => h.1.le)) hx)
    · rcases hy with hy | ⟨he,hy⟩
      · exact Or.inl (hy.trans_eq hx)
      · exact Or.inr ⟨he.trans hx, hinit x hv y hy⟩
  · refine fun _ _ => ⟨c, ?_, ?_⟩
    · rintro x (hx | ⟨hx,_⟩)
      · exact le_of_lt hx
      · exact le_of_eq hx
    · exact fun _ hx => le_of_not_gt (fun h => hx (Or.inl h))
theorem sun_lower_nested {Q : ℝ → Set ℝ}
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t)) :
    MonotoneOn Q (Icc 0 (μ.real univ)) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | h
  · exact Subset.rfl
  by_contra hn
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hn
  have hh : Q t ⊆ Q s := by
    intro y hy
    refine (hQ s hs).lower x hx y ?_
    rcases lt_trichotomy (f y) (f x) with h₁ | h₁ | h₁
    · exact Or.inl h₁
    · exact Or.inr ⟨h₁, le_of_not_gt (fun h₂ =>
        hx' ((hQ t ht).lower y hy x (Or.inr ⟨h₁.symm, h₂.le⟩)))⟩
    · exact (hx' ((hQ t ht).lower y hy x (Or.inl h₁))).elim
  have hle := measureReal_mono (μ := μ) hh
  rw [(hQ t ht).mass, (hQ s hs).mass] at hle
  exact h.not_ge hle
theorem sun_lower_continuous {Q : ℝ → Set ℝ}
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    {g : ℝ → ℝ} (hi : Integrable g μ) :
    ContinuousOn (fun t => ∫ x in Q t, g x ∂μ) (Icc 0 (μ.real univ)) := by
  let S := Icc 0 (μ.real univ)
  have hn := sun_lower_nested hQ
  intro t ht
  have hmax {u : ℝ} (hu : u ∈ S) : max t u ∈ S :=
    ⟨ht.1.trans (le_max_left _ _), max_le ht.2 hu.2⟩
  have aux (v : ℝ → ℝ) (hv : Continuous v) (he : v t = t)
      (hm : ∀ u ∈ S, v u ∈ S) (hle : ∀ u ∈ S, v u ≤ max t u) :
      Tendsto (fun u => ∫ x in Q (max t u) \ Q (v u), g x ∂μ) (𝓝[S] t) (𝓝 0) := by
    apply hi.tendsto_setIntegral_nhds_zero
    have hc : Continuous (fun u => ENNReal.ofReal (max t u - v u)) :=
      ENNReal.continuous_ofReal.comp (((continuous_const : Continuous (fun _ : ℝ => t)).max continuous_id).sub hv)
    have hl := hc.continuousWithinAt (s := S) (x := t)
    simp only [ContinuousWithinAt, he, max_self, sub_self, ENNReal.ofReal_zero] at hl
    refine Tendsto.congr' ?_ hl
    filter_upwards [self_mem_nhdsWithin] with u hu
    change ENNReal.ofReal (max t u - v u) = μ (Q (max t u) \ Q (v u))
    rw [← ofReal_measureReal (μ := μ) (s := Q (max t u) \ Q (v u)),
      measureReal_sdiff (hn (hm u hu) (hmax hu) (hle u hu)) (hQ _ (hm u hu)).meas,
      (hQ _ (hmax hu)).mass, (hQ _ (hm u hu)).mass]
  have h₁ := aux (fun _ => t) continuous_const rfl (fun _ _ => ht) (fun _ _ => le_max_left _ _)
  have h₂ := aux id continuous_id rfl (fun _ hu => hu) (fun _ _ => le_max_right _ _)
  have h := (tendsto_const_nhds (x := ∫ x in Q t, g x ∂μ)).add (h₁.sub h₂)
  rw [sub_zero, add_zero] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [id_eq]
  rw [setIntegral_sdiff (hQ _ ht).meas hi.integrableOn (hn ht (hmax hu) (le_max_left _ _)),
    setIntegral_sdiff (hQ _ hu).meas hi.integrableOn (hn hu (hmax hu) (le_max_right _ _))]
  ring
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
noncomputable def sunTraceVariance (m : ℝ) (E : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in E, f x ^ 2) - (∫ x in E, f x)^2 / m
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
theorem sun_odd_L1 {d a : ℝ} {w : ℝ → ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hw : ∀ x, 0 ≤ w x) (hi : SunOddIntegrable d a w) :
    IntegrableOn (sunOddTest d a w) (sunOddDomain d a) := by
  let W := sunOddTest d a w
  have hs : IntegrableOn (fun x => W x ^ 2) (Ioo d a) :=
    hi.square.mono_set subset_union_left
  have hpos : ∀ᵐ x ∂volume.restrict (Ioo d a), 0 ≤ W x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx
    dsimp only [W]
    rw [sunOddTest_pos hd hx]
    exact hw x
  have hm : AEStronglyMeasurable W (volume.restrict (Ioo d a)) := by
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable hs.aestronglyMeasurable).congr ?_
    filter_upwards [hpos] with x hx using Real.sqrt_sq hx
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo d a) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : IntegrableOn W (Ioo d a) := by
    refine Integrable.mono' (hs.add hc) hm ?_
    filter_upwards [hpos] with x hx
    change ‖W x‖ ≤ W x ^ 2 + 1
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith only [sq_nonneg (W x - 1), sq_nonneg (W x)]
  have hn := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr hp).symm.comp_sub_left 0
  have hr : IntervalIntegrable (fun x => -W x) volume (-a) (-d) := by
    simpa only [zero_sub, W, sunOddTest_neg] using hn
  have hneg : IntegrableOn W (Ioo (-a) (-d)) := by
    have hu := (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_neg ha)).mp hr
    refine Integrable.congr (Integrable.neg hu) ?_
    exact Eventually.of_forall fun x => neg_neg (W x)
  exact hp.union hneg
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem sunCompact_eval (p q : TrigPoly) (x : ℝ) :
    trigEval (p-q) x - (p-q).1 0 =
      (trigEval p x - p.1 0) - (trigEval q x - q.1 0) := by
  let u : Fin 2 → TrigPoly := fun i => if i = 0 then p else q
  let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  have he : trigEval (p-q) x = trigEval p x - trigEval q x := by
    have hh := trigEval_trialSum (k := 1) u c x
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hh
    change trigEval ((1 : ℝ) • p + (-1 : ℝ) • q) x =
      1 * trigEval p x + -1 * trigEval q x at hh
    rw [neg_one_smul ℝ q] at hh
    simpa only [one_smul, one_mul, neg_mul, sub_eq_add_neg] using hh
  change trigEval (p-q) x - (p.1-q.1) 0 = _
  rw [he, Finsupp.sub_apply]
  ring
private theorem sunCompact_energy (p q : TrigPoly) :
    dirichletEnergy (p-q) ≤ 2 * dirichletEnergy p + 2 * dirichletEnergy q := by
  have ha (v : TrigPoly) : energyPair (p+q) v = energyPair p v + energyPair q v := by
    have h₁ : (p+q).1 = p.1 + q.1 := rfl
    have h₂ : (p+q).2 = p.2 + q.2 := rfl
    simp only [energyPair, h₁, h₂, Finsupp.add_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
    ring
  have hs (v : TrigPoly) : energyPair (p-q) v = energyPair p v - energyPair q v := by
    have h₁ : (p-q).1 = p.1 - q.1 := rfl
    have h₂ : (p-q).2 = p.2 - q.2 := rfl
    simp only [energyPair, h₁, h₂, Finsupp.sub_apply, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]
    ring
  have h : 0 ≤ energyPair (p+q) (p+q) := by
    rw [energyPair_self, wx_energy]
    exact mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun n _ =>
      mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg _ n))
  rw [ha, energyPair_comm p (p+q), ha, energyPair_comm q (p+q), ha] at h
  rw [← energyPair_self (p-q), hs, energyPair_comm p (p-q), hs,
    energyPair_comm q (p-q), hs, ← energyPair_self p, ← energyPair_self q]
  linarith only [h]
private theorem sunCompact_modes {p : ℕ → TrigPoly} {C : ℝ}
    (hb : ∀ i, dirichletEnergy (p i) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, n ≠ 0 →
      Tendsto (fun z : ℕ × ℕ => wxMode (p (φ z.1) - p (φ z.2)) n) atTop (𝓝 0) := by
  let B := C / Real.pi + 1
  let U (i n : ℕ) : ℝ × ℝ := ((p i).1 (n+1), (p i).2 n)
  let K := Icc (-B) B ×ˢ Icc (-B) B
  have hk : IsCompact {v : ℕ → ℝ × ℝ | ∀ n, v n ∈ K} :=
    isCompact_pi_infinite (s := fun _ : ℕ => K) (fun _ => isCompact_Icc.prod isCompact_Icc)
  have hu (i : ℕ) : U i ∈ {v : ℕ → ℝ × ℝ | ∀ n, v n ∈ K} := by
    intro n
    have h : ((p i).1 (n+1))^2 + ((p i).2 n)^2 ≤ C / Real.pi := by
      have hmode := (wxMode_le (p i) (Nat.succ_pos n)).trans
        (div_le_div_of_nonneg_right (hb i) Real.pi_pos.le)
      rw [wxMode, sineCoeff, if_neg (Nat.succ_ne_zero n), show n.succ - 1 = n by omega] at hmode
      exact hmode
    have hmem (t : ℝ) (ht : t^2 ≤ C / Real.pi) : t ∈ Icc (-B) B := by
      unfold B
      constructor <;> linarith only [ht, sq_nonneg (t-1), sq_nonneg (t+1)]
    exact ⟨hmem _ ((le_add_of_nonneg_right (sq_nonneg _)).trans h),
      hmem _ ((le_add_of_nonneg_left (sq_nonneg _)).trans h)⟩
  obtain ⟨v, _, φ, hφ, hlim⟩ := hk.tendsto_subseq hu
  have h₁ : Tendsto (fun z : ℕ × ℕ => z.1) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ hz => hz.1
  have h₂ : Tendsto (fun z : ℕ × ℕ => z.2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ hz => hz.2
  refine ⟨φ, hφ, ?_⟩
  rintro (_ | n) hn
  · exact (hn rfl).elim
  have hv := tendsto_pi_nhds.mp hlim n
  have hc := ((hv.fst_nhds.comp h₁).sub (hv.fst_nhds.comp h₂)).pow 2
  have hs := ((hv.snd_nhds.comp h₁).sub (hv.snd_nhds.comp h₂)).pow 2
  have hz := hc.add hs
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hz
  change Tendsto (fun z : ℕ × ℕ =>
    ((p (φ z.1)).1 - (p (φ z.2)).1) (n+1) ^ 2 +
      ((p (φ z.1)).2 - (p (φ z.2)).2) n ^ 2) atTop (𝓝 0)
  simp only [Finsupp.sub_apply]
  exact hz
private theorem sunCompact_dist {μ : Measure ℝ} {F G : Lp ℝ 2 μ} {f g : ℝ → ℝ}
    (hf : ⇑F =ᵐ[μ] f) (hg : ⇑G =ᵐ[μ] g) :
    dist F G ^ 2 = ∫ x, (f x - g x)^2 ∂μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F G, hf, hg] with x hx hfx hgx
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx, Pi.sub_apply, hfx, hgx]
private theorem sunCompact_cut {p : ℕ → TrigPoly} {C : ℝ}
    (hb : ∀ i, dirichletEnergy (p i) ≤ C)
    (ht : ∀ n : ℕ, n ≠ 0 → Tendsto (fun z : ℕ × ℕ =>
      wxMode (p z.1 - p z.2) n) atTop (𝓝 0))
    {F : ℕ → Lp ℝ 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi)))}
    (hf : ∀ i, ⇑(F i) =ᵐ[volume.restrict (Ico (0 : ℝ) (2*Real.pi))]
      (fun x => trigEval (p i) x - (p i).1 0)) :
    CauchySeq F := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  have he : 0 < ε^2 := sq_pos_of_pos hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi * (4*C/Real.pi) / ε^2)
  have hlt : 2 * Real.pi * (4*C/Real.pi) < (N : ℝ) * ε^2 := (div_lt_iff₀ he).mp hN
  let S := (Finset.range N).erase 0
  let d (z : ℕ × ℕ) := p z.1 - p z.2
  have hm : Tendsto (fun z => ∑ n ∈ S, wxMode (d z) n) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (f := fun n z => wxMode (d z) n) (a := fun _ => (0 : ℝ))
      S (fun n hn => ht n (Finset.mem_erase.mp hn).1)
    simpa only [Finset.sum_const_zero] using hh
  have hconst : Tendsto (fun _ : ℕ × ℕ => 4*C/Real.pi) atTop (𝓝 (4*C/Real.pi)) :=
    tendsto_const_nhds
  have hu := ((hm.const_mul (N : ℝ)).add hconst).const_mul (2 * Real.pi)
  have hb' : 2 * Real.pi * ((N : ℝ) * 0 + 4*C/Real.pi) < (N : ℝ) * ε^2 := by
    simpa only [mul_zero, zero_add] using hlt
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hu.eventually (eventually_lt_nhds hb'))
  refine ⟨max a.1 a.2, ?_⟩
  intro i hi j hj
  have haj := ha (i,j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩
  have ht' := wx_trace_bound (p i - p j)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at ht'
  simp only [sunCompact_eval] at ht'
  have he' : dirichletEnergy (p i - p j) ≤ 4*C := by
    linarith only [sunCompact_energy (p i) (p j), hb i, hb j]
  have hcut := (WXCut.cut_off_modes (p i - p j) N).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right he' Real.pi_pos.le))
  rw [← sq_lt_sq₀ dist_nonneg hε.le, sunCompact_dist (hf i) (hf j)]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hv := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [mul_left_comm (N : ℝ) (2 * Real.pi)] at hv
  exact (hv.trans (mul_le_mul_of_nonneg_left hcut Real.two_pi_pos.le)).trans_lt haj
theorem sun_compact {p : ℕ → TrigPoly} {C : ℝ}
    (hb : ∀ i, dirichletEnergy (p i) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ, Measurable f ∧
      MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))) ∧
      Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
        ((trigEval (p (φ n)) x - (p (φ n)).1 0) - f x)^2) atTop (𝓝 0) := by
  let μ := volume.restrict (Ico (0 : ℝ) (2*Real.pi))
  obtain ⟨φ, hφ, ht⟩ := sunCompact_modes hb
  let g (i : ℕ) (x : ℝ) := trigEval (p (φ i)) x - (p (φ i)).1 0
  have hg (i : ℕ) : MemLp (g i) 2 μ := by
    have hc : Continuous (g i) := (analyticOnNhd_trigEval (p (φ i))).continuous.sub continuous_const
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  let F (i : ℕ) : Lp ℝ 2 μ := (hg i).toLp (g i)
  have hf (i : ℕ) : ⇑(F i) =ᵐ[μ] g i := (hg i).coeFn_toLp
  have hF : CauchySeq F := sunCompact_cut (p := p ∘ φ) (fun i => hb (φ i)) ht hf
  obtain ⟨f, hlim⟩ := cauchySeq_tendsto_of_complete hF
  refine ⟨φ, hφ, f, (Lp.stronglyMeasurable f).measurable, Lp.memLp f, ?_⟩
  have hdist : Tendsto (fun i => dist (F i) f ^ 2) atTop (𝓝 0) := by
    simpa only [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hlim.dist (tendsto_const_nhds (x := f))).pow 2
  exact hdist.congr' (Eventually.of_forall fun i => sunCompact_dist (hf i)
    (show ⇑f =ᵐ[μ] ⇑f from EventuallyEq.rfl))
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
private theorem sun_moment_abs {b q : ℕ → ℝ} (h : Tendsto q atTop (𝓝 0))
    (hb : ∀ n, |b n| ≤ q n) : Tendsto b atTop (𝓝 0) := by
  have hn : Tendsto (fun n => -q n) atTop (𝓝 0) := by simpa only [neg_zero] using h.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn h
    (fun n => (abs_le.mp (hb n)).1) (fun n => (abs_le.mp (hb n)).2)
theorem sun_moment_pair_le {D S : Set ℝ} {e g : ℝ → ℝ}
    (he : MemLp e 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D)) (hs : S ⊆ D) :
    |∫ x in S, e x * g x| ≤
      Real.sqrt (∫ x in D, e x ^ 2) * Real.sqrt (∫ x in D, g x ^ 2) := by
  have hh : IntegrableOn (fun x => e x * g x) D := he.integrable_mul hg
  have hD : (∫ x in S, |e x * g x|) ≤ ∫ x in D, |e x * g x| :=
    setIntegral_mono_set (Integrable.abs hh)
      (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall (fun _ hx => hs hx))
  refine abs_integral_le_integral_abs.trans (hD.trans ?_)
  have he' : MemLp e (ENNReal.ofReal 2) (volume.restrict D) := by
    simpa only [ENNReal.ofReal_ofNat] using he
  have hg' : MemLp g (ENNReal.ofReal 2) (volume.restrict D) := by
    simpa only [ENNReal.ofReal_ofNat] using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two he' hg'
  simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, abs_mul, Real.sqrt_eq_rpow] using h
theorem sun_moment_pair_limit {D : Set ℝ} {g : ℝ → ℝ} {e : ℕ → ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict D)) (he : ∀ n, MemLp (e n) 2 (volume.restrict D))
    (hl : Tendsto (fun n => ∫ x in D, e n x ^ 2) atTop (𝓝 0))
    (S : ℕ → Set ℝ) (hs : ∀ n, S n ⊆ D) :
    Tendsto (fun n => ∫ x in S n, e n x * g x) atTop (𝓝 0) := by
  have hu := ((Real.continuous_sqrt.tendsto 0).comp hl).mul_const (Real.sqrt (∫ x in D, g x ^ 2))
  rw [Real.sqrt_zero, zero_mul] at hu
  exact sun_moment_abs hu fun n => sun_moment_pair_le (he n) hg (hs n)
private theorem sun_moment_expand {D E : Set ℝ} [IsFiniteMeasure (volume.restrict D)]
    {u f : ℝ → ℝ} (m : ℝ) (hu : MemLp u 2 (volume.restrict D))
    (hf : MemLp f 2 (volume.restrict D)) (hE : E ⊆ D) :
    sunTraceVariance m E u - sunTraceVariance m E f =
      ((∫ x in E, (u x - f x)^2) + 2 * ∫ x in E, (u x - f x) * f x) -
      ((∫ x in E, u x - f x)^2 + 2 * ((∫ x in E, u x - f x) * ∫ x in E, f x)) / m := by
  have hi : IntegrableOn u D := hu.integrable one_le_two
  have hj : IntegrableOn f D := hf.integrable one_le_two
  have hi' : IntegrableOn (fun x => u x ^ 2) D := hu.integrable_sq
  have hj' : IntegrableOn (fun x => f x ^ 2) D := hf.integrable_sq
  have hs : IntegrableOn (fun x => (u x - f x)^2) D := (hu.sub hf).integrable_sq
  have hc : IntegrableOn (fun x => (u x - f x) * f x) D := (hu.sub hf).integrable_mul hf
  have hsq : (∫ x in E, u x ^ 2) - (∫ x in E, f x ^ 2) =
      (∫ x in E, (u x - f x)^2) + 2 * ∫ x in E, (u x - f x) * f x := by
    rw [← integral_sub (hi'.mono_set hE) (hj'.mono_set hE), ← integral_const_mul,
      ← integral_add (hs.mono_set hE) ((hc.mono_set hE).const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  unfold sunTraceVariance
  rw [← hsq, integral_sub (hi.mono_set hE) (hj.mono_set hE)]
  ring
theorem sun_moment_limit (m : ℝ) {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2 * Real.pi))))
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict (Ico (0 : ℝ) (2 * Real.pi))))
    (hlim : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2 * Real.pi), (F n x - f x)^2)
      atTop (𝓝 0))
    (S : ℕ → Set ℝ) (hS : ∀ n, S n ⊆ Ico (0 : ℝ) (2 * Real.pi)) :
    Tendsto (fun n => sunTraceVariance m (S n) (F n) - sunTraceVariance m (S n) f)
      atTop (𝓝 0) := by
  let D := Ico (0 : ℝ) (2 * Real.pi)
  let e (n : ℕ) (x : ℝ) := F n x - f x
  have he (n : ℕ) : MemLp (e n) 2 (volume.restrict D) := (hF n).sub hf
  have hsq : Tendsto (fun n => ∫ x in S n, e n x ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg (fun _ => sq_nonneg _)) ?_
    intro n
    exact setIntegral_mono_set (he n).integrable_sq
      (Eventually.of_forall (fun x => sq_nonneg (e n x)))
      (Eventually.of_forall (fun _ hx => hS n hx))
  have hc := sun_moment_pair_limit hf he hlim S hS
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict D) := memLp_const _
  have hmean : Tendsto (fun n => ∫ x in S n, e n x) atTop (𝓝 0) := by
    simpa only [mul_one] using sun_moment_pair_limit hone he hlim S hS
  have hi : IntegrableOn f D := hf.integrable one_le_two
  have hm : Tendsto (fun n => (∫ x in S n, e n x) * ∫ x in S n, f x) atTop (𝓝 0) := by
    have hu := hmean.abs.mul_const (∫ x in D, |f x|)
    rw [abs_zero, zero_mul] at hu
    refine sun_moment_abs hu ?_
    intro n
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (abs_nonneg _)
    exact setIntegral_mono_set (Integrable.abs hi)
      (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall (fun _ hx => hS n hx))
  have ht := (hsq.add (hc.const_mul 2)).sub (((hmean.pow 2).add (hm.const_mul 2)).div_const m)
  simp only [mul_zero, add_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide), zero_div, sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (sun_moment_expand m (hF n) hf (hS n)).symm)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} {m : ℝ} {E Γ : Set ℝ}
omit [IsFiniteMeasure μ] in
private theorem sun_gate {g h : ℝ → ℝ} (hg : Integrable g μ) (_hh : Integrable h μ)
    (hz : ∀ x, g x = 0 → h x = 0) (hE : MeasurableSet E) (hΓ : MeasurableSet Γ)
    (hp : ∀ x ∈ E, 0 ≤ g x) (hn : ∀ x ∉ E, g x ≤ 0) :
    (∫ x in Γ, g x ∂μ) ≤ (∫ x in E, g x ∂μ) ∧
    ((∫ x in Γ, g x ∂μ) = (∫ x in E, g x ∂μ) →
      (∫ x in Γ, h x ∂μ) = (∫ x in E, h x ∂μ)) := by
  let D (x : ℝ) := E.indicator g x - Γ.indicator g x
  have hd : 0 ≤ᵐ[μ] D := by
    refine Eventually.of_forall (fun x => ?_)
    change 0 ≤ E.indicator g x - Γ.indicator g x
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ Γ <;>
      simp [hx, hy, hp, hn]
  have hi : Integrable D μ := (hg.indicator hE).sub (hg.indicator hΓ)
  have he : (∫ x, D x ∂μ) = (∫ x in E, g x ∂μ) - ∫ x in Γ, g x ∂μ := by
    unfold D
    rw [integral_sub (hg.indicator hE) (hg.indicator hΓ), integral_indicator hE, integral_indicator hΓ]
  refine ⟨sub_nonneg.mp (he ▸ integral_nonneg_of_ae hd : 0 ≤
    (∫ x in E, g x ∂μ) - ∫ x in Γ, g x ∂μ), ?_⟩
  intro heq
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hd hi).mp
    (he.trans (sub_eq_zero.mpr heq.symm))
  rw [← integral_indicator hΓ, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [hzero] with x hx
  change E.indicator g x - Γ.indicator g x = 0 at hx
  by_cases he' : x ∈ E <;> by_cases hg' : x ∈ Γ <;>
    simp [he', hg'] at hx ⊢ <;> simp [hz x hx]
private theorem sun_linear_gate (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hE : MeasurableSet E)
    (hΓ : MeasurableSet Γ) (he : μ.real E = μ.real Γ)
    (c k : ℝ) (hk : k ≠ 0)
    (hp : ∀ x ∈ E, 0 ≤ k * (f x - c)) (hn : ∀ x ∉ E, k * (f x - c) ≤ 0) :
    k * (∫ x in Γ, f x ∂μ) ≤ k * (∫ x in E, f x ∂μ) ∧
    ((∫ x in Γ, f x ∂μ) = (∫ x in E, f x ∂μ) →
      (∫ x in Γ, f x ^ 2 ∂μ) ≤ (∫ x in E, f x ^ 2 ∂μ)) := by
  have hc : Integrable (fun _ : ℝ => c) μ := integrable_const _
  have hs : Integrable (fun _ : ℝ => c^2) μ := integrable_const _
  have h := sun_gate (g := fun x => k * (f x - c)) (h := fun x => f x ^ 2 - c ^ 2)
    ((hi.sub hc).const_mul k) (hj.sub hs) (fun x hx => by
      rw [sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hk), sub_self]) hE hΓ hp hn
  simp only [integral_const_mul, integral_sub hi.integrableOn hc.integrableOn,
    integral_sub hj.integrableOn hs.integrableOn, setIntegral_const, smul_eq_mul, he] at h
  constructor
  · linarith only [h.1]
  · intro hq
    have hh := h.2 (by rw [hq])
    linarith only [hh]
private theorem sun_quad_gate (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hE : MeasurableSet E)
    (hΓ : MeasurableSet Γ) (he : μ.real E = μ.real Γ)
    (heq : (∫ x in Γ, f x ∂μ) = (∫ x in E, f x ∂μ)) (a b : ℝ)
    (hp : ∀ x ∈ E, 0 ≤ (f x - a) * (f x - b))
    (hn : ∀ x ∉ E, (f x - a) * (f x - b) ≤ 0) :
    (∫ x in Γ, f x ^ 2 ∂μ) ≤ (∫ x in E, f x ^ 2 ∂μ) := by
  let g (x : ℝ) := f x ^ 2 - (a+b)*f x + a*b
  have hg (x : ℝ) : g x = (f x - a)*(f x - b) := by unfold g; ring
  have hc : Integrable (fun _ : ℝ => a*b) μ := integrable_const _
  have hk : Integrable (fun x => (a+b)*f x) μ := hi.const_mul _
  have hd : Integrable (fun x => f x ^ 2 - (a+b)*f x) μ := hj.sub hk
  have h := (sun_gate (g := g) (h := g) (hd.add hc) (hd.add hc) (fun _ h => h)
    hE hΓ (fun x hx => (hp x hx).trans_eq (hg x).symm)
      (fun x hx => (hg x).le.trans (hn x hx))).1
  simp only [g, integral_add hd.integrableOn hc.integrableOn,
      integral_sub hj.integrableOn hk.integrableOn, integral_const_mul,
      setIntegral_const, smul_eq_mul, he, heq] at h
  linarith only [h]
noncomputable def sunTailPair (μ : Measure ℝ) (m : ℝ) (Q : ℝ → Set ℝ) (t : ℝ) :=
  Q t ∪ (Q (μ.real univ - m + t))ᶜ
variable {Q : ℝ → Set ℝ}
theorem sun_pair_properties
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    (_hm : 0 < m) (hT : m < μ.real univ) {t : ℝ} (ht : t ∈ Icc 0 m) :
    MeasurableSet (sunTailPair μ m Q t) ∧ μ.real (sunTailPair μ m Q t) = m ∧
    ∀ g : ℝ → ℝ, Integrable g μ →
    (∫ x in sunTailPair μ m Q t, g x ∂μ) =
      (∫ x in Q t, g x ∂μ) + ((∫ x, g x ∂μ) - ∫ x in Q (μ.real univ - m + t), g x ∂μ) := by
  have hp : t ∈ Icc 0 (μ.real univ) := ⟨ht.1, ht.2.trans hT.le⟩
  have hr : μ.real univ - m + t ∈ Icc 0 (μ.real univ) :=
    ⟨add_nonneg (sub_nonneg.mpr hT.le) ht.1, by linarith [ht.2]⟩
  have hn := sun_lower_nested hQ hp hr (by linarith only [hT])
  have hd : Disjoint (Q t) (Q (μ.real univ - m + t))ᶜ :=
    disjoint_left.mpr fun _ hx hy => hy (hn hx)
  have hl := hQ t hp
  have hu := hQ _ hr
  unfold sunTailPair
  refine ⟨hl.meas.union hu.meas.compl, ?_, ?_⟩
  · rw [measureReal_union hd hu.meas.compl, measureReal_compl hu.meas, hu.mass, hl.mass]
    ring
  · intro g hi
    rw [setIntegral_union hd hu.meas.compl hi.integrableOn hi.integrableOn,
      setIntegral_compl hu.meas hi]
theorem sun_pair_continuous
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    (hm : 0 < m) (hT : m < μ.real univ) {g : ℝ → ℝ} (hi : Integrable g μ) :
    ContinuousOn (fun t => ∫ x in sunTailPair μ m Q t, g x ∂μ) (Icc 0 m) := by
  have hc := sun_lower_continuous hQ hi
  have hm' : MapsTo (fun t => μ.real univ - m + t) (Icc 0 m) (Icc 0 (μ.real univ)) :=
    fun t ht => ⟨add_nonneg (sub_nonneg.mpr hT.le) ht.1, by dsimp; linarith [ht.2]⟩
  have h₁ := hc.mono (Icc_subset_Icc le_rfl hT.le)
  have h₂ := hc.comp ((continuous_const : Continuous (fun _ : ℝ => μ.real univ - m)).add continuous_id).continuousOn hm'
  have h₃ : ContinuousOn (fun _ : ℝ => ∫ x, g x ∂μ) (Icc 0 m) := continuousOn_const
  exact (h₁.add (h₃.sub h₂)).congr (fun _ ht => (sun_pair_properties hQ hm hT ht).2.2 g hi)
private theorem sun_pair_domination
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    (hm : 0 < m) (hT : m < μ.real univ)
    (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hΓ : MeasurableSet Γ) (hΓm : μ.real Γ = m) :
    ∃ t ∈ Icc 0 m, (∫ x in Γ, f x ∂μ) = (∫ x in sunTailPair μ m Q t, f x ∂μ) ∧
      (∫ x in Γ, f x ^ 2 ∂μ) ≤ (∫ x in sunTailPair μ m Q t, f x ^ 2 ∂μ) := by
  let T := μ.real univ
  let P := sunTailPair μ m Q
  have he : P 0 = (Q (T-m))ᶜ := by
    have hz := (hQ 0 ⟨le_rfl, (hm.trans hT).le⟩).empty rfl
    simp [P, sunTailPair, T, hz]
  have hu : P m = Q m := by
    have h := (hQ _ ⟨(hm.trans hT).le, le_rfl⟩).full rfl
    simp [P, sunTailPair, h]
  have hz : T-m ∈ Icc (0:ℝ) T :=
    ⟨sub_nonneg.mpr hT.le, sub_le_self _ hm.le⟩
  obtain ⟨b, hb, hb'⟩ := (hQ _ hz).level (sub_pos.mpr hT) (sub_lt_self _ hm)
  obtain ⟨a, ha, ha'⟩ := (hQ m ⟨hm.le, hT.le⟩).level hm hT
  have h₀ := sun_pair_properties hQ hm hT (left_mem_Icc.mpr hm.le)
  have h₁ := sun_pair_properties hQ hm hT (right_mem_Icc.mpr hm.le)
  have htop := sun_linear_gate hi hj h₀.1 hΓ (h₀.2.1.trans hΓm.symm) b 1 one_ne_zero
    (fun x hx => by
      change x ∈ P 0 at hx
      rw [he] at hx
      rw [one_mul]
      exact sub_nonneg.mpr (hb' x hx))
    (fun x hx => by
      change x ∉ P 0 at hx
      rw [he, mem_compl_iff, not_not] at hx
      rw [one_mul]
      exact sub_nonpos.mpr (hb x hx))
  have hbot := sun_linear_gate hi hj h₁.1 hΓ (h₁.2.1.trans hΓm.symm) a (-1) (by simp)
    (fun x hx => by
      change x ∈ P m at hx
      rw [hu] at hx
      simpa only [neg_one_mul, neg_nonneg, sub_nonpos] using ha x hx)
    (fun x hx => by
      change x ∉ P m at hx
      rw [hu] at hx
      simpa only [neg_one_mul, neg_nonpos, sub_nonneg] using ha' x hx)
  have hc := sun_pair_continuous hQ hm hT hi
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hm.le hc
    (show (∫ x in Γ, f x ∂μ) ∈ Icc (∫ x in P m, f x ∂μ) (∫ x in P 0, f x ∂μ) from
      ⟨by simpa only [neg_one_mul, neg_le_neg_iff] using hbot.1,
        by simpa only [one_mul] using htop.1⟩)
  refine ⟨t, ht, heq.symm, ?_⟩
  rcases ht.1.eq_or_lt with h | hp
  · subst t
    exact htop.2 heq.symm
  rcases ht.2.eq_or_lt with h | hq
  · subst t
    exact hbot.2 heq.symm
  have hL := hQ t ⟨hp.le, hq.le.trans hT.le⟩
  have hu' : T-m+t ∈ Icc (0:ℝ) T := ⟨add_nonneg hz.1 hp.le, by linarith⟩
  have hR := hQ _ hu'
  obtain ⟨c, hc, hc'⟩ := hL.level hp (hq.trans hT)
  obtain ⟨d, hd, hd'⟩ := hR.level (add_pos_of_nonneg_of_pos hz.1 hp) (by dsimp [T]; linarith)
  have hcd : c ≤ d := by
    by_contra! h
    have hsub : Q (T-m+t) ⊆ Q t := by
      intro x hx
      by_contra hnx
      exact h.not_ge ((hc' x hnx).trans (hd x hx))
    have hle := measureReal_mono (μ := μ) hsub
    rw [hR.mass, hL.mass] at hle
    linarith only [hle, show m < T from hT]
  have hP := sun_pair_properties hQ hm hT ht
  apply sun_quad_gate hi hj hP.1 hΓ (hP.2.1.trans hΓm.symm) heq.symm c d
  · rintro x (hx | hx)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hc x hx))
        (sub_nonpos.mpr ((hc x hx).trans hcd))
    · exact mul_nonneg (sub_nonneg.mpr (hcd.trans (hd' x hx))) (sub_nonneg.mpr (hd' x hx))
  · intro x hx
    have h₁ : x ∉ Q t := fun h => hx (Or.inl h)
    have h₂ : x ∈ Q (T-m+t) := by
      by_contra h
      exact hx (Or.inr h)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hc' x h₁)) (sub_nonpos.mpr (hd x h₂))
theorem sun_trace_select_measure [NullSingletonClass μ]
    (hm : 0 < m) (hT : m < μ.real univ)
    (hf : Measurable f) (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ) :
    ∃ E, MeasurableSet E ∧ μ.real E = m ∧ ∀ Γ, MeasurableSet Γ → μ.real Γ = m →
      (∫ x in Γ, f x ^ 2 ∂μ) - (∫ x in Γ, f x ∂μ)^2/m ≤
      (∫ x in E, f x ^ 2 ∂μ) - (∫ x in E, f x ∂μ)^2/m := by
  classical
  have hall (t : ℝ) : ∃ E, t ∈ Icc 0 (μ.real univ) → SunLowerCut μ f t E := by
    by_cases h : t ∈ Icc 0 (μ.real univ)
    · obtain ⟨E, hE⟩ := sun_lower_cut hf (hm.trans hT) h
      exact ⟨E, fun _ => hE⟩
    · exact ⟨∅, fun ht => (h ht).elim⟩
  choose Q hQ using hall
  have hc := (sun_pair_continuous hQ hm hT hj).sub
    (((sun_pair_continuous hQ hm hT hi).pow 2).div_const m)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hm.le) hc
  have he := sun_pair_properties hQ hm hT ht
  refine ⟨_, he.1, he.2.1, ?_⟩
  intro Γ hΓ hΓm
  obtain ⟨s, hs, hfirst, hsecond⟩ := sun_pair_domination hQ hm hT hi hj hΓ hΓm
  rw [hfirst]
  exact (sub_le_sub hsecond (le_refl _)).trans (hmax hs)
theorem sun_trace_select {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) (hf : Measurable f)
    (hi : IntegrableOn f (Ico (0:ℝ) (2*Real.pi)))
    (hj : IntegrableOn (fun x => f x ^ 2) (Ico (0:ℝ) (2*Real.pi))) :
    ∃ E, (E ⊆ Ico (0:ℝ) (2*Real.pi) ∧ MeasurableSet E ∧
      volume E = ENNReal.ofReal (2*Real.pi*α)) ∧ ∀ Γ, (Γ ⊆ Ico (0:ℝ) (2*Real.pi) ∧
        MeasurableSet Γ ∧ volume Γ = ENNReal.ofReal (2*Real.pi*α)) →
      sunTraceVariance (2*Real.pi*α) Γ f ≤ sunTraceVariance (2*Real.pi*α) E f := by
  let S := Ico (0:ℝ) (2*Real.pi)
  let ν := (volume : Measure ℝ).restrict S
  have hvol : ν univ = ENNReal.ofReal (2*Real.pi) := by
    simp only [ν, S, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ico, sub_zero]
  have : IsFiniteMeasure ν := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hm := mul_pos Real.two_pi_pos ha.1
  have hT : 2*Real.pi*α < ν.real univ := by
    have hh := mul_lt_mul_of_pos_left ha.2 Real.two_pi_pos
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    simpa only [mul_one] using hh
  obtain ⟨E, he, he', hmax⟩ := sun_trace_select_measure (μ := ν) hm hT hf hi hj
  have hmass : volume (E ∩ S) = ENNReal.ofReal (2*Real.pi*α) := by
    rw [← he', ofReal_measureReal]
    exact (Measure.restrict_apply he).symm
  refine ⟨E ∩ S, ⟨inter_subset_right, he.inter measurableSet_Ico, hmass⟩, ?_⟩
  rintro Γ ⟨hΓ, hme, hv⟩
  have hint : Γ ∩ S = Γ := inter_eq_left.mpr hΓ
  have hΓm : ν.real Γ = 2*Real.pi*α := by
    rw [measureReal_def, show ν Γ = volume Γ from by
      simp only [ν, Measure.restrict_apply hme, hint],
      hv, ENNReal.toReal_ofReal hm.le]
  have h := hmax Γ hme hΓm
  simp only [ν, Measure.restrict_restrict hme, Measure.restrict_restrict he,
    hint] at h
  exact h
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
theorem sun_fatou_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {B : ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hp : ∀ i, 0 ≤ᵐ[μ] F i)
    (hu : ∀ i, (∫ x, F i x ∂μ) ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [ht, ae_all_iff.mpr hp] with x hx h
    exact ge_of_tendsto hx (Eventually.of_forall h)
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := by
    let G (i : ℕ) (x : X) := ENNReal.ofReal (F i x)
    have hm (i : ℕ) : AEMeasurable (G i) μ := (hi i).aemeasurable.ennreal_ofReal
    have hh : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ]
        fun x => liminf (fun i => G i x) atTop := by
      filter_upwards [ht] with x hx
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm
    refine (lintegral_congr_ae hh).le.trans ((lintegral_liminf_le' hm).trans ?_)
    refine liminf_le_of_frequently_le' (Frequently.of_forall ?_)
    intro i
    exact (ofReal_integral_eq_lintegral_ofReal (hi i) (hp i)).ge.trans
      (ENNReal.ofReal_le_ofReal (hu i))
  have hif : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun i => (hi i).aestronglyMeasurable) ht,
     (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  have hB := (integral_nonneg_of_ae (hp 0)).trans (hu 0)
  exact ⟨hif, (ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hif hn).le.trans he)⟩
theorem sun_abel_radii :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
  let r (n : ℕ) := 1 - (1 / ((n : ℝ) + 1)) / 2
  have hr (n : ℕ) : r n ∈ Ioo (0 : ℝ) 1 := by
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hu : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold r
    constructor <;> linarith
  refine ⟨r, hr, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => (hr i).2⟩⟩
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 : ℝ)
  simpa only [zero_div, sub_zero, r] using h.const_sub (1 : ℝ)
theorem sun_sine_exhaustion {d a : ℝ} {w : ℝ → ℝ}
    (hd : 0 ≤ d) (ha : d ≤ a) (hπ : a ≤ Real.pi)
    (hw : ∀ x, 0 ≤ w x) (hi : SunOddIntegrable d a w) :
    SunSineExhaustion d a w := by
  have hw' := sun_odd_L1 hd ha hw hi
  refine ⟨hw', ?_⟩
  intro B hB
  by_contra! h
  obtain ⟨r, hr, ht⟩ := sun_abel_radii
  let μ := sunGapMeasure d a
  have : SFinite μ := by unfold μ sunGapMeasure; infer_instance
  let F (i : ℕ) (p : ℝ × ℝ) := w p.1 * (sunAbelD (r i) p.1 p.2 * w p.2)
  let f (p : ℝ × ℝ) := w p.1 * (sunD p.1 p.2 * w p.2)
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) Real.pi := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx using ⟨hd.trans_lt hx.1, hx.2.trans_le hπ⟩
  have hx : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ioo (0 : ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae hmem
  have hy : ∀ᵐ p ∂μ.prod μ, p.2 ∈ Ioo (0 : ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae hmem
  have hne : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
    exact Eventually.of_forall fun x =>
      ae_restrict_of_ae ((Measure.ae_ne volume x).mono fun _ hy' => Ne.symm hy')
  have hp (i : ℕ) : 0 ≤ᵐ[μ.prod μ] F i := by
    filter_upwards [hx, hy] with p h₁ h₂
    exact mul_nonneg (hw _) (mul_nonneg (sunAbelD_nonneg (hr i) h₁ h₂) (hw _))
  have hl : ∀ᵐ p ∂μ.prod μ, Tendsto (fun i => F i p) atTop (𝓝 (f p)) := by
    filter_upwards [hx, hy, hne] with p h₁ h₂ h₃
    exact (((sunAbelD_tendsto h₁ h₂ h₃).comp ht).mul_const (w p.2)).const_mul (w p.1)
  have hh (i : ℕ) := sunAbel_pair_bound hd ha (hr i) hw' h
  have hu (i : ℕ) : (∫ p, F i p ∂μ.prod μ) ≤ B/2 := by
    rw [le_div_iff₀ zero_lt_two, mul_comm]
    exact (hh i).2
  obtain ⟨hf, hb⟩ := sun_fatou_bound (fun i => (hh i).1) hp hu hl
  rw [integral_prod f hf] at hb
  simp only [f, integral_const_mul] at hb
  unfold sunLogEnergy at hB
  rw [sunOddTest_quadratic hd ha hπ hi] at hB
  exact (not_lt_of_ge ((le_div_iff₀ zero_lt_two).mp hb)) (by rw [mul_comm]; exact hB)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem sun_first_nonneg {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (hv : 0 < volume Γ) : 0 ≤ steklovEig 1 Γ := by
  refine (first_lower_iff_centered hs hm hv).mpr ?_
  intro p _
  rw [zero_mul]
  exact energy_nonneg p
theorem sun_normalized_trial {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (hv : 0 < volume Γ) {L : ℝ} (hl : steklovEig 1 Γ < L) :
    ∃ p : TrigPoly, sunVariance Γ p = 1 ∧ dirichletEnergy p < L := by
  have hn := mt (first_lower_iff_centered hs hm hv (L := L)).mpr (not_le_of_gt hl)
  replace hn := not_forall.mp hn
  obtain ⟨p, hn⟩ := hn
  obtain ⟨hz, he⟩ := Classical.not_imp.mp hn
  replace he := lt_of_not_ge he
  have hL := (sun_first_nonneg hs hm hv).trans_lt hl
  have hp : 0 < bdryL2 Γ p := by
    exact pos_of_mul_pos_right ((energy_nonneg _).trans_lt he) hL.le
  let c := (Real.sqrt (bdryL2 Γ p))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hc2 : c ^ 2 = (bdryL2 Γ p)⁻¹ := by
    unfold c
    rw [inv_pow, Real.sq_sqrt hp.le]
  have hzero : (∫ x in Γ, trigEval (c • p) x) = 0 := by
    simp only [trigEval_scale p hc.ne', integral_const_mul, hz, mul_zero]
  refine ⟨c • p, ?_, ?_⟩
  · have hmass : bdryL2 Γ (c • p) = 1 := by
      rw [mass_scale Γ p hc.ne', hc2, inv_mul_cancel₀ hp.ne']
    simpa only [sunVariance, sunMean, hzero, zero_div, sub_zero, bdryL2] using hmass
  · rw [energy_scale p hc.ne', hc2, mul_comm, ← div_eq_mul_inv]
    exact (div_lt_iff₀ hp).mpr he
private theorem sun_shift_sq {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2*Real.pi))
    (p : TrigPoly) (c : ℝ) :
    (∫ x in Γ, (trigEval p x - c)^2) =
      (∫ x in Γ, (trigEval p x)^2) - 2*c*(∫ x in Γ, trigEval p x) +
        volume.real Γ * c^2 := by
  have hc := (analyticOnNhd_trigEval p).continuous
  have hsub := hs.trans Ico_subset_Icc_self
  have hi : IntegrableOn (trigEval p) Γ volume := hc.integrableOn_Icc.mono_set hsub
  have hj : IntegrableOn (fun x => trigEval p x ^ 2) Γ volume :=
    (hc.pow 2).integrableOn_Icc.mono_set hsub
  have hk : IntegrableOn (fun _ : ℝ => c^2) Γ volume :=
    continuous_const.integrableOn_Icc.mono_set hsub
  have h (x : ℝ) : (trigEval p x - c)^2 = (trigEval p x)^2 - 2*c*trigEval p x + c^2 := by ring
  have hdiff : IntegrableOn (fun x => trigEval p x ^ 2 - 2*c*trigEval p x) Γ volume :=
    hj.sub (hi.const_mul (2*c))
  simp only [h]
  rw [integral_add hdiff hk, integral_sub hj (hi.const_mul (2*c)),
    integral_const_mul, setIntegral_const, smul_eq_mul]
theorem sun_trace_variance_shift {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2*Real.pi))
    {m : ℝ} (hm : 0 < m) (hv : volume Γ = ENNReal.ofReal m) (p : TrigPoly) (c : ℝ) :
    sunTraceVariance m Γ (fun x => trigEval p x - c) = sunVariance Γ p := by
  have hsub := hs.trans Ico_subset_Icc_self
  have hi : IntegrableOn (trigEval p) Γ volume :=
    (analyticOnNhd_trigEval p).continuous.integrableOn_Icc.mono_set hsub
  have hj : IntegrableOn (fun _ : ℝ => c) Γ volume := continuous_const.integrableOn_Icc.mono_set hsub
  have hvol : volume.real Γ = m := by rw [measureReal_def, hv, ENNReal.toReal_ofReal hm.le]
  unfold sunTraceVariance sunVariance
  rw [sun_shift_sq hs, sun_shift_sq hs, integral_sub hi hj, setIntegral_const, smul_eq_mul,
    sunMean, hvol]
  field_simp
  ring
theorem sun_half_le_first {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2*Real.pi))
    (he : MeasurableSet Γ) {m : ℝ} (hm : 0 < m) (hv : volume Γ = ENNReal.ofReal m) :
    1/2 ≤ steklovEig 1 Γ := by
  have hv' : 0 < volume Γ := by rw [hv]; exact ENNReal.ofReal_pos.mpr hm
  refine (first_lower_iff_variance hs he hv').mpr ?_
  intro p
  let g (x : ℝ) := trigEval p x - p.1 0
  have hc : Continuous g := (analyticOnNhd_trigEval p).continuous.sub continuous_const
  have hi : IntegrableOn (fun x => g x ^ 2) (Ico (0 : ℝ) (2*Real.pi)) :=
    (hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have h₁ : sunVariance Γ p ≤ ∫ x in Γ, g x ^ 2 := by
    rw [← sun_trace_variance_shift hs hm hv p (p.1 0)]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) hm.le)
  have h₂ := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (show Γ ≤ᵐ[(volume : Measure ℝ)] Ico (0 : ℝ) (2*Real.pi) from
      Eventually.of_forall fun _ hx => hs hx)
  have h₃ := wx_trace_bound p
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at h₃
  have h₄ := WXCut.cut_off_modes p 1
  simp only [Nat.cast_one, one_mul, Finset.range_one, Finset.erase_singleton,
    Finset.sum_empty, zero_add] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ Real.pi_pos.le
  rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at h₅
  linarith only [h₁.trans (h₂.trans h₃), h₅]
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
structure SunTraceLimit (L : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  square : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi)))
  approx : ∃ p : ℕ → TrigPoly, Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 L) ∧
    Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0)
theorem sun_limit_variance {p : ℕ → TrigPoly} {f : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (ht : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0))
    (S : ℕ → Set ℝ) (hs : ∀ i, S i ⊆ Ico (0 : ℝ) (2*Real.pi))
    (hv : ∀ i, volume (S i) = ENNReal.ofReal m) :
    Tendsto (fun i => sunVariance (S i) (p i) - sunTraceVariance m (S i) f) atTop (𝓝 0) := by
  let F (i : ℕ) (x : ℝ) := trigEval (p i) x - (p i).1 0
  have hF (i : ℕ) : MemLp (F i) 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))) := by
    have hc : Continuous (F i) := (analyticOnNhd_trigEval (p i)).continuous.sub continuous_const
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  refine (sun_moment_limit m hf hF ht S hs).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg (· - sunTraceVariance m (S i) f)
    (sun_trace_variance_shift (hs i) hm (hv i) (p i) ((p i).1 0))
theorem SunTraceLimit.bound {L m : ℝ} {f : ℝ → ℝ} (h : SunTraceLimit L f)
    (hm : 0 < m) {E : Set ℝ} (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi))
    (he : MeasurableSet E) (hv : volume E = ENNReal.ofReal m) :
    steklovEig 1 E * sunTraceVariance m E f ≤ L := by
  obtain ⟨p, hp, ht⟩ := h.approx
  have hv' : 0 < volume E := by rw [hv]; exact ENNReal.ofReal_pos.mpr hm
  have hb := (first_lower_iff_variance hs he hv').mp le_rfl
  have hz := sun_limit_variance (p := p) hm h.square ht (fun _ => E) (fun _ => hs) (fun _ => hv)
  have hc : Tendsto (fun n => sunVariance E (p n)) atTop (𝓝 (sunTraceVariance m E f)) := by
    simpa only [sub_add_cancel, zero_add] using hz.add_const (sunTraceVariance m E f)
  exact le_of_tendsto_of_tendsto (hc.const_mul _) hp (Eventually.of_forall fun i => hb (p i))
theorem sun_limit_of_family {L m : ℝ} {P : Set ℝ → Prop}
    (hm : 0 < m) (hmass : ∀ Γ, P Γ → Γ ⊆ Ico (0 : ℝ) (2*Real.pi) ∧
      MeasurableSet Γ ∧ volume Γ = ENNReal.ofReal m)
    (hl : ∀ Γ, P Γ → L ≤ steklovEig 1 Γ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ Γ, P Γ ∧ steklovEig 1 Γ < L + ε) :
    ∃ f : ℝ → ℝ, SunTraceLimit L f ∧ ∃ S : ℕ → Set ℝ, (∀ n, P (S n)) ∧
      Tendsto (fun n => sunTraceVariance m (S n) f) atTop (𝓝 1) := by
  let ε (n : ℕ) := 1 / ((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose Γ hΓ hL using fun n => hu (ε n) (hε n)
  have hS (n : ℕ) := hmass (Γ n) (hΓ n)
  have hV (n : ℕ) : 0 < volume (Γ n) := by
    rw [(hS n).2.2]
    exact ENNReal.ofReal_pos.mpr hm
  choose p hnorm hupper using fun n =>
    sun_normalized_trial (hS n).1 (hS n).2.1 (hV n) (hL n)
  have hlower (n : ℕ) : L ≤ dirichletEnergy (p n) := by
    have h := (first_lower_iff_variance (hS n).1 (hS n).2.1 (hV n)).mp
      (hl (Γ n) (hΓ n)) (p n)
    rwa [hnorm n, mul_one] at h
  have hb (n : ℕ) : dirichletEnergy (p n) ≤ L + 1 :=
    (hupper n).le.trans (add_le_add le_rfl
      (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  have he : Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 L) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add L
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hlower
      (fun i => (hupper i).le)
  obtain ⟨φ, hφ, f, hf, hi, ht⟩ := sun_compact hb
  refine ⟨f, ⟨hf, hi, p ∘ φ, he.comp hφ.tendsto_atTop, ht⟩,
    Γ ∘ φ, fun i => hΓ (φ i), ?_⟩
  have hz := sun_limit_variance (p := p ∘ φ) hm hi ht (Γ ∘ φ)
    (fun i => (hS (φ i)).1) (fun i => (hS (φ i)).2.2)
  simpa only [Function.comp_apply, hnorm, sub_sub_cancel, sub_zero] using hz.const_sub (1 : ℝ)
theorem sun_fixed_trace {m : ℝ} (hm : 0 < m) {E : Set ℝ}
    (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m) :
    ∃ f : ℝ → ℝ, SunTraceLimit (steklovEig 1 E) f ∧ sunTraceVariance m E f = 1 := by
  obtain ⟨f, hf, S, hS, ht⟩ := sun_limit_of_family (P := fun Γ => Γ = E)
    (L := steklovEig 1 E) hm (by rintro _ rfl; exact ⟨hs, he, hv⟩)
    (by rintro _ rfl; exact le_rfl) (fun _ h => ⟨E, rfl, lt_add_of_pos_right _ h⟩)
  have heq : S = fun _ => E := funext hS
  rw [heq] at ht
  exact ⟨f, hf, tendsto_nhds_unique tendsto_const_nhds ht⟩
theorem sun_trace_attainment {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) {L : ℝ}
    {P : Set ℝ → Prop}
    (hP : ∀ Γ, P Γ ↔ Γ ⊆ Ico (0 : ℝ) (2*Real.pi) ∧ MeasurableSet Γ ∧
      volume Γ = ENNReal.ofReal (2*Real.pi*α))
    (hl : ∀ Γ, P Γ → L ≤ steklovEig 1 Γ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ Γ, P Γ ∧ steklovEig 1 Γ < L + ε) :
    ∃ E, P E ∧ steklovEig 1 E ≤ L := by
  have hm := mul_pos Real.two_pi_pos ha.1
  obtain ⟨f, hf, S, hS, ht⟩ := sun_limit_of_family (P := P) hm
    (fun Γ => (hP Γ).mp) hl hu
  obtain ⟨E, hE, hmax⟩ := sun_trace_select ha hf.measurable
    (hf.square.integrable one_le_two) hf.square.integrable_sq
  have hv : 1 ≤ sunTraceVariance (2*Real.pi*α) E f :=
    le_of_tendsto ht (Eventually.of_forall fun i => hmax (S i) ((hP _).mp (hS i)))
  have hb := hf.bound hm hE.1 hE.2.1 hE.2.2
  have hn : 0 ≤ steklovEig 1 E :=
    (show (0:ℝ) ≤ 1/2 by norm_num).trans (sun_half_le_first hE.1 hE.2.1 hm hE.2.2)
  exact ⟨E, (hP E).mpr hE, (le_mul_of_one_le_right hn hv).trans hb⟩
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
theorem sun_slope_L2 {d a τ k : ℝ} {u z : ℝ → ℝ}
    (he : SunArcEquations d a τ k u z) (hπ : a ≤ Real.pi)
    (hs : MemLp z 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))) :
    MemLp (sunOddTest d a (sunNeg (sunSlopeDiff d z))) 2
      (volume.restrict (sunOddDomain d a)) := by
  let S := Ioo (0 : ℝ) Real.pi
  have hz : MemLp (S.indicator z) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hs
  have hr := hz.comp_measurePreserving
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) (Real.pi+d))
  have hq : MemLp (sunSlopeDiff d z) 2 (volume.restrict (Ioo d a)) := by
    refine ((hz.sub hr).restrict (Ioo d a)).ae_eq ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx
    have hxS : x ∈ S := ⟨he.order.trans_lt hx.1, hx.2.trans_le hπ⟩
    have hR : sunR d x ∈ S := by
      unfold sunR
      exact ⟨by linarith only [hx.2, hπ, he.order], by linarith only [hx.1]⟩
    change S.indicator z x - S.indicator z (sunR d x) = z x - z (sunR d x)
    rw [indicator_of_mem hxS, indicator_of_mem hR]
  let W := (Ioo d a).indicator (sunNeg (sunSlopeDiff d z))
  have hw : MemLp W 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hq.neg_part
  have hn : MemLp (fun x => W (-x)) 2 volume := by
    have hh := hw.comp_measurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0)
    simpa only [Function.comp_def, zero_sub] using hh
  exact (hw.sub hn).restrict (sunOddDomain d a)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
private theorem sun_log_sq_interval (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => (Real.log x)^2) volume a b := by
  apply intervalIntegrable_of_even (fun x => by rw [Real.log_neg_eq_log])
  intro x hx
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(Real.log t)^2‖ ≤ ‖t ^ (-(1/2) : ℝ)‖ := by
    simpa only [Real.rpow_two, sq_abs, one_mul] using
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero 2 (show -(1/2 : ℝ) < 0 by norm_num)).bound
        (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨c, hc, hbound⟩ := Metric.mem_nhdsWithin_iff.mp he
  apply IntervalIntegrable.trans (b := c)
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le]
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(1/2) : ℝ)) (Ioo 0 c) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hm : Measurable (fun x : ℝ => (Real.log x)^2) := by fun_prop
    refine Integrable.mono hi hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := c))]
      with t ht
    have hh : t ∈ Metric.ball (0 : ℝ) c := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
    exact hbound ⟨hh, ht.1⟩
  · apply ContinuousOn.intervalIntegrable
    refine (continuousOn_id.log ?_).pow 2
    intro t ht
    exact ((lt_min hc hx).trans_le ht.1).ne'
private theorem sun_sinc_pos {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    0 < Real.sinc t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [← Real.sinc_neg, Real.sinc_of_ne_zero (neg_pos.mpr h).ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [ht.1]))
      (neg_pos.mpr h)
  · simp [h]
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h ht.2) h
private theorem sunK_sinc {t : ℝ} (ht : 0 < Real.sinc (t/2)) :
    sunK t = -(Real.log t + Real.log (Real.sinc (t/2))) := by
  by_cases h : t = 0
  · simp [h, sunK]
  have he : t * Real.sinc (t/2) = 2 * Real.sin (t/2) := by
    rw [Real.sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
    field_simp
  have h' := congrArg (fun x : ℝ => Real.log |x|) he
  change Real.log |t * Real.sinc (t/2)| = Real.log |2 * Real.sin (t/2)| at h'
  rw [Real.log_abs, Real.log_mul h ht.ne', abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h'
  exact congrArg Neg.neg h'.symm
theorem sunK_measurable : Measurable sunK := by
  unfold sunK
  fun_prop
theorem sunK_sq_Icc {T : ℝ} (hT : 0 ≤ T) (hπ : T < 2*Real.pi) :
    IntegrableOn (fun t => sunK t ^ 2) (Icc (-T) T) := by
  let I := Icc (-T) T
  have hl : -T ≤ T := by linarith
  have hp (t : ℝ) (ht : t ∈ I) : 0 < Real.sinc (t/2) := by
    apply sun_sinc_pos
    constructor <;> linarith [ht.1, ht.2]
  let g (t : ℝ) := Real.log (Real.sinc (t/2))
  have hc : ContinuousOn g I := by
    have hh : Continuous (fun t : ℝ => Real.sinc (t/2)) :=
      Real.continuous_sinc.comp (continuous_id.div_const 2)
    exact hh.continuousOn.log (fun t ht => (hp t ht).ne')
  have hg : IntegrableOn (fun t => g t ^ 2) I :=
    (hc.pow 2).integrableOn_Icc
  have hf : IntegrableOn (fun t => Real.log t ^ 2) I :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mp (sun_log_sq_interval _ _)
  have hm : Measurable (fun t => sunK t ^ 2) := (continuous_pow 2).measurable.comp sunK_measurable
  refine Integrable.mono' (Integrable.const_mul (hf.add hg) 2) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := -T) (b := T))]
    with t ht
  change ‖sunK t ^ 2‖ ≤ 2 * (Real.log t ^ 2 + g t ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sunK_sinc (hp t ht)]
  change (-(Real.log t + g t))^2 ≤ _
  linarith only [sq_nonneg (Real.log t - g t)]
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private theorem sunOdd_in {d a : ℝ} (hd : 0 ≤ d) :
    sunOddDomain d a ⊆ Ioo (-a) a := by
  rintro x (hx | hx)
  · exact ⟨by linarith [hx.1, hx.2], hx.2⟩
  · exact ⟨hx.1, by linarith [hx.1, hx.2]⟩
theorem sunK_translate_sq {d a x : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a < Real.pi) (hx : x ∈ Icc (-a) a) :
    MemLp (fun y => sunK (x-y)) 2 (volume.restrict (sunOddDomain d a)) ∧
      (∫ y in sunOddDomain d a, sunK (x-y) ^ 2) ≤
        ∫ t in Ioc (-(2*a)) (2*a), sunK t ^ 2 := by
  let T := 2*a
  have ht : 0 ≤ T := mul_nonneg zero_le_two (hd.trans ha)
  have ht' : -T ≤ T := by linarith
  have hg : IntervalIntegrable (fun t => sunK t ^ 2) volume (-T) T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht').mpr
      (sunK_sq_Icc ht (mul_lt_mul_of_pos_left hπ zero_lt_two))
  have hle : x - T ≤ x - -T := sub_le_sub_left ht' x
  have hi : IntegrableOn (fun y => sunK (x-y)^2) (Ioc (x-T) (x - -T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hg.symm.comp_sub_left x)
  have hs : sunOddDomain d a ⊆ Ioc (x-T) (x - -T) := by
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := sunOdd_in hd hy
    unfold T
    constructor <;> linarith [hx.1, hx.2]
  have hm : Measurable (fun y : ℝ => sunK (x-y)) :=
    sunK_measurable.comp (measurable_const.sub measurable_id)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hi.mono_set hs), ?_⟩
  have he := intervalIntegral.integral_comp_sub_left (a := x-T) (b := x - -T)
    (fun t => sunK t ^ 2) x
  rw [sub_sub_cancel, sub_sub_cancel, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le ht'] at he
  exact (setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _))
    (Eventually.of_forall (fun _ hy => hs hy))).trans_eq he
theorem sun_odd_integrable {d a : ℝ} {w : ℝ → ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a < Real.pi)
    (hw : MemLp (sunOddTest d a w) 2 (volume.restrict (sunOddDomain d a))) :
    SunOddIntegrable d a w := by
  let μ := (volume : Measure ℝ).restrict (sunOddDomain d a)
  let W := sunOddTest d a w
  have : IsFiniteMeasure μ := by
    unfold μ
    apply isFiniteMeasure_restrict.mpr
    exact ne_of_lt ((measure_mono (sunOdd_in hd)).trans_lt (by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top))
  have hr {x : ℝ} (hx : x ∈ Icc (-a) a) : SunOddRow d a w x :=
    (sunK_translate_sq hd ha hπ hx).1.integrable_mul hw
  refine ⟨?_, hw.integrable_sq, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx
    exact ⟨hr ⟨by linarith [hx.1], hx.2.le⟩,
      hr ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have hK : Measurable (fun p : ℝ × ℝ => sunK (p.1-p.2)) :=
    sunK_measurable.comp (measurable_fst.sub measurable_snd)
  have hW : AEStronglyMeasurable (fun p : ℝ × ℝ => W p.2) (μ.prod μ) :=
    hw.aestronglyMeasurable.comp_snd
  have hm : AEStronglyMeasurable (sunOddPotential d a w) μ :=
    (hK.aestronglyMeasurable.mul hW).integral_prod_right'
  have hi : Integrable W μ := MemLp.integrable one_le_two (show MemLp W 2 μ from hw)
  let C := Real.sqrt (∫ t in Ioc (-(2*a)) (2*a), sunK t ^ 2) *
    Real.sqrt (∫ y in sunOddDomain d a, W y ^ 2)
  refine Integrable.mul_bdd (c := C) hi hm ?_
  have hmem : ∀ᵐ x ∂μ, x ∈ sunOddDomain d a :=
    ae_restrict_mem (measurableSet_Ioo.union measurableSet_Ioo)
  filter_upwards [hmem] with x hx
  obtain ⟨h₁, h₂⟩ := sunK_translate_sq hd ha hπ (Ioo_subset_Icc_self (sunOdd_in hd hx))
  rw [Real.norm_eq_abs]
  exact (sun_moment_pair_le h₁ hw (subset_refl _)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _))
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f ρ : ℝ → ℝ} {m : ℝ} {E : Set ℝ}
noncomputable def sunInd (E : Set ℝ) : ℝ → ℝ := E.indicator (fun _ => 1)
theorem sunInd_mul (E : Set ℝ) (g : ℝ → ℝ) (x : ℝ) :
    sunInd E x * g x = E.indicator g x := by
  by_cases hx : x ∈ E <;> simp [sunInd, hx]
omit [IsFiniteMeasure μ] in
theorem sunInd_moment (hE : MeasurableSet E) (g : ℝ → ℝ) :
    (∫ x, sunInd E x * g x ∂μ) = ∫ x in E, g x ∂μ := by
  simp only [sunInd_mul E g, integral_indicator hE]
theorem sunInd_density (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hE : MeasurableSet E) (hm : μ.real E = m) : SunDensity μ m f (sunInd E) := by
  refine ⟨Eventually.of_forall (fun x => ?_), (integrable_const _).indicator hE, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ E <;> simp [sunInd, hx]
  · rw [sunInd, integral_indicator hE, setIntegral_one_eq_measureReal, hm]
  · simp only [sunInd_mul E f]
    exact hi.indicator hE
  · simp only [sunInd_mul E (fun x => f x ^ 2)]
    exact hj.indicator hE
omit [IsFiniteMeasure μ] in
private theorem sun_wgate {g h : ℝ → ℝ} (hρ : SunDensity μ m f ρ)
    (hg : Integrable (fun x => ρ x * g x) μ)
    (hg' : Integrable (fun x => sunInd E x * g x) μ)
    (hz : ∀ x, g x = 0 → h x = 0)
    (hp : ∀ x ∈ E, 0 ≤ g x) (hn : ∀ x ∉ E, g x ≤ 0) :
    (∫ x, ρ x * g x ∂μ) ≤ (∫ x, sunInd E x * g x ∂μ) ∧
    ((∫ x, ρ x * g x ∂μ) = (∫ x, sunInd E x * g x ∂μ) →
      (∫ x, ρ x * h x ∂μ) = (∫ x, sunInd E x * h x ∂μ)) := by
  let D (x : ℝ) := sunInd E x * g x - ρ x * g x
  have hd : 0 ≤ᵐ[μ] D := by
    filter_upwards [hρ.bounds] with x hx
    change 0 ≤ sunInd E x * g x - ρ x * g x
    rw [← sub_mul]
    by_cases he : x ∈ E
    · rw [sunInd, indicator_of_mem he]
      exact mul_nonneg (sub_nonneg.mpr hx.2) (hp x he)
    · rw [sunInd, indicator_of_notMem he]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.1) (hn x he)
  have he : (∫ x, D x ∂μ) = (∫ x, sunInd E x * g x ∂μ) - ∫ x, ρ x * g x ∂μ :=
    integral_sub hg' hg
  refine ⟨sub_nonneg.mp ((integral_nonneg_of_ae hd).trans_eq he), ?_⟩
  intro heq
  have hi : Integrable D μ := hg'.sub hg
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hd hi).mp
    (he.trans (sub_eq_zero.mpr heq.symm))
  apply integral_congr_ae
  filter_upwards [hzero] with x hx
  change sunInd E x * g x - ρ x * g x = 0 at hx
  by_cases h₁ : g x = 0
  · simp [hz x h₁]
  · rw [mul_right_cancel₀ h₁ (sub_eq_zero.mp hx)]
omit [IsFiniteMeasure μ] in
private theorem sun_wscore (hρ : SunDensity μ m f ρ) (c k : ℝ) :
    Integrable (fun x => ρ x * (k * (f x - c))) μ ∧
    (∫ x, ρ x * (k * (f x - c)) ∂μ) = k * ((∫ x, ρ x * f x ∂μ) - m * c) := by
  have he (x : ℝ) : ρ x * (k * (f x - c)) = k * (ρ x * f x - ρ x * c) := by ring
  have hi := hρ.integrable.mul_const c
  simp only [he]
  refine ⟨(hρ.first.sub hi).const_mul k, ?_⟩
  rw [integral_const_mul, integral_sub hρ.first hi, integral_mul_const, hρ.mass]
private theorem sun_linear_wgate (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hE : MeasurableSet E)
    (hρ : SunDensity μ m f ρ) (he : μ.real E = m)
    (c k : ℝ) (hk : k ≠ 0)
    (hp : ∀ x ∈ E, 0 ≤ k * (f x - c)) (hn : ∀ x ∉ E, k * (f x - c) ≤ 0) :
    k * (∫ x, ρ x * f x ∂μ) ≤ k * (∫ x in E, f x ∂μ) ∧
    ((∫ x, ρ x * f x ∂μ) = (∫ x in E, f x ∂μ) →
      (∫ x, ρ x * f x ^ 2 ∂μ) ≤ (∫ x in E, f x ^ 2 ∂μ)) := by
  have hiE := sunInd_density hi hj hE he
  have h := sun_wgate (g := fun x => k * (f x - c)) (h := fun x => f x ^ 2 - c ^ 2)
    hρ (sun_wscore hρ c k).1 (sun_wscore hiE c k).1 (fun x hx => by
      rw [sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hk), sub_self]) hp hn
  rw [(sun_wscore hρ c k).2, (sun_wscore hiE c k).2, sunInd_moment hE f] at h
  constructor
  · linarith only [h.1]
  · intro hq
    have hh := h.2 (by rw [hq])
    have hsub {η : ℝ → ℝ} (hη : SunDensity μ m f η) :
        (∫ x, η x * (f x ^ 2 - c ^ 2) ∂μ) = (∫ x, η x * f x ^ 2 ∂μ) - m * c ^ 2 := by
      simp only [mul_sub]
      rw [integral_sub hη.second (hη.integrable.mul_const (c^2)), integral_mul_const, hη.mass]
    rw [hsub hρ, hsub hiE, sunInd_moment hE (fun x => f x ^ 2)] at hh
    linarith only [hh]
private theorem sun_quad_wgate (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hE : MeasurableSet E)
    (hρ : SunDensity μ m f ρ) (he : μ.real E = m)
    (heq : (∫ x, ρ x * f x ∂μ) = (∫ x in E, f x ∂μ)) (a b : ℝ)
    (hp : ∀ x ∈ E, 0 ≤ (f x - a) * (f x - b))
    (hn : ∀ x ∉ E, (f x - a) * (f x - b) ≤ 0) :
    (∫ x, ρ x * f x ^ 2 ∂μ) ≤ (∫ x in E, f x ^ 2 ∂μ) := by
  let c := (a+b)/2
  let q := ((a-b)/2)^2
  let g (x : ℝ) := (f x - c)^2 - q
  have hg (x : ℝ) : g x = (f x - a)*(f x - b) := by unfold g c q; ring
  have hiE := sunInd_density hi hj hE he
  have h := (sun_wgate (g := g) (h := g) hρ (hρ.score c q).1 (hiE.score c q).1
    (fun _ h => h) (fun x hx => (hp x hx).trans_eq (hg x).symm)
      (fun x hx => (hg x).le.trans (hn x hx))).1
  unfold g at h
  rw [(hρ.score c q).2, (hiE.score c q).2, sunInd_moment hE f,
    sunInd_moment hE (fun x => f x ^ 2), heq] at h
  linarith only [h]
variable {Q : ℝ → Set ℝ}
private theorem sun_weighted_domination
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    (hm : 0 < m) (hT : m < μ.real univ)
    (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hρ : SunDensity μ m f ρ) :
    ∃ t ∈ Icc 0 m, (∫ x, ρ x * f x ∂μ) = (∫ x in sunTailPair μ m Q t, f x ∂μ) ∧
      (∫ x, ρ x * f x ^ 2 ∂μ) ≤ (∫ x in sunTailPair μ m Q t, f x ^ 2 ∂μ) := by
  let T := μ.real univ
  let P := sunTailPair μ m Q
  have he : P 0 = (Q (T-m))ᶜ := by
    have hz := (hQ 0 ⟨le_rfl, (hm.trans hT).le⟩).empty rfl
    simp [P, sunTailPair, T, hz]
  have hu : P m = Q m := by
    have h := (hQ _ ⟨(hm.trans hT).le, le_rfl⟩).full rfl
    simp [P, sunTailPair, h]
  have hz : T-m ∈ Icc (0:ℝ) T :=
    ⟨sub_nonneg.mpr hT.le, sub_le_self _ hm.le⟩
  obtain ⟨b, hb, hb'⟩ := (hQ _ hz).level (sub_pos.mpr hT) (sub_lt_self _ hm)
  obtain ⟨a, ha, ha'⟩ := (hQ m ⟨hm.le, hT.le⟩).level hm hT
  have h₀ := sun_pair_properties hQ hm hT (left_mem_Icc.mpr hm.le)
  have h₁ := sun_pair_properties hQ hm hT (right_mem_Icc.mpr hm.le)
  have htop := sun_linear_wgate hi hj h₀.1 hρ h₀.2.1 b 1 one_ne_zero
    (fun x hx => by
      change x ∈ P 0 at hx
      rw [he] at hx
      rw [one_mul]
      exact sub_nonneg.mpr (hb' x hx))
    (fun x hx => by
      change x ∉ P 0 at hx
      rw [he, mem_compl_iff, not_not] at hx
      rw [one_mul]
      exact sub_nonpos.mpr (hb x hx))
  have hbot := sun_linear_wgate hi hj h₁.1 hρ h₁.2.1 a (-1) (by simp)
    (fun x hx => by
      change x ∈ P m at hx
      rw [hu] at hx
      simpa only [neg_one_mul, neg_nonneg, sub_nonpos] using ha x hx)
    (fun x hx => by
      change x ∉ P m at hx
      rw [hu] at hx
      simpa only [neg_one_mul, neg_nonpos, sub_nonneg] using ha' x hx)
  have hc := sun_pair_continuous hQ hm hT hi
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hm.le hc
    (show (∫ x, ρ x * f x ∂μ) ∈ Icc (∫ x in P m, f x ∂μ) (∫ x in P 0, f x ∂μ) from
      ⟨by simpa only [neg_one_mul, neg_le_neg_iff] using hbot.1,
        by simpa only [one_mul] using htop.1⟩)
  refine ⟨t, ht, heq.symm, ?_⟩
  rcases ht.1.eq_or_lt with h | hp
  · subst t
    exact htop.2 heq.symm
  rcases ht.2.eq_or_lt with h | hq
  · subst t
    exact hbot.2 heq.symm
  have hL := hQ t ⟨hp.le, hq.le.trans hT.le⟩
  have hu' : T-m+t ∈ Icc (0:ℝ) T := ⟨add_nonneg hz.1 hp.le, by linarith⟩
  have hR := hQ _ hu'
  obtain ⟨c, hc, hc'⟩ := hL.level hp (hq.trans hT)
  obtain ⟨d, hd, hd'⟩ := hR.level (add_pos_of_nonneg_of_pos hz.1 hp) (by dsimp [T]; linarith)
  have hcd : c ≤ d := by
    by_contra! h
    have hsub : Q (T-m+t) ⊆ Q t := by
      intro x hx
      by_contra hnx
      exact h.not_ge ((hc' x hnx).trans (hd x hx))
    have hle := measureReal_mono (μ := μ) hsub
    rw [hR.mass, hL.mass] at hle
    linarith only [hle, show m < T from hT]
  have hP := sun_pair_properties hQ hm hT ht
  apply sun_quad_wgate hi hj hP.1 hρ hP.2.1 heq.symm c d
  · rintro x (hx | hx)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hc x hx))
        (sub_nonpos.mpr ((hc x hx).trans hcd))
    · exact mul_nonneg (sub_nonneg.mpr (hcd.trans (hd' x hx))) (sub_nonneg.mpr (hd' x hx))
  · intro x hx
    have h₁ : x ∉ Q t := fun h => hx (Or.inl h)
    have h₂ : x ∈ Q (T-m+t) := by
      by_contra h
      exact hx (Or.inr h)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hc' x h₁)) (sub_nonpos.mpr (hd x h₂))
theorem sun_density_dominated [NullSingletonClass μ] (hm : 0 < m) (hT : m < μ.real univ)
    (hf : Measurable f) (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hρ : SunDensity μ m f ρ) :
    ∃ Γ, MeasurableSet Γ ∧ μ.real Γ = m ∧ sunWeightedVariance μ m f ρ ≤
      (∫ x in Γ, f x ^ 2 ∂μ) - (∫ x in Γ, f x ∂μ)^2/m := by
  classical
  have hall (t : ℝ) : ∃ E, t ∈ Icc 0 (μ.real univ) → SunLowerCut μ f t E := by
    by_cases h : t ∈ Icc 0 (μ.real univ)
    · obtain ⟨E, hE⟩ := sun_lower_cut hf (hm.trans hT) h
      exact ⟨E, fun _ => hE⟩
    · exact ⟨∅, fun ht => (h ht).elim⟩
  choose Q hQ using hall
  obtain ⟨t, ht, h₁, h₂⟩ := sun_weighted_domination hQ hm hT hi hj hρ
  have hp := sun_pair_properties hQ hm hT ht
  refine ⟨_, hp.1, hp.2.1, ?_⟩
  unfold sunWeightedVariance
  rw [h₁]
  exact sub_le_sub h₂ le_rfl
theorem sun_trace_threshold_measure [NullSingletonClass μ] (hm : 0 < m) (hT : m < μ.real univ)
    (hf : Measurable f) (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hE : MeasurableSet E) (hEm : μ.real E = m)
    (hmax : ∀ Γ, MeasurableSet Γ → μ.real Γ = m →
      (∫ x in Γ, f x ^ 2 ∂μ) - (∫ x in Γ, f x ∂μ)^2/m ≤
      (∫ x in E, f x ^ 2 ∂μ) - (∫ x in E, f x ∂μ)^2/m) :
    ∃ q : ℝ, ∀ᵐ x ∂μ, (q < (f x - (∫ y in E, f y ∂μ)/m)^2 → x ∈ E) ∧
        ((f x - (∫ y in E, f y ∂μ)/m)^2 < q → x ∉ E) := by
  let d := (∫ y in E, f y ∂μ) / m
  have hopt : ∀ σ, SunDensity μ m f σ →
      sunWeightedVariance μ m f σ ≤ sunWeightedVariance μ m f (sunInd E) := by
    intro σ hσ
    obtain ⟨Γ, hΓ, hΓm, hv⟩ := sun_density_dominated hm hT hf hi hj hσ
    unfold sunWeightedVariance
    rw [sunInd_moment hE f, sunInd_moment hE (fun x => f x ^ 2)]
    exact hv.trans (hmax Γ hΓ hΓm)
  have he := sunInd_density hi hj hE hEm
  have hd : (∫ x, sunInd E x * f x ∂μ) = m*d := by
    unfold d
    rw [sunInd_moment hE f, mul_div_cancel₀ _ hm.ne']
  have hg : Measurable (fun x => -((f x - d)^2)) := ((hf.sub measurable_const).pow_const 2).neg
  obtain ⟨G, hG⟩ := sun_lower_cut hg (hm.trans hT) ⟨hm.le, hT.le⟩
  obtain ⟨c, hc, hc'⟩ := hG.level hm hT
  have hη := sunInd_density hi hj hG.meas hG.mass
  have hq : ∀ᵐ x ∂μ, (-c < (f x - d)^2 → sunInd G x = 1) ∧
      ((f x - d)^2 < -c → sunInd G x = 0) := by
    refine Eventually.of_forall (fun x => ?_)
    constructor
    · intro h
      have hx : x ∈ G := by
        by_contra hn
        have hle : c ≤ -((f x - d)^2) := hc' x hn
        linarith
      exact indicator_of_mem hx _
    · intro h
      have hx : x ∉ G := by
        intro hn
        have hle : -((f x - d)^2) ≤ c := hc x hn
        linarith
      exact indicator_of_notMem hx _
  refine ⟨-c, ?_⟩
  filter_upwards [sun_threshold_of_variance_max hm he hopt hd hη hq] with x hx
  constructor
  · intro h
    by_contra hn
    have hh := hx.1 h
    simp [sunInd, hn] at hh
  · intro h hn
    have hh := hx.2 h
    simp [sunInd, hn] at hh
theorem sun_trace_threshold {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (Ico (0:ℝ) (2*Real.pi)))
    (hj : IntegrableOn (fun x => f x ^ 2) (Ico (0:ℝ) (2*Real.pi)))
    {E : Set ℝ} (he : E ⊆ Ico (0:ℝ) (2*Real.pi) ∧ MeasurableSet E ∧
      volume E = ENNReal.ofReal (2*Real.pi*α))
    (hmax : ∀ Γ, (Γ ⊆ Ico (0:ℝ) (2*Real.pi) ∧ MeasurableSet Γ ∧
      volume Γ = ENNReal.ofReal (2*Real.pi*α)) →
      sunTraceVariance (2*Real.pi*α) Γ f ≤ sunTraceVariance (2*Real.pi*α) E f) :
    ∃ q : ℝ, ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)),
      (q < (f x - (∫ y in E, f y)/(2*Real.pi*α))^2 → x ∈ E) ∧
      ((f x - (∫ y in E, f y)/(2*Real.pi*α))^2 < q → x ∉ E) := by
  let S := Ico (0:ℝ) (2*Real.pi)
  let ν := (volume : Measure ℝ).restrict S
  have hvol : ν univ = ENNReal.ofReal (2*Real.pi) := by
    simp only [ν, S, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ico, sub_zero]
  have : IsFiniteMeasure ν := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hm := mul_pos Real.two_pi_pos ha.1
  have hT : 2*Real.pi*α < ν.real univ := by
    have hh := mul_lt_mul_of_pos_left ha.2 Real.two_pi_pos
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    simpa only [mul_one] using hh
  have hint : E ∩ S = E := inter_eq_left.mpr he.1
  have he' : ν.real E = 2*Real.pi*α := by
    rw [measureReal_def, show ν E = volume E from by
      simp only [ν, Measure.restrict_apply he.2.1, hint],
      he.2.2, ENNReal.toReal_ofReal hm.le]
  have hopt : ∀ Γ, MeasurableSet Γ → ν.real Γ = 2*Real.pi*α →
      (∫ x in Γ, f x ^ 2 ∂ν) - (∫ x in Γ, f x ∂ν)^2/(2*Real.pi*α) ≤
      (∫ x in E, f x ^ 2 ∂ν) - (∫ x in E, f x ∂ν)^2/(2*Real.pi*α) := by
    intro Γ hΓ hΓm
    have hmass : volume (Γ ∩ S) = ENNReal.ofReal (2*Real.pi*α) := by
      rw [← hΓm, ofReal_measureReal]
      exact (Measure.restrict_apply hΓ).symm
    simp only [ν, Measure.restrict_restrict hΓ, Measure.restrict_restrict he.2.1, hint]
    exact hmax (Γ ∩ S) ⟨inter_subset_right, hΓ.inter measurableSet_Ico, hmass⟩
  have h := sun_trace_threshold_measure hm hT hf hi hj he.2.1 he' hopt
  simp only [ν, Measure.restrict_restrict he.2.1, hint] at h
  exact h
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private theorem sun_row_square {ν : Measure ℝ} {v z : ℝ → ℝ}
    (hz : Integrable z ν) (he : Integrable (fun y => v y ^ 2 * |z y|) ν) :
    (∫ y, v y * z y ∂ν) ^ 2 ≤
      ((∫ y, |z y| ∂ν) + 1) * (∫ y, v y ^ 2 * |z y| ∂ν) := by
  let B := ∫ y, |z y| ∂ν
  let Y := ∫ y, v y * z y ∂ν
  have hp : 0 < B + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg (fun _ => abs_nonneg _)) one_pos
  by_cases h : Integrable (fun y => v y * z y) ν
  · have hb (y : ℝ) : 2*(B+1)*Y * (v y * z y) ≤
        (B+1)^2 * (v y ^ 2 * |z y|) + Y^2 * |z y| := by
      rcases le_total 0 (z y) with hy | hy
      · rw [abs_of_nonneg hy]
        linarith only [mul_nonneg hy (sq_nonneg ((B+1)*v y - Y))]
      · rw [abs_of_nonpos hy]
        linarith only [mul_nonneg (neg_nonneg.mpr hy) (sq_nonneg ((B+1)*v y + Y))]
    have hi := integral_mono (h.const_mul (2*(B+1)*Y))
      ((he.const_mul ((B+1)^2)).add (hz.abs.const_mul (Y^2))) hb
    simp only [Pi.add_apply] at hi
    rw [integral_const_mul, integral_add (he.const_mul ((B+1)^2)) (hz.abs.const_mul (Y^2)),
      integral_const_mul, integral_const_mul] at hi
    change 2*(B+1)*Y * Y ≤ (B+1)^2 * (∫ y, v y ^ 2 * |z y| ∂ν) + Y^2 * B at hi
    change Y^2 ≤ (B+1) * (∫ y, v y ^ 2 * |z y| ∂ν)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hi, sq_nonneg Y]
  · rw [integral_undef h, zero_pow (show (2 : ℕ) ≠ 0 by decide)]
    exact mul_nonneg hp.le (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
theorem sun_row_L2_of_columns {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {K : ℝ → ℝ → ℝ} {M : ℝ} {z : ℝ → ℝ}
    (hm : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hcol : ∀ᵐ y ∂ν, Integrable (fun x => K x y ^ 2) μ ∧ (∫ x, K x y ^ 2 ∂μ) ≤ M)
    (hz : Integrable z ν) :
    MemLp (fun x => ∫ y, K x y * z y ∂ν) 2 μ := by
  let H (p : ℝ × ℝ) := K p.1 p.2 ^ 2 * |z p.2|
  have hH : AEStronglyMeasurable H (μ.prod ν) := by
    simp only [H, pow_two]
    exact (hm.mul hm).aestronglyMeasurable.mul hz.abs.aestronglyMeasurable.comp_snd
  have hi : Integrable H (μ.prod ν) := by
    refine (integrable_prod_iff' hH).mpr ⟨?_, ?_⟩
    · filter_upwards [hcol] with y hy using hy.1.mul_const |z y|
    · refine (hz.abs.const_mul M).mono_nonneg hH.norm.prod_swap.integral_prod_right'
        (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_
      filter_upwards [hcol] with y hy
      have he (x : ℝ) : ‖H (x,y)‖ = K x y ^ 2 * |z y| :=
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      change (∫ x, ‖H (x,y)‖ ∂μ) ≤ M * |z y|
      simp only [he, integral_mul_const]
      exact mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2 * z p.2) (μ.prod ν) :=
    hm.aestronglyMeasurable.mul hz.aestronglyMeasurable.comp_snd
  have hI := hf.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hI).mpr ?_
  refine (hi.integral_prod_left.const_mul ((∫ y, |z y| ∂ν) + 1)).mono_nonneg ?_
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  · simp only [pow_two]
    exact hI.mul hI
  · filter_upwards [hi.prod_right_ae] with x hx using sun_row_square (v := K x) hz hx
theorem sun_row_L2 {K : ℝ → ℝ → ℝ} {M l r : ℝ} {z : ℝ → ℝ}
    (hm : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hcol : ∀ y ∈ Ioo (0 : ℝ) Real.pi,
      IntegrableOn (fun x => K x y ^ 2) (Ioo (0 : ℝ) Real.pi) ∧
        (∫ x in Ioo (0 : ℝ) Real.pi, K x y ^ 2) ≤ M)
    (hsub : Ioo l r ⊆ Ioo (0 : ℝ) Real.pi) (hz : IntegrableOn z (Ioo l r)) :
    MemLp (fun x => ∫ y in Ioo l r, K x y * z y) 2
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  refine sun_row_L2_of_columns (K := K) (M := M) (ν := volume.restrict (Ioo l r)) hm ?_ hz
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := r))]
    with y hy using hcol y (hsub hy)
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private noncomputable def sunEulerBound : ℝ :=
  2 * ((∫ t in Ioc (-Real.pi) Real.pi, sunK t ^ 2) +
    ∫ _x in Ioo (0 : ℝ) Real.pi, Real.log 2 ^ 2)
private theorem sunEuler_upper {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) Real.pi)
    (hy : y ∈ Ioo (0 : ℝ) Real.pi) (hne : x ≠ y) :
    sunD x y ^ 2 ≤ 2 * (sunK (x-y)^2 + Real.log 2 ^ 2) := by
  have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < (x+y)/2 by linarith [hx.1, hy.1])
    (by linarith [hx.2, hy.2])
  have hlo := Real.log_le_log (mul_pos zero_lt_two (abs_pos.mpr hp.ne'))
    (mul_le_of_le_one_right zero_le_two (Real.abs_sin_le_one ((x+y)/2)))
  have hu : sunD x y ≤ sunK (x-y) + Real.log 2 := by
    rw [← sunK_sub_add hx hy hne,
      show sunK (x+y) = -Real.log (2 * |Real.sin ((x+y)/2)|) from rfl, sub_neg_eq_add]
    exact add_le_add le_rfl hlo
  have hh := pow_le_pow_left₀ (sunD_pos hx.1 hx.2 hy.1 hy.2 hne).le hu 2
  linarith only [hh, sq_nonneg (sunK (x-y) - Real.log 2)]
theorem sunD_columns : ∃ M : ℝ, ∀ y ∈ Ioo (0 : ℝ) Real.pi,
    MemLp (fun x => sunD x y) 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) ∧
      (∫ x in Ioo (0 : ℝ) Real.pi, sunD x y ^ 2) ≤ M := by
  refine ⟨sunEulerBound, ?_⟩
  intro y hy
  let S := Ioo (0 : ℝ) Real.pi
  let J := Ioc (y - Real.pi) (y - -Real.pi)
  have hl : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hi : IntervalIntegrable (fun t => sunK t ^ 2) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr
      (sunK_sq_Icc Real.pi_pos.le (by linarith [Real.pi_pos]))
  have hle := sub_le_sub_left hl y
  have hj : IntegrableOn (fun x => sunK (y-x)^2) J :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hi.symm.comp_sub_left y)
  have hs : S ⊆ J := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hK := intervalIntegral.integral_comp_sub_left (a := y-Real.pi) (b := y - -Real.pi)
    (fun t => sunK t ^ 2) y
  rw [sub_sub_cancel, sub_sub_cancel, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hl] at hK
  have hsmall := setIntegral_mono_set (s := S) hj
    (Eventually.of_forall (fun _ => sq_nonneg _))
    (Eventually.of_forall (fun _ hx => hs hx))
  have hc : IntegrableOn (fun _ : ℝ => Real.log 2 ^ 2) S := by
    unfold S
    exact integrable_const _
  let M (x : ℝ) := 2 * (sunK (y-x)^2 + Real.log 2 ^ 2)
  have hM : IntegrableOn M S := Integrable.const_mul ((hj.mono_set hs).add hc) 2
  have hD : Measurable (fun x => sunD x y) := by unfold sunD; fun_prop
  have hb : ∀ᵐ x ∂volume.restrict S, sunD x y ^ 2 ≤ M x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) y)] with x hx hne
    unfold M
    rw [← sunK_neg (y-x), neg_sub]
    exact sunEuler_upper hx hy hne
  have hsq : IntegrableOn (fun x => sunD x y ^ 2) S := by
    have hm : Measurable (fun x => sunD x y ^ 2) := (continuous_pow 2).measurable.comp hD
    refine Integrable.mono' hM hm.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mpr hsq,
    (integral_mono_ae hsq hM hb).trans ?_⟩
  unfold M sunEulerBound
  rw [integral_const_mul, integral_add (hj.mono_set hs) hc]
  exact mul_le_mul_of_nonneg_left (add_le_add (hsmall.trans_eq hK) le_rfl) zero_le_two
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
theorem SunArcEquations.slope_memLp {d a τ k : ℝ} {u z : ℝ → ℝ}
    (he : SunArcEquations d a τ k u z) :
    MemLp z 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  obtain ⟨M, hM⟩ := sunD_columns
  have hm : Measurable (fun p : ℝ × ℝ => sunD p.1 p.2) := by
    unfold sunD
    fun_prop
  have hcol (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) Real.pi) :=
    And.intro (hM y hy).1.integrable_sq (hM y hy).2
  have h₁ : a ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨he.order.trans_lt he.width, by linarith only [he.width, he.separated]⟩
  have h₂ : sunR d a ∈ Ioo (0 : ℝ) Real.pi := by
    unfold sunR
    constructor <;> linarith only [he.order, he.width, he.separated]
  have hleft := sun_row_L2 (K := sunD) hm hcol (Ioo_subset_Ioo le_rfl h₁.2.le)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₁.1.le).mp (he.integrable 0 a))
  have hright := sun_row_L2 (K := sunD) hm hcol (Ioo_subset_Ioo h₂.1.le le_rfl)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₂.2.le).mp (he.integrable _ _))
  have hends := ((hM a h₁).1.add (hM _ h₂).1).const_mul τ
  refine (((hleft.add hright).add hends).const_mul k⁻¹).ae_eq ?_
  filter_upwards [he.equation] with x hx
  have h := hx.2
  rw [intervalIntegral.integral_of_le h₁.1.le, intervalIntegral.integral_of_le h₂.2.le,
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc] at h
  exact (congrArg (k⁻¹ * ·) h.symm).trans (inv_mul_cancel_left₀ he.scale.ne' _)
theorem SunArcEquations.odd_integrals {d a τ k : ℝ} {u z : ℝ → ℝ}
    (he : SunArcEquations d a τ k u z) :
    SunOddIntegrable d a (sunNeg (sunSlopeDiff d z)) ∧
    SunSineExhaustion d a (sunNeg (sunSlopeDiff d z)) := by
  have hπ : a < Real.pi := by linarith only [he.width, he.separated]
  have hi := sun_odd_integrable he.order he.width.le hπ
    (sun_slope_L2 he hπ.le he.slope_memLp)
  exact ⟨hi, sun_sine_exhaustion he.order he.width.le hπ.le (fun _ => le_max_right _ _) hi⟩
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem sun_euler_quadratic {A B C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ A + 2*t*B + t^2*C) : B^2 ≤ A * (C+1) := by
  let t := -B / (C+1)
  have hp := add_pos_of_nonneg_of_pos hc one_pos
  have he : t * (C+1) = -B := div_mul_cancel₀ _ hp.ne'
  have hu : 0 ≤ (A + 2*t*B + t^2*(C+1)) * (C+1) :=
    mul_nonneg (by linarith only [h t, sq_nonneg t]) hp.le
  have hv : (A + 2*t*B + t^2*(C+1)) * (C+1) =
      A * (C+1) + 2*(t*(C+1))*B + (t*(C+1))^2 := by ring
  rw [hv, he] at hu
  linarith only [hu]
private theorem sun_euler_trial (p q : TrigPoly) (t : ℝ) :
    ∃ r : TrigPoly, (∀ x, trigEval r x = trigEval p x + t * trigEval q x) ∧
      dirichletEnergy r = dirichletEnergy p + 2*t*energyPair p q + t^2*dirichletEnergy q := by
  let u : Fin 2 → TrigPoly := fun i => if i = 0 then p else q
  let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else t
  let r := ∑ j, c j • u j
  have h (v : TrigPoly) : energyPair r v = energyPair p v + t * energyPair q v := by
    unfold r
    rw [energyPair_sum (k := 1) u c, Fin.sum_univ_two]
    change 1 * energyPair p v + t * energyPair q v = _
    rw [one_mul]
  refine ⟨r, ?_, ?_⟩
  · intro x
    unfold r
    rw [trigEval_trialSum (k := 1) u c, Fin.sum_univ_two]
    change 1 * trigEval p x + t * trigEval q x = _
    rw [one_mul]
  · rw [← energyPair_self r, h, energyPair_comm p r, h, energyPair_comm q r, h,
      energyPair_comm q p, energyPair_self, energyPair_self]
    ring
variable {E : Set ℝ} {m : ℝ}
noncomputable def sunCov (m : ℝ) (E : Set ℝ) (f g : ℝ → ℝ) : ℝ :=
  (∫ x in E, f x * g x) - (∫ x in E, f x) * (∫ x in E, g x) / m
private theorem sun_euler_expand (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (m : ℝ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    sunTraceVariance m E (fun x => f x + t*g x) =
      sunTraceVariance m E f + 2*t*sunCov m E f g + t^2*sunTraceVariance m E g := by
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u E :=
    hu.integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self)
  have he (x : ℝ) : (f x + t*g x)^2 = f x^2 + 2*t*(f x*g x) + t^2*g x^2 := by ring
  have h₁ : IntegrableOn (fun x => f x^2) E := hi (hf.pow 2)
  have h₂ : IntegrableOn (fun x => 2*t*(f x*g x)) E :=
    (hi (hf.mul hg)).const_mul (2*t)
  have h₃ : IntegrableOn (fun x => t^2*g x^2) E := (hi (hg.pow 2)).const_mul (t^2)
  have h₄ : IntegrableOn (fun x => f x^2 + 2*t*(f x*g x)) E := h₁.add h₂
  unfold sunTraceVariance sunCov
  simp only [he]
  rw [integral_add h₄ h₃, integral_add h₁ h₂, integral_add (hi hf) ((hi hg).const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring
theorem sun_euler_residual (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi))
    (he : MeasurableSet E) (hv : volume E = ENNReal.ofReal m) (p q : TrigPoly) (c : ℝ) :
    (energyPair p q - steklovEig 1 E *
      sunCov m E (fun x => trigEval p x - c) (trigEval q))^2 ≤
      (dirichletEnergy p - steklovEig 1 E * sunVariance E p) *
        (dirichletEnergy q - steklovEig 1 E * sunVariance E q + 1) := by
  have hv' : 0 < volume E := by rw [hv]; exact ENNReal.ofReal_pos.mpr hm
  have hb := (first_lower_iff_variance hs he hv').mp le_rfl
  apply sun_euler_quadratic (sub_nonneg.mpr (hb q))
  intro t
  obtain ⟨r, hr, henergy⟩ := sun_euler_trial p q t
  have hf : Continuous (fun x => trigEval p x - c) :=
    (analyticOnNhd_trigEval p).continuous.sub continuous_const
  have hg := (analyticOnNhd_trigEval q).continuous
  have hq : sunTraceVariance m E (trigEval q) = sunVariance E q := by
    simpa only [sub_zero] using sun_trace_variance_shift hs hm hv q 0
  have hvx (x : ℝ) : trigEval r x - c = trigEval p x - c + t * trigEval q x := by
    rw [hr]
    ring
  have h := hb r
  rw [henergy, ← sun_trace_variance_shift hs hm hv r c] at h
  simp only [hvx] at h
  rw [sun_euler_expand hs m hf hg t, sun_trace_variance_shift hs hm hv p c, hq] at h
  linarith only [h]
theorem sun_cov_limit {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} (m : ℝ)
    (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi))
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hg : MemLp g 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (ht : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi), (F n x - f x)^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => sunCov m E (F n) g) atTop (𝓝 (sunCov m E f g)) := by
  let D := Ico (0 : ℝ) (2*Real.pi)
  let e (n : ℕ) (x : ℝ) := F n x - f x
  have he (n : ℕ) : MemLp (e n) 2 (volume.restrict D) := (hF n).sub hf
  have hu {u : ℝ → ℝ} (h : MemLp u 2 (volume.restrict D)) :
      Tendsto (fun n => ∫ x in E, F n x * u x) atTop (𝓝 (∫ x in E, f x * u x)) := by
    have hh := (sun_moment_pair_limit h he ht (fun _ => E) (fun _ => hs)).add_const
      (∫ x in E, f x * u x)
    rw [zero_add] at hh
    refine hh.congr' (Eventually.of_forall fun i => ?_)
    have hi : IntegrableOn (fun x => F i x * u x) D := (hF i).integrable_mul h
    have hj : IntegrableOn (fun x => f x * u x) D := hf.integrable_mul h
    simp only [e, sub_mul, integral_sub (hi.mono_set hs) (hj.mono_set hs), sub_add_cancel]
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict D) := memLp_const _
  have hmean : Tendsto (fun i => ∫ x in E, F i x) atTop (𝓝 (∫ x in E, f x)) := by
    simpa only [mul_one] using hu hone
  exact (hu hg).sub ((hmean.mul_const (∫ x in E, g x)).div_const m)
private theorem sun_euler_zero {A B : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 0))
    (hB : ∀ n, B n ^ 2 ≤ A n) : Tendsto B atTop (𝓝 0) := by
  have ht := (Real.continuous_sqrt.tendsto 0).comp hA
  rw [Real.sqrt_zero] at ht
  have hn := ht.neg
  rw [neg_zero] at hn
  have hb (n : ℕ) : |B n| ≤ Real.sqrt (A n) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hB n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn ht
    (fun n => (abs_le.mp (hb n)).1) (fun n => (abs_le.mp (hb n)).2)
theorem sun_euler_limit {f : ℝ → ℝ} {p : ℕ → TrigPoly} (hm : 0 < m)
    (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m)
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hn : sunTraceVariance m E f = 1)
    (hp : Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 (steklovEig 1 E)))
    (ht : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0)) (q : TrigPoly) :
    Tendsto (fun n => energyPair (p n) q) atTop (𝓝 (steklovEig 1 E *
      ((∫ x in E, f x * trigEval q x) - (∫ x in E, f x) * (∫ x in E, trigEval q x) / m))) := by
  let F (i : ℕ) (x : ℝ) := trigEval (p i) x - (p i).1 0
  have hmem {g : ℝ → ℝ} (h : Continuous g) :
      MemLp g 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
      ((h.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hF (i : ℕ) : MemLp (F i) 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))) :=
    hmem ((analyticOnNhd_trigEval (p i)).continuous.sub continuous_const)
  have hcov := (sun_cov_limit m hs hf (hmem (analyticOnNhd_trigEval q).continuous)
    hF ht).const_mul (steklovEig 1 E)
  have hz := sun_limit_variance (p := p) hm hf ht (fun _ => E) (fun _ => hs) (fun _ => hv)
  have hvar : Tendsto (fun i => sunVariance E (p i)) atTop (𝓝 1) := by
    simpa only [hn, sub_add_cancel, zero_add] using hz.add_const (sunTraceVariance m E f)
  have hA := (hp.sub (hvar.const_mul (steklovEig 1 E))).mul_const
    (dirichletEnergy q - steklovEig 1 E * sunVariance E q + 1)
  rw [mul_one, sub_self, zero_mul] at hA
  have hB := sun_euler_zero (B := fun i =>
    energyPair (p i) q - steklovEig 1 E * sunCov m E (F i) (trigEval q)) hA
      (fun i => sun_euler_residual hm hs he hv (p i) q ((p i).1 0))
  simpa only [sub_add_cancel, zero_add, sunCov] using hB.add hcov
theorem SunTraceLimit.euler {f : ℝ → ℝ} (h : SunTraceLimit (steklovEig 1 E) f)
    (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m) (hn : sunTraceVariance m E f = 1) :
    ∃ p : ℕ → TrigPoly, Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 (steklovEig 1 E)) ∧
      Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
        ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0) ∧
      ∀ q : TrigPoly, Tendsto (fun n => energyPair (p n) q) atTop (𝓝 (steklovEig 1 E *
        ((∫ x in E, f x * trigEval q x) - (∫ x in E, f x) * (∫ x in E, trigEval q x) / m))) := by
  obtain ⟨p, hp, ht⟩ := h.approx
  exact ⟨p, hp, ht, sun_euler_limit hm hs he hv h.square hn hp ht⟩
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
theorem sun_axis_cut {E : Set ℝ} {β τ : ℝ} {g u : ℝ → ℝ}
    (hg : Function.Periodic g (2*Real.pi))
    (hu : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, g (x+β) = u |x|)
    (hcut : ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
      (τ^2 < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < τ^2 → x ∉ E)) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      (τ^2 < u |x| ^ 2 → diskDensity E (x+β) = 1) ∧
      (u |x| ^ 2 < τ^2 → diskDensity E (x+β) = 0) := by
  let P (x : ℝ) := x ∈ Ico (0 : ℝ) (2*Real.pi) →
    (τ^2 < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < τ^2 → x ∉ E)
  have he : ∀ᵐ x ∂(volume : Measure ℝ), P x :=
    (ae_restrict_iff' measurableSet_Ico).mp hcut
  have ht (n : ℤ) : ∀ᵐ x ∂(volume : Measure ℝ), P (x+β-n • (2*Real.pi)) := by
    have hs := (measurePreserving_add_right (volume : Measure ℝ)
      (β - n • (2*Real.pi))).quasiMeasurePreserving.ae he
    simpa only [sub_eq_add_neg, add_assoc] using hs
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ae_all_iff.mpr ht] with x hx
  intro hi
  let y := toIcoMod Real.two_pi_pos 0 (x+β)
  have hy : y ∈ Ico (0 : ℝ) (2*Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 (x+β)
  have hp : P y := hx (toIcoDiv Real.two_pi_pos 0 (x+β))
  have hc := hp hy
  have hgy : g (x+β) = g y := by
    simpa only [toIcoMod_add_toIcoDiv_zsmul] using
      hg.zsmul (toIcoDiv Real.two_pi_pos 0 (x+β)) (toIcoMod Real.two_pi_pos 0 (x+β))
  rw [← hgy, hu x hi] at hc
  constructor
  · intro h
    exact indicator_of_mem (hc.1 h) (fun _ => (1 : ℝ))
  · intro h
    exact indicator_of_notMem (hc.2 h) (fun _ => (1 : ℝ))
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
theorem SunArcMoments.length {Γ : Set ℝ} {a b β α : ℝ} (h : SunArcMoments Γ a b β)
    (hα : 0 < α) (hv : volume Γ = ENNReal.ofReal (2*Real.pi*α)) :
    a + b = Real.pi * α := by
  have hh := h (fun _ => 1) continuous_const (fun _ => rfl)
  rw [setIntegral_const, intervalIntegral.integral_const, intervalIntegral.integral_const,
    measureReal_def, hv, ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos hα).le] at hh
  simp only [smul_eq_mul, mul_one] at hh
  linarith only [hh]
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private theorem sun_axis_slice {D f : ℝ → ℝ} {l r c : ℝ}
    (hl : -Real.pi ≤ l) (hr : r ≤ Real.pi) (hlr : l ≤ r)
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-Real.pi) Real.pi), x ∈ Ioo l r → D x = c) :
    (∫ x in l..r, D x * f x) = c * (∫ x in l..r, f x) := by
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_of_le hlr, ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  have hh := (ae_restrict_iff' measurableSet_Ioo).mp h
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := r)),
    ae_restrict_of_ae hh] with x hx hd
  rw [hd ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩ hx]
private theorem sun_axis_levels {u : ℝ → ℝ} {a b τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b < Real.pi) (hτ : 0 < τ)
    (hanti : StrictAntiOn u (Icc (0:ℝ) Real.pi)) (hl : u a = τ)
    (hr : u (Real.pi-b) = -τ) {x : ℝ} (hx : x ∈ Ioo (-Real.pi) Real.pi) :
    (|x| < a ∨ Real.pi-b < |x| → τ^2 < u |x| ^ 2) ∧
    (a < |x| → |x| < Real.pi-b → u |x| ^ 2 < τ^2) := by
  have hX : |x| ∈ Icc (0:ℝ) Real.pi := ⟨abs_nonneg _, (abs_lt.mpr ⟨hx.1, hx.2⟩).le⟩
  have hA : a ∈ Icc (0:ℝ) Real.pi := ⟨ha.le, by linarith⟩
  have hB : Real.pi-b ∈ Icc (0:ℝ) Real.pi := ⟨by linarith, by linarith⟩
  constructor
  · intro h
    rw [← sq_abs (u |x|)]
    apply (sq_lt_sq₀ hτ.le (abs_nonneg (u |x|))).mpr
    rcases h with h | h
    · exact (hl.ge.trans_lt (hanti hX hA h)).trans_le (le_abs_self _)
    · have hlt : u |x| < -τ := (hanti hB hX h).trans_eq hr
      exact (show τ < -(u |x|) by linarith only [hlt]).trans_le (neg_le_abs _)
  · intro h₁ h₂
    have hu : u |x| < τ := (hanti hA hX h₁).trans_eq hl
    have hd : -τ < u |x| := hr.ge.trans_lt (hanti hX hB h₂)
    have h := (sq_lt_sq₀ (abs_nonneg (u |x|)) hτ.le).mpr (abs_lt.mpr ⟨hd, hu⟩)
    rwa [sq_abs] at h
theorem sun_axis_moments {E : Set ℝ} (hs : E ⊆ Set.Ico (0:ℝ) (2*Real.pi))
    (hm : MeasurableSet E) {u : ℝ → ℝ} {a b β τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b < Real.pi) (hτ : 0 < τ)
    (hanti : StrictAntiOn u (Set.Icc (0:ℝ) Real.pi)) (hl : u a = τ)
    (hr : u (Real.pi-b) = -τ)
    (hcut : ∀ᵐ x ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      (τ^2 < u |x| ^ 2 → diskDensity E (x+β) = 1) ∧
      (u |x| ^ 2 < τ^2 → diskDensity E (x+β) = 0)) :
    SunArcMoments E a b β := by
  intro f hc hp
  let D (x : ℝ) := diskDensity E (x+β)
  let g (x : ℝ) := f (x+β)
  let w (x : ℝ) := diskDensity E x * f x
  let G (x : ℝ) := D x * g x
  have hw : Function.Periodic w (2*Real.pi) := (diskDensity_periodic E).mul hp
  have hg : Continuous g := hc.comp (continuous_id.add continuous_const)
  have hg' : Function.Periodic g (2*Real.pi) := by
    intro x
    unfold g
    rw [add_right_comm, hp (x+β)]
  have hi (l r : ℝ) : IntervalIntegrable G volume l r := by
    have hi' : IntervalIntegrable w volume (l+β) (r+β) :=
      diskDensity_mul_integrable hm hc _ _
    have ht := hi'.comp_add_right β
    rw [add_sub_cancel_right, add_sub_cancel_right] at ht
    exact ht
  have hfull : (∫ x in E, f x) = ∫ x in -Real.pi..Real.pi, G x := by
    rw [← diskDensity_mul_integral hs hm f]
    change (∫ x in (0:ℝ)..2*Real.pi, w x) = ∫ x in -Real.pi..Real.pi, w (x+β)
    rw [intervalIntegral.integral_comp_add_right w,
      show Real.pi+β = -Real.pi+β + 2*Real.pi by ring,
      hw.intervalIntegral_add_eq (-Real.pi+β) 0, zero_add]
  have block (l r c : ℝ) (hl' : -Real.pi ≤ l) (hr' : r ≤ Real.pi) (hlr : l ≤ r)
      (hslice : ∀ x ∈ Ioo l r, (|x| < a ∨ Real.pi-b < |x|) ∧ c = 1 ∨
        (a < |x| ∧ |x| < Real.pi-b) ∧ c = 0) :
      (∫ x in l..r, G x) = c * (∫ x in l..r, g x) := by
    apply sun_axis_slice (D := D) (f := g) hl' hr' hlr
    filter_upwards [hcut] with x hχ
    intro hx
    have hlev := sun_axis_levels ha hb hsum hτ hanti hl hr
      (x := x) ⟨hl'.trans_lt hx.1, hx.2.trans_le hr'⟩
    rcases hslice x hx with ⟨h, rfl⟩ | ⟨⟨h₁,h₂⟩, rfl⟩
    · exact hχ.1 (hlev.1 h)
    · exact hχ.2 (hlev.2 h₁ h₂)
  have h₁ := block (-Real.pi) (-Real.pi+b) 1 le_rfl (by linarith) (by linarith)
    (fun x hx => Or.inl ⟨Or.inr (by linarith only [hx.2, neg_le_abs x]), rfl⟩)
  have h₂ := block (-Real.pi+b) (-a) 0 (by linarith) (by linarith) (by linarith)
    (fun x hx => Or.inr ⟨⟨by linarith only [hx.2, neg_le_abs x],
      abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩, rfl⟩)
  have h₃ := block (-a) a 1 (by linarith) (by linarith) (by linarith)
    (fun x hx => Or.inl ⟨Or.inl (abs_lt.mpr ⟨hx.1, hx.2⟩), rfl⟩)
  have h₄ := block a (Real.pi-b) 0 (by linarith) (by linarith) (by linarith)
    (fun x hx => Or.inr ⟨⟨hx.1.trans_le (le_abs_self x),
      abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩⟩, rfl⟩)
  have h₅ := block (Real.pi-b) Real.pi 1 (by linarith) le_rfl (by linarith)
    (fun x hx => Or.inl ⟨Or.inr (hx.1.trans_le (le_abs_self x)), rfl⟩)
  have hw₁ : (∫ x in -Real.pi..(-Real.pi+b), g x) =
      ∫ x in Real.pi..Real.pi+b, g x := by
    have h := intervalIntegral.integral_comp_add_right
      (a := -Real.pi) (b := -Real.pi+b) g (2*Real.pi)
    have hg'' (x : ℝ) : g (x + 2*Real.pi) = g x := hg' x
    simp only [hg''] at h
    rwa [show -Real.pi + 2*Real.pi = Real.pi by ring,
      show -Real.pi + b + 2*Real.pi = Real.pi+b by ring] at h
  change (∫ x in E, f x) = (∫ x in -a..a, g x) + ∫ x in Real.pi-b..Real.pi+b, g x
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals
        (hi (-Real.pi) (-Real.pi+b)) (hi _ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi+b) (-a)) (hi _ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-a) a) (hi _ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hi a (Real.pi-b)) (hi _ Real.pi),
      h₁, h₂, h₃, h₄, h₅, hw₁,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (Real.pi-b) Real.pi) (hg.intervalIntegrable _ (Real.pi+b))]
  ring
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private theorem sun_axis_repr {β : ℝ} {g : ℝ → ℝ}
    (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β)) (x : ℝ) :
    ∃ t ∈ Icc (0:ℝ) Real.pi, ∃ n : ℤ, g x = g (t+β) ∧
      (x = t+β+n • (2*Real.pi) ∨ x = -t+β+n • (2*Real.pi)) := by
  let y := toIcoMod Real.two_pi_pos (-Real.pi) (x-β)
  let n := toIcoDiv Real.two_pi_pos (-Real.pi) (x-β)
  have hy : y ∈ Ico (-Real.pi) (-Real.pi+2*Real.pi) :=
    toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (x-β)
  have he : y + n • (2*Real.pi) = x-β := by
    simp only [y, n, toIcoMod_add_toIcoDiv_zsmul]
  have hx : x = y+β+n • (2*Real.pi) := by linarith only [he]
  have hv : g x = g (y+β) := by
    calc g x = g (y+β+n • (2*Real.pi)) := congrArg g hx
         _ = _ := hp.zsmul n (y+β)
  refine ⟨|y|, ⟨abs_nonneg _, abs_le.mpr ⟨hy.1, by linarith only [hy.2]⟩⟩, n, ?_⟩
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    exact ⟨hv, Or.inl hx⟩
  · rw [abs_of_nonpos h, neg_neg]
    exact ⟨hv.trans (haxis y).symm, Or.inr hx⟩
theorem sun_axis_ae_ne {β : ℝ} {g : ℝ → ℝ}
    (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hanti : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi)) (v : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), g x ≠ v := by
  by_cases hv : ∃ t ∈ Icc (0:ℝ) Real.pi, g (t+β) = v
  · obtain ⟨t, ht, htv⟩ := hv
    have h₁ (n : ℤ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t+β+n • (2*Real.pi) :=
      Measure.ae_ne volume _
    have h₂ (n : ℤ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -t+β+n • (2*Real.pi) :=
      Measure.ae_ne volume _
    filter_upwards [ae_all_iff.mpr h₁, ae_all_iff.mpr h₂] with x hx hy
    intro he
    obtain ⟨s, hs, n, hgs, hns⟩ := sun_axis_repr hp haxis x
    have hst : s = t := hanti.injOn hs ht (hgs.symm.trans (he.trans htv.symm))
    subst s
    exact hns.elim (hx n) (hy n)
  · apply Eventually.of_forall
    intro x he
    obtain ⟨s, hs, _, hgs, _⟩ := sun_axis_repr hp haxis x
    exact hv ⟨s, hs, hgs.symm.trans he⟩
private theorem sun_axis_nonzero {E : Set ℝ} {g : ℝ → ℝ}
    (hi : IntegrableOn g E) (hm : (∫ x in E, g x) = 0)
    (hu : (∫ x in E, g x ^ 2) = 1) (hn : ∀ᵐ x ∂volume.restrict E, 0 ≤ g x) :
    False := by
  have he : g =ᵐ[volume.restrict E] 0 := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hm
  have hz : (∫ x in E, g x ^ 2) = ∫ _x in E, (0:ℝ) := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change g x = 0 at hx
    simp [hx]
  rw [hu, integral_zero] at hz
  exact one_ne_zero hz
theorem sun_axis_endpoints {E : Set ℝ} {α β q : ℝ} {g : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2*Real.pi*α)) (hα : α ∈ Ioo (0:ℝ) 1)
    (hg : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hanti : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi))
    (hmean : (∫ x in E, g x) = 0) (hunit : (∫ x in E, g x ^ 2) = 1)
    (hcut : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)),
      (q < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < q → x ∉ E)) :
    0 < q ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b < Real.pi ∧
      g (a+β) = Real.sqrt q ∧ g (Real.pi-b+β) = -Real.sqrt q := by
  have hn := sun_axis_ae_ne hp haxis hanti
  have hχ := (ae_restrict_iff' measurableSet_Ico).mp hcut
  have hq : 0 < q := by
    by_contra! h
    have heq : Ico (0:ℝ) (2*Real.pi) =ᵐ[volume] E := by
      filter_upwards [hχ, hn 0] with x hx hx'
      exact propext ⟨fun hi => (hx hi).1 (h.trans_lt (sq_pos_of_ne_zero hx')), fun hi => hs hi⟩
    have hw := measure_congr heq
    rw [Real.volume_Ico, sub_zero, hv] at hw
    exact ((ENNReal.ofReal_lt_ofReal_iff Real.two_pi_pos).mpr
      (show 2*Real.pi*α < 2*Real.pi by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hα.2 Real.two_pi_pos)).ne hw.symm
  let τ := Real.sqrt q
  have ht : 0 < τ := Real.sqrt_pos.2 hq
  have htq : τ ^ 2 = q := Real.sq_sqrt hq.le
  have hlarge : ∀ᵐ x ∂volume.restrict E, τ < g x ∨ g x < -τ := by
    filter_upwards [ae_restrict_mem (μ := volume) he, ae_restrict_of_ae hχ,
      ae_restrict_of_ae (hn τ), ae_restrict_of_ae (hn (-τ))] with x hx hxe h₁ h₂
    by_contra! h
    have hu := lt_of_le_of_ne h.1 h₁
    have hl := lt_of_le_of_ne h.2 (Ne.symm h₂)
    apply (hxe (hs hx)).2 _ hx
    nlinarith only [htq, mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]
  let G (x : ℝ) := g (x+β)
  have hi : IntegrableOn g E :=
    hg.integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self)
  have hb (x : ℝ) : G Real.pi ≤ g x ∧ g x ≤ G 0 := by
    obtain ⟨t, hT, _, hxt, _⟩ := sun_axis_repr hp haxis x
    rw [hxt]
    exact ⟨hanti.antitoneOn hT ⟨Real.pi_pos.le, le_rfl⟩ hT.2,
      hanti.antitoneOn ⟨le_rfl, Real.pi_pos.le⟩ hT hT.1⟩
  have h0 : τ < G 0 := by
    by_contra! h
    refine sun_axis_nonzero (g := fun x => -g x) (Integrable.neg hi)
      (by rw [integral_neg, hmean, neg_zero]) (by simpa only [neg_sq] using hunit) ?_
    filter_upwards [hlarge] with x hx
    rcases hx with hx | hx <;> linarith only [hx, (hb x).2, h, ht]
  have hπ : G Real.pi < -τ := by
    by_contra! h
    apply sun_axis_nonzero hi hmean hunit
    filter_upwards [hlarge] with x hx
    rcases hx with hx | hx <;> linarith only [hx, (hb x).1, h, ht]
  have hc : Continuous G := hg.comp (continuous_id.add continuous_const)
  obtain ⟨a, ha, heA⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
    (show τ ∈ Icc (G Real.pi) (G 0) from ⟨by linarith only [hπ, ht], h0.le⟩)
  obtain ⟨c, hC, heC⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
    (show -τ ∈ Icc (G Real.pi) (G 0) from ⟨hπ.le, by linarith only [h0, ht]⟩)
  have ha0 : 0 < a := ha.1.lt_of_ne (by
    intro h
    rw [← h] at heA
    exact h0.ne heA.symm)
  have hcπ : c < Real.pi := hC.2.lt_of_ne (by
    intro h
    rw [h] at heC
    exact hπ.ne heC)
  have hac : a < c := by
    by_contra! h
    have h' : G a ≤ G c := hanti.antitoneOn hC ha h
    linarith only [heA, heC, h', ht]
  refine ⟨hq, a, Real.pi-c, ha0, sub_pos.mpr hcπ, by linarith only [hac], heA, ?_⟩
  rw [sub_sub_cancel]
  exact heC
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
structure SunAxisArcs (E : Set ℝ) (a b β τ : ℝ) (g : ℝ → ℝ) : Prop where
  order : b ≤ a
  width : 0 < b
  separated : a+b < Real.pi
  threshold : 0 < τ
  continuous : Continuous g
  periodic : Function.Periodic g (2*Real.pi)
  axis : ∀ x : ℝ, g (-x+β) = g (x+β)
  monotone : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi)
  left : g (a+β) = τ
  right : g (Real.pi-b+β) = -τ
  moments : SunArcMoments E a b β
  mean : (∫ x in (0:ℝ)..a, g (x+β)) + (∫ x in Real.pi-b..Real.pi, g (x+β)) = 0
private theorem sun_axis_flip {g : ℝ → ℝ} {β : ℝ}
    (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β)) (x : ℝ) :
    g (2*Real.pi-x+β) = g (x+β) := by
  rw [show 2*Real.pi-x+β = (-x+β)+2*Real.pi by ring, hp (-x+β), haxis]
theorem sun_axis_mean {E : Set ℝ} {g : ℝ → ℝ} {a b β : ℝ}
    (hg : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hmean : (∫ x in E, g x) = 0) (hm : SunArcMoments E a b β) :
    (∫ x in (0:ℝ)..a, g (x+β)) + (∫ x in Real.pi-b..Real.pi, g (x+β)) = 0 := by
  let G (x : ℝ) := g (x+β)
  have hc : Continuous G := hg.comp (continuous_id.add continuous_const)
  have h₁ : (∫ x in -a..0, G x) = ∫ x in (0:ℝ)..a, G x := by
    have he (x : ℝ) : G (-x) = G x := haxis x
    have h := intervalIntegral.integral_comp_neg G (a := 0) (b := a)
    simp only [he, neg_zero] at h
    exact h.symm
  have h₂ : (∫ x in Real.pi..Real.pi+b, G x) = ∫ x in Real.pi-b..Real.pi, G x := by
    have he (x : ℝ) : G (2*Real.pi-x) = G x := sun_axis_flip hp haxis x
    have h := intervalIntegral.integral_comp_sub_left (a := Real.pi) (b := Real.pi+b)
      G (2*Real.pi)
    simp only [he] at h
    rwa [show 2*Real.pi-(Real.pi+b) = Real.pi-b by ring,
      show 2*Real.pi-Real.pi = Real.pi by ring] at h
  have h : (∫ x in E, g x) = (∫ x in -a..a, G x) + ∫ x in Real.pi-b..Real.pi+b, G x :=
    hm g hg hp
  rw [hmean, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable 0 a),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (Real.pi-b) Real.pi) (hc.intervalIntegrable Real.pi (Real.pi+b)),
    h₁, h₂] at h
  change (∫ x in (0:ℝ)..a, G x) + (∫ x in Real.pi-b..Real.pi, G x) = 0
  linarith only [h]
private theorem sun_axis_arcs {E : Set ℝ} {a b β τ : ℝ} {g : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hg : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hanti : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi))
    (hmean : (∫ x in E, g x) = 0)
    (hcut : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)),
      (τ ^ 2 < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < τ ^ 2 → x ∉ E))
    (hba : b ≤ a) (hb : 0 < b) (hab : a+b < Real.pi) (ht : 0 < τ)
    (hl : g (a+β) = τ) (hr : g (Real.pi-b+β) = -τ) :
    SunAxisArcs E a b β τ g := by
  have hu : ∀ x ∈ Ioo (-Real.pi) Real.pi, g (x+β) = g (|x|+β) := by
    intro x _
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      exact (haxis x).symm
  have hm := sun_axis_moments hs he (hb.trans_le hba) hb hab ht hanti hl hr
    (sun_axis_cut (u := fun x => g (x+β)) hp hu hcut)
  exact ⟨hba, hb, hab, ht, hg, hp, haxis, hanti, hl, hr, hm,
    sun_axis_mean hg hp haxis hmean hm⟩
theorem sun_axis_ordered {E : Set ℝ} {α β q : ℝ} {g : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2*Real.pi*α)) (hα : α ∈ Ioo (0:ℝ) 1)
    (hg : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hanti : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi))
    (hmean : (∫ x in E, g x) = 0) (hunit : (∫ x in E, g x ^ 2) = 1)
    (hcut : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)),
      (q < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < q → x ∉ E)) :
    0 < q ∧ ∃ a b γ s : ℝ, s ^ 2 = 1 ∧ SunAxisArcs E a b γ (Real.sqrt q) (fun x => s*g x) := by
  obtain ⟨hq, a, b, ha, hb, hab, hl, hr⟩ :=
    sun_axis_endpoints hs he hv hα hg hp haxis hanti hmean hunit hcut
  have ht := Real.sqrt_pos.2 hq
  refine ⟨hq, ?_⟩
  rcases le_total b a with hba | hba
  · refine ⟨a, b, β, 1, one_pow _, ?_⟩
    simp only [one_mul]
    exact sun_axis_arcs hs he hg hp haxis hanti hmean
      (by rwa [Real.sq_sqrt hq.le]) hba hb hab ht hl hr
  · let γ := Real.pi+β
    have hflip (x : ℝ) : g (x+γ) = g (Real.pi-x+β) := by
      rw [show x+γ = 2*Real.pi-(Real.pi-x)+β by unfold γ; ring]
      exact sun_axis_flip hp haxis (Real.pi-x)
    have haxis' (x : ℝ) : -g (-x+γ) = -g (x+γ) := by
      rw [hflip x, show -x+γ = Real.pi-x+β by unfold γ; ring]
    have hanti' : StrictAntiOn (fun x => -g (x+γ)) (Icc (0:ℝ) Real.pi) := by
      intro x hx y hy hxy
      have hR (t : ℝ) (ht' : t ∈ Icc (0:ℝ) Real.pi) : Real.pi-t ∈ Icc (0:ℝ) Real.pi :=
        ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht'.1⟩
      change -g (y+γ) < -g (x+γ)
      rw [hflip x, hflip y]
      exact neg_lt_neg (hanti (hR y hy) (hR x hx) (sub_lt_sub_left hxy _))
    refine ⟨b, a, γ, -1, by norm_num, ?_⟩
    simp only [neg_one_mul]
    refine sun_axis_arcs (g := fun x => -g x) hs he hg.neg (fun x => congrArg Neg.neg (hp x))
      haxis' hanti' (by rw [integral_neg, hmean, neg_zero])
      (by simpa only [Real.sq_sqrt hq.le, neg_sq] using hcut)
      hba ha (by linarith only [hab]) ht ?_ ?_
    · rw [hflip b, hr, neg_neg]
    · rw [hflip (Real.pi-a), sub_sub_cancel, hl]
end SteklovOdd

namespace SteklovOdd
open Set
def SunReflectionOrder (F : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ,
    (∀ x ∈ Ioo (0:ℝ) Real.pi, F (x+θ) < F (-x+θ)) ∨
    (∀ x ∈ Ioo (0:ℝ) Real.pi, F (x+θ) = F (-x+θ)) ∨
    (∀ x ∈ Ioo (0:ℝ) Real.pi, F (-x+θ) < F (x+θ))
private theorem sun_reflection_extend {F : ℝ → ℝ} (hp : Function.Periodic F (2*Real.pi))
    {β : ℝ} (he : ∀ x ∈ Ioo (0:ℝ) Real.pi, F (x+β) = F (-x+β))
    (x : ℝ) : F (-x+β) = F (x+β) := by
  let G (t : ℝ) := F (-t+β) - F (t+β)
  have hG : Function.Periodic G (2*Real.pi) := by
    intro t
    unfold G
    rw [show -(t+2*Real.pi)+β = (-t+β)-2*Real.pi by ring,
      show t+2*Real.pi+β = (t+β)+2*Real.pi by ring, hp.sub_eq, hp (t+β)]
  let t := toIcoMod Real.two_pi_pos (-Real.pi) x
  have ht : t ∈ Ico (-Real.pi) Real.pi := by
    simpa only [show -Real.pi+2*Real.pi = Real.pi by ring] using
      toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) x
  have h : G x = G t := by
    simpa only [toIcoMod_add_toIcoDiv_zsmul] using
      hG.zsmul (toIcoDiv Real.two_pi_pos (-Real.pi) x) (toIcoMod Real.two_pi_pos (-Real.pi) x)
  apply sub_eq_zero.mp
  change G x = 0
  rw [h]
  change F (-t+β) - F (t+β) = 0
  apply sub_eq_zero.mpr
  rcases ht.1.eq_or_lt with h₀ | h₀
  · rw [← h₀, neg_neg, show Real.pi+β = (-Real.pi+β)+2*Real.pi by ring, hp _]
  rcases lt_trichotomy t 0 with hn | hz | hp'
  · simpa only [neg_neg] using he (-t) ⟨by linarith, by linarith⟩
  · rw [hz, neg_zero]
  · exact (he t ⟨hp', ht.2⟩).symm
private theorem sun_small_period_constant {F : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ r ∈ Ioo (0:ℝ) d, Function.Periodic F r) (a b : ℝ) : F a = F b := by
  have same (u v : ℝ) (huv : u < v) : F u = F v := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((v-u)/d)
    have hn' : 0 < (n : ℝ) := (div_pos (sub_pos.mpr huv) hd).trans hn
    have hr : (v-u)/(n:ℝ) ∈ Ioo (0:ℝ) d :=
      ⟨div_pos (sub_pos.mpr huv) hn', (div_lt_iff₀ hn').mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hn)⟩
    have H := (h _ hr).nat_mul n u
    rw [mul_div_cancel₀ _ hn'.ne', show u+(v-u) = v by ring] at H
    exact H.symm
  rcases lt_trichotomy a b with hab | hab | hab
  · exact same a b hab
  · rw [hab]
  · exact (same b a hab).symm
private theorem sun_no_flat {F : ℝ → ℝ} (hp : Function.Periodic F (2*Real.pi))
    (hne : ∃ x y, F x ≠ F y) (ho : SunReflectionOrder F)
    {l r : ℝ} (hlr : l < r) (hw : r-l ≤ Real.pi)
    (hf : ∀ t ∈ Icc l r, F t = F l) : False := by
  have mirror (t : ℝ) (ht : t ∈ Ioc l r) (z : ℝ) : F (l+t-z) = F z := by
    let θ := (l+t)/2
    let u := (t-l)/2
    have hu : u ∈ Ioo (0:ℝ) Real.pi :=
      ⟨by unfold u; linarith only [ht.1], by unfold u; linarith only [ht.2, hw, Real.pi_pos]⟩
    have he : F (u+θ) = F (-u+θ) := by
      rw [show u+θ = t by unfold u θ; ring, show -u+θ = l by unfold u θ; ring]
      exact hf t ⟨ht.1.le, ht.2⟩
    rcases ho θ with h | h | h
    · exact False.elim ((h u hu).ne he)
    · have H := sun_reflection_extend hp h (z-θ)
      rw [show -(z-θ)+θ = l+t-z by unfold θ; ring, sub_add_cancel] at H
      exact H
    · exact False.elim ((h u hu).ne he.symm)
  obtain ⟨a,b,hab⟩ := hne
  apply hab
  apply sun_small_period_constant (sub_pos.mpr hlr)
  intro w hw' z
  rw [show z+w = l+r-(l+(r-w)-z) by ring, mirror r ⟨hlr, le_rfl⟩,
    mirror (r-w) ⟨by linarith only [hw'.2], by linarith only [hw'.1]⟩]
theorem sun_axis_of_order {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F (2*Real.pi)) (hne : ∃ x y, F x ≠ F y)
    (ho : SunReflectionOrder F) :
    ∃ β : ℝ, (∀ x, F (-x+β) = F (x+β)) ∧
      StrictAntiOn (fun x => F (x+β)) (Icc (0:ℝ) Real.pi) := by
  obtain ⟨β, _, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hc.continuousOn
  have peak (x : ℝ) : F x ≤ F β := by
    have he : F x = F (toIcoMod Real.two_pi_pos 0 x) := by
      simpa only [toIcoMod_add_toIcoDiv_zsmul] using
        hp.zsmul (toIcoDiv Real.two_pi_pos 0 x) (toIcoMod Real.two_pi_pos 0 x)
    have ht : toIcoMod Real.two_pi_pos 0 x ∈ Ico (0:ℝ) (2*Real.pi) := by
      simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 x
    rw [he]
    exact hm (Ico_subset_Icc_self ht)
  have side (t : ℝ) (ht : t ∈ Ioo (0:ℝ) Real.pi) (x : ℝ)
      (hx : x ∈ Ioo (0:ℝ) Real.pi) :
      F (x+(β+t)) ≤ F (-x+(β+t)) ∧ F (-x+(β-t)) ≤ F (x+(β-t)) := by
    constructor
    · rcases ho (β+t) with h | h | h
      · exact (h x hx).le
      · exact (h x hx).le
      · have hb := h t ht
        rw [show -t+(β+t) = β by ring] at hb
        exact False.elim (hb.not_ge (peak _))
    · rcases ho (β-t) with h | h | h
      · have hb := h t ht
        rw [show t+(β-t) = β by ring] at hb
        exact False.elim (hb.not_ge (peak _))
      · exact (h x hx).ge
      · exact (h x hx).le
  refine ⟨β, sun_reflection_extend hp ?_, ?_⟩
  · intro x hx
    have H₁ : IsClosed {t : ℝ | F (x+(β+t)) ≤ F (-x+(β+t))} :=
      isClosed_le (hc.comp (continuous_const.add (continuous_const.add continuous_id)))
        (hc.comp (continuous_const.add (continuous_const.add continuous_id)))
    have H₂ : IsClosed {t : ℝ | F (-x+(β-t)) ≤ F (x+(β-t))} :=
      isClosed_le (hc.comp (continuous_const.add (continuous_const.sub continuous_id)))
        (hc.comp (continuous_const.add (continuous_const.sub continuous_id)))
    have hs : Ioo (0:ℝ) Real.pi ⊆ {t : ℝ | F (x+(β+t)) ≤ F (-x+(β+t))} ∩
        {t : ℝ | F (-x+(β-t)) ≤ F (x+(β-t))} := fun t ht => side t ht x hx
    have hzero : (0:ℝ) ∈ closure (Ioo (0:ℝ) Real.pi) := by
      rw [closure_Ioo Real.pi_pos.ne]
      exact ⟨le_rfl, Real.pi_pos.le⟩
    have h := closure_minimal hs (H₁.inter H₂) hzero
    simp only [mem_inter_iff, mem_ofPred_eq, add_zero, sub_zero] at h
    exact le_antisymm h.1 h.2
  · have anti (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ Real.pi) (hxy : x ≤ y) :
        F (y+β) ≤ F (x+β) := by
      rcases hxy.eq_or_lt with h | h
      · rw [h]
      have h' := (side ((x+y)/2) ⟨by linarith, by linarith⟩
        ((y-x)/2) ⟨by linarith, by linarith [Real.pi_pos]⟩).1
      rwa [show (y-x)/2+(β+(x+y)/2) = y+β by ring,
        show -((y-x)/2)+(β+(x+y)/2) = x+β by ring] at h'
    intro x hx y hy hxy
    refine lt_of_le_of_ne (anti x y hx.1 hy.2 hxy.le) ?_
    intro he
    apply sun_no_flat hp hne ho (show x+β < y+β by linarith only [hxy])
      (by linarith only [hx.1, hy.2])
    intro t ht
    have h₁ := anti x (t-β) hx.1 (by linarith only [ht.2, hy.2]) (by linarith only [ht.1])
    have h₂ := anti (t-β) y (by linarith only [ht.1, hx.1]) hy.2 (by linarith only [ht.2])
    rw [sub_add_cancel] at h₁ h₂
    exact le_antisymm h₁ (he.ge.trans h₂)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
noncomputable def sunKrad (r t : ℝ) : ℝ := -Real.log (sunAbelRadius r t)
theorem sunKrad_hasSum {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    HasSum (fun i : ℕ => r^(i+1) / ((i+1:ℕ):ℝ) * Real.cos (((i+1:ℕ):ℝ)*t))
      (sunKrad r t) := sunAbel_cos hr t
theorem sunK_periodic : Function.Periodic sunK (2*Real.pi) := by
  intro t
  unfold sunK
  rw [show (t+2*Real.pi)/2=t/2+Real.pi by ring, Real.sin_add_pi, abs_neg]
theorem sunKrad_cont {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Continuous (sunKrad r) := by
  have hc : Continuous (sunAbelRadius r) := by unfold sunAbelRadius; fun_prop
  exact (hc.log (fun t => (sunAbelRadius_pos hr t).ne')).neg
theorem sunKrad_periodic {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    Function.Periodic (sunKrad r) (2*Real.pi) := by
  intro t
  have hh : sunAbelRadius r (t+2*Real.pi) = sunAbelRadius r t := by
    apply (sq_eq_sq₀ (sunAbelRadius_pos hr _).le (sunAbelRadius_pos hr _).le).mp
    rw [sunAbelRadius_sq hr.1.le, sunAbelRadius_sq hr.1.le, Real.cos_add_two_pi]
  unfold sunKrad
  rw [hh]
theorem sunK_row_memLp (x : ℝ) :
    MemLp (fun y => sunK (x-y)) 2 (volume.restrict (Ico 0 (2*Real.pi))) := by
  have hp : Function.Periodic (fun t => sunK t ^ 2) (2*Real.pi) := by
    intro t
    simp only [sunK_periodic t]
  have hi : IntervalIntegrable (fun t => sunK t ^ 2) volume (-Real.pi) (-Real.pi+2*Real.pi) := by
    rw [show -Real.pi+2*Real.pi=Real.pi by ring]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
      (sunK_sq_Icc Real.pi_pos.le (by linarith [Real.pi_pos]))
  have h := (hp.intervalIntegrable Real.two_pi_pos.ne' hi x (x-2*Real.pi)).comp_sub_left x
  rw [sub_self, sub_sub_cancel] at h
  have hm : Measurable (fun y => sunK (x-y)) :=
    sunK_measurable.comp (measurable_const.sub measurable_id)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  rw [restrict_Ico_eq_restrict_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp h
private theorem sunKrad_est {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    1-r ≤ sunAbelRadius r t ∧ sunAbelRadius r t ≤ 2 := by
  have ha := sunAbelRadius_pos hr t
  have hh := sunAbelRadius_sq hr.1.le t
  constructor
  · apply (sq_le_sq₀ (sub_nonneg.mpr hr.2.le) ha.le).mp
    nlinarith only [hh, mul_le_mul_of_nonneg_left (Real.cos_le_one t) hr.1.le]
  · apply (sq_le_sq₀ ha.le zero_le_two).mp
    nlinarith only [hh, mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hr.1.le,
      mul_nonneg (sub_nonneg.mpr hr.2.le) (show (0:ℝ) ≤ 3+r by linarith [hr.1])]
private theorem sunKrad_bound {r t : ℝ} (hr : r ∈ Ioo (1/2:ℝ) 1)
    (ht : 0 < sunAbelRadius 1 t) :
    (sunKrad r t - sunK t)^2 ≤ 2*((Real.log 2)^2 + (sunK t)^2) := by
  have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have ha := sunAbelRadius_pos hr' t
  have he : sunAbelRadius r t ^ 2 = (1-r)^2 + r * sunAbelRadius 1 t ^ 2 := by
    rw [sunAbelRadius_sq hr'.1.le, sunAbelRadius_sq zero_le_one]
    ring
  have hle : sunAbelRadius 1 t ≤ 2*sunAbelRadius r t := by
    apply (sq_le_sq₀ ht.le (by positivity)).mp
    nlinarith only [he, sq_nonneg (1-r), mul_nonneg (sub_nonneg.mpr hr.1.le)
      (sq_nonneg (sunAbelRadius 1 t)), sq_nonneg (sunAbelRadius 1 t)]
  have hl := Real.log_le_log ht hle
  rw [Real.log_mul two_ne_zero ha.ne'] at hl
  have hu := Real.log_le_log ha (sunKrad_est hr' t).2
  have hb : sunK t = -Real.log (sunAbelRadius 1 t) := by rw [sunAbelRadius_one, sunK]
  have hw : |sunKrad r t - sunK t| ≤ Real.log 2 + |sunK t| := by
    unfold sunKrad
    exact abs_le.mpr ⟨by linarith [le_abs_self (sunK t)], by linarith [abs_nonneg (sunK t)]⟩
  have hv := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at hv
  nlinarith only [hv, sq_nonneg (Real.log 2 - |sunK t|), sq_abs (sunK t)]
private theorem sunKrad_off :
    ∀ᵐ t ∂volume.restrict (Ioo (-Real.pi) Real.pi), 0 < sunAbelRadius 1 t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 0)] with t ht ht'
  rw [sunAbelRadius_one]
  refine mul_pos zero_lt_two ?_
  rcases lt_or_gt_of_ne ht' with h|h
  · rw [← abs_neg, ← Real.sin_neg]
    exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1])).ne'
  · exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])).ne'
theorem sunKrad_L2 :
    Tendsto (fun r => ∫ t in Ioo (-Real.pi) Real.pi, (sunKrad r t - sunK t)^2)
      (𝓝[<] (1:ℝ)) (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (1/2:ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hi : Integrable (fun t => sunK t ^ 2) μ :=
    (sunK_sq_Icc Real.pi_pos.le (by linarith [Real.pi_pos])).mono_set Ioo_subset_Icc_self
  have hd : Integrable (fun t => 2*((Real.log 2)^2 + (sunK t)^2)) μ :=
    ((integrable_const _).add hi).const_mul _
  have hh : (∫ _ : ℝ, (0:ℝ) ∂μ) = 0 := by simp
  rw [← hh]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hd ?_
  · filter_upwards [he] with r hr
    have hm := (sunKrad_cont (r := r) ⟨by linarith [hr.1], hr.2⟩).measurable
    exact ((continuous_pow 2).measurable.comp (hm.sub sunK_measurable)).aestronglyMeasurable
  · filter_upwards [he] with r hr
    filter_upwards [sunKrad_off] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sunKrad_bound hr ht
  · filter_upwards [sunKrad_off] with t ht
    have hc : Continuous (fun r => sunAbelRadius r t) := by unfold sunAbelRadius; fun_prop
    have hl : Tendsto (fun r => sunKrad r t) (𝓝[<] (1:ℝ)) (𝓝 (sunK t)) := by
      have h := (((hc.tendsto 1).log ht.ne').neg).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rw [sunAbelRadius_one] at h
      exact h
    simpa only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)] using ((hl.sub_const (sunK t)).pow 2)
theorem sunKrad_uniform {E : Set ℝ} {w : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (hw : MemLp w 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    TendstoUniformly (fun r x => ∫ y in E, sunKrad r (x-y) * w y)
      (fun x => ∫ y in E, sunK (x-y) * w y) (𝓝[<] (1:ℝ)) := by
  let B := Real.sqrt (∫ y in Ico (0:ℝ) (2*Real.pi), w y ^ 2)
  have he := ((Real.continuous_sqrt.tendsto 0).comp sunKrad_L2).mul_const B
  rw [Real.sqrt_zero, zero_mul] at he
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num), he.eventually (gt_mem_nhds hε)]
    with r hr hεr
  intro x
  have hc : Continuous (fun y => sunKrad r (x-y)) :=
    (sunKrad_cont hr).comp (continuous_const.sub continuous_id)
  have hm : MemLp (fun y => sunKrad r (x-y)) 2 (volume.restrict (Ico 0 (2*Real.pi))) := by
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mp
      ((hc.pow 2).intervalIntegrable _ _)
  have h₁ : IntegrableOn (fun y => sunKrad r (x-y) * w y) (Ico 0 (2*Real.pi)) :=
    hm.integrable_mul hw
  have h₂ : IntegrableOn (fun y => sunK (x-y) * w y) (Ico 0 (2*Real.pi)) :=
    (sunK_row_memLp x).integrable_mul hw
  let F (t : ℝ) := (sunKrad r t - sunK t) ^ 2
  have hp : Function.Periodic F (2*Real.pi) := by
    intro t
    unfold F
    rw [sunK_periodic t, sunKrad_periodic hr t]
  have htr : (∫ y in Ico (0:ℝ) (2*Real.pi), F (x-y)) = ∫ y in Ioo (-Real.pi) Real.pi, F y := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_comp_sub_left F, sub_zero, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    simpa only [sub_add_cancel, show -Real.pi+2*Real.pi = Real.pi by ring] using
      hp.intervalIntegral_add_eq (x-2*Real.pi) (-Real.pi)
  rw [dist_comm, Real.dist_eq, ← integral_sub (h₁.mono_set hs) (h₂.mono_set hs)]
  simp_rw [← sub_mul]
  have hb := sun_moment_pair_le (hm.sub (sunK_row_memLp x)) hw hs
  change _ ≤ Real.sqrt (∫ y in Ico (0:ℝ) (2*Real.pi), F (x-y)) * B at hb
  rw [htr] at hb
  exact lt_of_le_of_lt hb hεr
theorem sunKrad_integral_tendsto {E : Set ℝ} {w : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (hw : MemLp w 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) (x : ℝ) :
    Tendsto (fun r => ∫ y in E, sunKrad r (x-y) * w y) (𝓝[<] (1:ℝ))
      (𝓝 (∫ y in E, sunK (x-y) * w y)) :=
  (sunKrad_uniform hs hw).tendsto_at x
theorem sunK_integral_continuous {E : Set ℝ} {w : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (hw : MemLp w 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    Continuous (fun x => ∫ y in E, sunK (x-y) * w y) := by
  refine (sunKrad_uniform hs hw).continuous (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  let C := |Real.log (1-r)| + |Real.log 2|
  have hw' : IntegrableOn w (Ico 0 (2*Real.pi)) := hw.integrable one_le_two
  have hi := Integrable.const_mul (Integrable.abs (hw'.mono_set hs)) C
  have hc := sunKrad_cont hr
  refine continuous_iff_continuousAt.mpr ?_
  intro x
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · refine Eventually.of_forall fun t => ?_
    have ht : Continuous (fun y => sunKrad r (t-y)) := hc.comp (continuous_const.sub continuous_id)
    exact ht.aestronglyMeasurable.mul (hw'.mono_set hs).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
    have hl := Real.log_le_log (sub_pos.mpr hr.2) (sunKrad_est hr (t-y)).1
    have hu := Real.log_le_log (sunAbelRadius_pos hr _) (sunKrad_est hr (t-y)).2
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold sunKrad C
    rw [abs_neg]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log (1-r)), abs_nonneg (Real.log 2)],
      by linarith [le_abs_self (Real.log 2), abs_nonneg (Real.log (1-r))]⟩
  · refine Eventually.of_forall fun y => ?_
    have h : Continuous (fun t => sunKrad r (t-y) * w y) :=
      (hc.comp (continuous_id.sub continuous_const)).mul continuous_const
    exact h.tendsto x
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private noncomputable def sunPotentialGap (p : TrigPoly) (r : ℝ) : TrigPoly :=
  (Finsupp.onFinset p.1.support (fun n => (1-r^n) * p.1 n)
    (fun n hn => Finsupp.mem_support_iff.mpr (fun h => hn (by rw [h, mul_zero]))),
   Finsupp.onFinset p.2.support (fun i => (1-r^(i+1)) * p.2 i)
    (fun i hi => Finsupp.mem_support_iff.mpr (fun h => hi (by rw [h, mul_zero]))))
private theorem sunPotentialGap_cos (p : TrigPoly) (r : ℝ) (n : ℕ) :
    (sunPotentialGap p r).1 n = (1-r^n) * p.1 n := by
  simp only [sunPotentialGap, Finsupp.onFinset_apply]
private theorem sunPotentialGap_sin (p : TrigPoly) (r : ℝ) (n : ℕ) :
    sineCoeff (sunPotentialGap p r) n = (1-r^n) * sineCoeff p n := by
  cases n <;> simp [sunPotentialGap, sineCoeff, Finsupp.onFinset_apply]
private theorem sunPotentialGap_support (p : TrigPoly) (r : ℝ) :
    angularSupport (sunPotentialGap p r) ⊆ angularSupport p := by
  intro n hn
  rcases Finset.mem_union.mp hn with hc | hs
  · apply Finset.mem_union_left
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact (Finsupp.mem_support_iff.mp hc) (by rw [sunPotentialGap_cos, hz, mul_zero])
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem Nat.succ ?_)
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact (Finsupp.mem_support_iff.mp hi) (by
      simp only [sunPotentialGap, Finsupp.onFinset_apply, hz, mul_zero])
private theorem sunPotentialGap_factor {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (1-r^n)^2 ≤ (1-r) * (n : ℝ) := by
  have ha := sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le (n := n))
  have hb : 1-r^n ≤ 1 := sub_le_self _ (pow_nonneg hr.1.le _)
  rw [pow_two]
  refine (mul_le_of_le_one_right ha hb).trans ?_
  clear ha hb
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr hr.2.le)
      (pow_le_one₀ hr.1.le hr.2.le (n := k))
    linarith only [ih, hu]
noncomputable def sunPotentialSmooth (p : TrigPoly) (r x : ℝ) : ℝ :=
  (trigEval p x - p.1 0) -
    (trigEval (sunPotentialGap p r) x - (sunPotentialGap p r).1 0)
theorem sunPotentialSmooth_continuous (p : TrigPoly) (r : ℝ) :
    Continuous (sunPotentialSmooth p r) :=
  ((analyticOnNhd_trigEval p).continuous.sub continuous_const).sub
    ((analyticOnNhd_trigEval (sunPotentialGap p r)).continuous.sub continuous_const)
theorem sunPotentialSmooth_error (p : TrigPoly) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval p x - p.1 0) - sunPotentialSmooth p r x)^2) ≤
      2 * (1-r) * dirichletEnergy p := by
  have ht := wx_trace_bound (sunPotentialGap p r)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at ht
  simp only [sunPotentialSmooth, sub_sub_cancel]
  refine ht.trans ?_
  rw [wx_energy, show 2 * (1-r) *
      (Real.pi * ∑ n ∈ angularSupport p, (n : ℝ) * wxMode p n) =
      2 * Real.pi * ((1-r) * ∑ n ∈ angularSupport p, (n : ℝ) * wxMode p n) by ring]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have hs : (angularSupport (sunPotentialGap p r)).erase 0 ⊆ angularSupport p :=
    Finset.Subset.trans (Finset.erase_subset _ _) (sunPotentialGap_support p r)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => wxMode_nonneg (sunPotentialGap p r) n)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro n _
  have he : wxMode (sunPotentialGap p r) n = (1-r^n)^2 * wxMode p n := by
    simp only [wxMode, sunPotentialGap_cos, sunPotentialGap_sin]
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sunPotentialGap_factor hr n) (wxMode_nonneg p n)
private theorem sunPotential_radial_sum (p : TrigPoly) (x : ℝ) :
    HasSum (fun i : ℕ => radialCoeff p x (i+1)) (trigEval p x - p.1 0) := by
  have hs : HasSum (radialCoeff p x) (trigEval p x) := by
    rw [← polarTrace_one]
    simp only [polarTrace, one_pow, one_mul]
    refine hasSum_sum_of_ne_finset_zero ?_
    intro n hn
    obtain ⟨hc, ht⟩ := wx_coeff_zero p n hn
    simp [radialCoeff, hc, ht]
  have hz : radialCoeff p x 0 = p.1 0 := by simp [radialCoeff]
  simpa only [Finset.sum_range_one, hz] using (hasSum_nat_add_iff' 1).mpr hs
theorem sunPotentialSmooth_sum (p : TrigPoly) (r x : ℝ) :
    HasSum (fun i : ℕ => r^(i+1) * radialCoeff p x (i+1)) (sunPotentialSmooth p r x) := by
  refine ((sunPotential_radial_sum p x).sub
    (sunPotential_radial_sum (sunPotentialGap p r) x)).congr_fun ?_
  intro i
  simp only [radialCoeff, sunPotentialGap_cos, sunPotentialGap_sin]
  ring
theorem sunPotentialSmooth_tendsto {p : ℕ → TrigPoly} {σ r : ℝ} (x : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hp : Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 σ))
    {g : ℕ → ℝ} {L : ℝ}
    (ht : ∀ i : ℕ, Tendsto (fun j => r^(i+1) * radialCoeff (p j) x (i+1))
      atTop (𝓝 (g i)))
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop (𝓝 L)) :
    Tendsto (fun j => sunPotentialSmooth (p j) r x) atTop (𝓝 L) := by
  let M := Real.sqrt ((σ+1) / Real.pi)
  let a (j i : ℕ) := r^(i+1) * radialCoeff (p j) x (i+1)
  have hsum : Summable (fun i : ℕ => r^i * M) :=
    (hasSum_geometric_of_lt_one hr.1.le hr.2).summable.mul_right M
  have hb : ∀ᶠ j in atTop, ∀ i, ‖a j i‖ ≤ r^i * M := by
    filter_upwards [hp.eventually (eventually_lt_nhds (lt_add_one σ))] with j hj
    intro i
    have hu : |radialCoeff (p j) x (i+1)| ≤ M := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      refine (le_add_of_nonneg_right (sq_nonneg (tangentialCoeff (p j) x (i+1)))).trans ?_
      rw [wx_rotate_sq]
      exact (wxMode_le (p j) (Nat.succ_pos i)).trans
        (div_le_div_of_nonneg_right hj.le Real.pi_pos.le)
    unfold a
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _), pow_succ]
    exact mul_le_mul (mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le)
      hu (abs_nonneg _) (pow_nonneg hr.1.le _)
  have hg : Summable g := hsum.of_norm_bounded fun i =>
    le_of_tendsto (ht i).norm (hb.mono fun _ hj => hj i)
  have he : (∑' i, g i) = L := tendsto_nhds_unique hg.hasSum.tendsto_sum_nat hs
  have hu := tendsto_tsum_of_dominated_convergence (f := a) (g := g) hsum ht hb
  rw [he] at hu
  exact hu.congr' (Eventually.of_forall fun j => (sunPotentialSmooth_sum (p j) r x).tsum_eq)
private noncomputable def sunPotentialTest (x : ℝ) (i : ℕ) : TrigPoly :=
  (Finsupp.single (i+1) (Real.cos (((i+1 : ℕ) : ℝ) * x)),
    Finsupp.single i (Real.sin (((i+1 : ℕ) : ℝ) * x)))
private theorem sunPotentialTest_eval (x y : ℝ) (i : ℕ) :
    trigEval (sunPotentialTest x i) y = Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) := by
  rw [mul_sub, Real.cos_sub]
  simp [trigEval, sunPotentialTest]
private theorem sunPotentialTest_energy (p : TrigPoly) (x : ℝ) (i : ℕ) :
    energyPair p (sunPotentialTest x i) =
      Real.pi * (((i+1 : ℕ) : ℝ) * radialCoeff p x (i+1)) := by
  simp [energyPair, sunPotentialTest, radialCoeff, sineCoeff]
  ring
theorem sunPotential_mode_limit {E : Set ℝ} {m : ℝ} {p : ℕ → TrigPoly}
    {f : ℝ → ℝ} (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (hf : IntegrableOn f E)
    (he : ∀ q : TrigPoly, Tendsto (fun j => energyPair (p j) q) atTop (𝓝 (steklovEig 1 E *
      ((∫ y in E, f y * trigEval q y) - (∫ y in E, f y) * (∫ y in E, trigEval q y) / m))))
    (r x : ℝ) (i : ℕ) :
    Tendsto (fun j => r^(i+1) * radialCoeff (p j) x (i+1)) atTop
      (𝓝 ((steklovEig 1 E / Real.pi) * ∫ y in E, r^(i+1) / ((i+1 : ℕ) : ℝ) *
        Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * (f y - (∫ t in E, f t) / m))) := by
  let q := sunPotentialTest x i
  let c := (∫ t in E, f t) / m
  have hc := (analyticOnNhd_trigEval q).continuous
  have hq : IntegrableOn (trigEval q) E := hc.integrableOn_Icc.mono_set
    (hs.trans Ico_subset_Icc_self)
  have hi : IntegrableOn (fun y => f y * trigEval q y) E :=
    Integrable.mul_bdd (c := 1) hf hc.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, show trigEval q y = _ from sunPotentialTest_eval x y i]
        exact Real.abs_cos_le_one _)
  let a := r^(i+1) / ((i+1 : ℕ) : ℝ)
  have heq (y : ℝ) :
      a * Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * (f y - c) =
      a * (f y * trigEval q y - c * trigEval q y) := by
    unfold q
    rw [sunPotentialTest_eval]
    ring
  change Tendsto _ _ (𝓝 ((steklovEig 1 E / Real.pi) * ∫ y in E,
    a * Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * (f y - c)))
  simp only [heq]
  rw [integral_const_mul, integral_sub hi (hq.const_mul c), integral_const_mul]
  have hl := ((he q).div_const Real.pi).const_mul a
  have heq' : a * (steklovEig 1 E * ((∫ y in E, f y * trigEval q y) -
      (∫ y in E, f y) * (∫ y in E, trigEval q y) / m) / Real.pi) =
      steklovEig 1 E / Real.pi * (a * ((∫ y in E, f y * trigEval q y) -
        c * (∫ y in E, trigEval q y))) := by
    unfold c
    ring
  rw [heq'] at hl
  refine hl.congr' (Eventually.of_forall fun j => ?_)
  unfold a q
  rw [sunPotentialTest_energy]
  have hn : 0 < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  have hπ := Real.pi_pos
  field_simp
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
def SunReflectionSign (p : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ,
    (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 ≤ p (y+θ) - p (-y+θ)) ∨
    (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), p (y+θ) - p (-y+θ) ≤ 0)
private theorem sun_reflect_weight {x : ℝ} (hx : x ∈ Ioo (0:ℝ) Real.pi) :
    ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 < sunD x y := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
    ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
  exact sunD_pos hx.1 hx.2 hy.1 hy.2 hne.symm
theorem sun_order_of_difference {F : ℝ → ℝ} {Δ : ℝ → ℝ → ℝ} {k : ℝ}
    (hk : 0 < k)
    (hs : ∀ θ : ℝ, (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 ≤ Δ θ y) ∨
      (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), Δ θ y ≤ 0))
    (hr : ∀ θ : ℝ, ∀ x ∈ Ioo (0:ℝ) Real.pi,
      IntegrableOn (fun y => sunD x y * Δ θ y) (Ioo (0:ℝ) Real.pi) ∧
      k * (F (x+θ) - F (-x+θ)) = ∫ y in Ioo (0:ℝ) Real.pi, sunD x y * Δ θ y) :
    SunReflectionOrder F := by
  intro θ
  let c := Real.pi / 2
  have hc : c ∈ Ioo (0:ℝ) Real.pi := ⟨Real.pi_div_two_pos, by unfold c; linarith [Real.pi_pos]⟩
  let g (x : ℝ) := k * (F (x+θ) - F (-x+θ))
  have orient (x : ℝ) (hx : x ∈ Ioo (0:ℝ) Real.pi) :
      (0 < g c ∧ 0 < g x) ∨ (g c = 0 ∧ g x = 0) ∨ (g c < 0 ∧ g x < 0) := by
    unfold g
    rw [(hr θ c hc).2, (hr θ x hx).2]
    rcases sunPolar_orientation (Δ := Δ θ) (w := sunD c) (v := sunD x)
        (hs θ) (sun_reflect_weight hc) (sun_reflect_weight hx)
        (hr θ c hc).1 (hr θ x hx).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr h)
  rcases lt_trichotomy (g c) 0 with hn | hz | hp
  · left
    intro x hx
    have H : g x < 0 := by
      rcases orient x hx with h | h | h
      · exact False.elim (hn.not_ge h.1.le)
      · exact False.elim (hn.ne h.1)
      · exact h.2
    exact lt_of_not_ge fun h => H.not_ge (mul_nonneg hk.le (sub_nonneg.mpr h))
  · right; left
    intro x hx
    have H : g x = 0 := by
      rcases orient x hx with h | h | h
      · exact False.elim (h.1.ne' hz)
      · exact h.2
      · exact False.elim (h.1.ne hz)
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hk.ne')
  · right; right
    intro x hx
    have H : 0 < g x := by
      rcases orient x hx with h | h | h
      · exact h.2
      · exact False.elim (hp.ne' h.1)
      · exact False.elim (hp.not_ge h.1.le)
    exact sub_pos.mp (pos_of_mul_pos_right H hk.le)
theorem sun_reflect_pair_period {w : ℝ → ℝ} (hp : Function.Periodic w (2*Real.pi))
    (hi : IntegrableOn w (Ico (0:ℝ) (2*Real.pi))) (θ : ℝ) :
    IntegrableOn (fun y => w (y+θ) + w (-y+θ)) (Ioo (0:ℝ) Real.pi) ∧
    (∫ y in Ico (0:ℝ) (2*Real.pi), w y) =
      ∫ y in Ioo (0:ℝ) Real.pi, w (y+θ) + w (-y+θ) := by
  let f (y : ℝ) := w (y+θ)
  have hf (a b : ℝ) : IntervalIntegrable f volume a b := by
    have hw := hp.intervalIntegrable₀ Real.two_pi_pos.ne'
      ((intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mpr hi)
      (a+θ) (b+θ)
    simpa only [add_sub_cancel_right] using hw.comp_add_right θ
  have hn : IntervalIntegrable (fun y => f (-y)) volume 0 Real.pi := by
    simpa only [zero_sub, neg_neg, neg_zero] using (hf 0 (-Real.pi)).comp_sub_left 0
  have ht : (∫ y in Ico (0:ℝ) (2*Real.pi), w y) = ∫ y in -Real.pi..Real.pi, f y := by
    unfold f
    rw [intervalIntegral.integral_comp_add_right w,
      show Real.pi+θ = -Real.pi+θ + 2*Real.pi by ring,
      hp.intervalIntegral_add_eq (-Real.pi+θ) 0, zero_add,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
    ((hf 0 Real.pi).add hn), ?_⟩
  rw [ht, ← intervalIntegral.integral_add_adjacent_intervals (hf (-Real.pi) 0) (hf 0 Real.pi)]
  change _ = ∫ y in Ioo (0:ℝ) Real.pi, f y + f (-y)
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_add (hf 0 Real.pi) hn, intervalIntegral.integral_comp_neg f,
    neg_zero, add_comm]
theorem sunK_periodic_reflect : Function.Periodic sunK (2*Real.pi) := by
  intro t
  unfold sunK
  rw [show (t+2*Real.pi)/2 = t/2+Real.pi by ring, Real.sin_add_pi, abs_neg]
theorem sun_reflect_log_difference {p F : ℝ → ℝ} {k c : ℝ}
    (hp : Function.Periodic p (2*Real.pi))
    (hi : ∀ t, IntegrableOn (fun y => sunK (t-y) * p y) (Ico (0:ℝ) (2*Real.pi)))
    (he : ∀ t, k * F t = c + ∫ y in Ico (0:ℝ) (2*Real.pi), sunK (t-y) * p y)
    (θ : ℝ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) Real.pi) :
    IntegrableOn (fun y => sunD x y * (p (y+θ) - p (-y+θ))) (Ioo (0:ℝ) Real.pi) ∧
    k * (F (x+θ) - F (-x+θ)) =
      ∫ y in Ioo (0:ℝ) Real.pi, sunD x y * (p (y+θ) - p (-y+θ)) := by
  let w (y : ℝ) := sunK ((x+θ)-y) * p y - sunK ((-x+θ)-y) * p y
  have hw : Function.Periodic w (2*Real.pi) := by
    intro y
    unfold w
    rw [show x+θ-(y+2*Real.pi) = x+θ-y-2*Real.pi by ring,
      show -x+θ-(y+2*Real.pi) = -x+θ-y-2*Real.pi by ring,
      sunK_periodic_reflect.sub_eq, sunK_periodic_reflect.sub_eq, hp y]
  have hiw : IntegrableOn w (Ico (0:ℝ) (2*Real.pi)) := (hi (x+θ)).sub (hi (-x+θ))
  obtain ⟨hi', he'⟩ := sun_reflect_pair_period hw hiw θ
  have ha : (fun y => w (y+θ) + w (-y+θ)) =ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)]
      (fun y => sunD x y * (p (y+θ) - p (-y+θ))) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
      ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
    unfold w
    rw [show x+θ-(y+θ) = x-y by ring, show -x+θ-(y+θ) = -(x+y) by ring,
      show x+θ-(-y+θ) = x+y by ring, show -x+θ-(-y+θ) = -(x-y) by ring,
      sunK_neg, sunK_neg, ← sunK_sub_add hx hy hne.symm]
    ring
  refine ⟨Integrable.congr hi' ha, ?_⟩
  rw [mul_sub, he, he, ← integral_congr_ae ha, ← he']
  unfold w
  rw [integral_sub (hi (x+θ)) (hi (-x+θ))]
  ring
theorem sun_order_of_log {p F : ℝ → ℝ} {k c : ℝ} (hk : 0 < k)
    (hp : Function.Periodic p (2*Real.pi)) (hs : SunReflectionSign p)
    (hi : ∀ t, IntegrableOn (fun y => sunK (t-y) * p y) (Ico (0:ℝ) (2*Real.pi)))
    (he : ∀ t, k * F t = c + ∫ y in Ico (0:ℝ) (2*Real.pi), sunK (t-y) * p y) :
    SunReflectionOrder F :=
  sun_order_of_difference (Δ := fun θ y => p (y+θ) - p (-y+θ)) hk hs
    (sun_reflect_log_difference hp hi he)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
theorem SunAxisArcs.kernel_cont {E : Set ℝ} {a b β τ : ℝ} {g K : ℝ → ℝ}
    (h : SunAxisArcs E a b β τ g) (hc : Continuous K)
    (hp : Function.Periodic K (2*Real.pi)) (x : ℝ) :
    (∫ y in E, K (x+β-y)*g y) =
      (∫ y in (0:ℝ)..a, (K (x-y)+K (x+y))*g (y+β)) +
      (∫ y in Real.pi-b..Real.pi, (K (x-y)+K (x+y))*g (y+β)) := by
  let f (y : ℝ) := K (x+β-y)*g y
  let F (y : ℝ) := K (x-y)*g (y+β)
  let G (y : ℝ) := K (x+y)*g (y+β)
  have hf : Continuous f := (hc.comp (continuous_const.sub continuous_id)).mul h.continuous
  have hf' : Function.Periodic f (2*Real.pi) := by
    intro y
    unfold f
    rw [show x+β-(y+2*Real.pi) = x+β-y-2*Real.pi by ring, hp.sub_eq, h.periodic y]
  have hfg (y : ℝ) : f (y+β) = F y := by
    unfold f F
    rw [show x+β-(y+β) = x-y by ring]
  have hF : Continuous F :=
    (hc.comp (continuous_const.sub continuous_id)).mul (h.continuous.comp
      (continuous_id.add continuous_const))
  have hG : Continuous G :=
    (hc.comp (continuous_const.add continuous_id)).mul (h.continuous.comp
      (continuous_id.add continuous_const))
  have hneg (y : ℝ) : F (-y) = G y := by
    unfold F G
    rw [sub_neg_eq_add, h.axis]
  have href (y : ℝ) : F (2*Real.pi-y) = G y := by
    rw [← hfg, show 2*Real.pi-y+β = -y+β+2*Real.pi by ring, hf' (-y+β), hfg, hneg]
  have h₁ : (∫ y in -a..0, F y) = ∫ y in (0:ℝ)..a, G y := by
    have he := intervalIntegral.integral_comp_neg F (a := 0) (b := a)
    simp only [hneg, neg_zero] at he
    exact he.symm
  have h₂ : (∫ y in Real.pi..Real.pi+b, F y) = ∫ y in Real.pi-b..Real.pi, G y := by
    have he := intervalIntegral.integral_comp_sub_left (a := Real.pi-b) (b := Real.pi)
      F (2*Real.pi)
    simp only [href] at he
    rw [show 2*Real.pi-Real.pi = Real.pi by ring,
      show 2*Real.pi-(Real.pi-b) = Real.pi+b by ring] at he
    exact he.symm
  have he := h.moments f hf hf'
  simp only [hfg] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (-a) 0) (hF.intervalIntegrable 0 a),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (Real.pi-b) Real.pi) (hF.intervalIntegrable Real.pi (Real.pi+b)),
    h₁, h₂] at he
  simp only [add_mul]
  change (∫ y in E, f y) = (∫ y in (0:ℝ)..a, F y + G y) +
    (∫ y in Real.pi-b..Real.pi, F y + G y)
  rw [intervalIntegral.integral_add (hF.intervalIntegrable 0 a) (hG.intervalIntegrable 0 a),
    intervalIntegral.integral_add (hF.intervalIntegrable (Real.pi-b) Real.pi)
      (hG.intervalIntegrable (Real.pi-b) Real.pi), he, add_comm (∫ y in (0:ℝ)..a, G y)]
private theorem sun_axis_cont_memLp {w : ℝ → ℝ} (hw : Continuous w) :
    MemLp w 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))) :=
  (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
    ((hw.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
private theorem sun_axis_pair_integral {K w : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u)
    (hk : ∀ t : ℝ, K (-t) = K t)
    (hi : ∀ t : ℝ, IntegrableOn (fun y => K (t-y)*w y) (Ioc l u)) (x : ℝ) :
    (∫ y in l..u, (K (x-y)+K (x+y))*w y) =
      (∫ y in Ioc l u, K (x-y)*w y) + (∫ y in Ioc l u, K (-x-y)*w y) := by
  rw [intervalIntegral.integral_of_le hlu, ← integral_add (hi x) (hi (-x))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [show -x-y = -(x+y) by ring, hk, add_mul]
private theorem sun_axis_rad_neg {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    sunKrad r (-t) = sunKrad r t := by
  have he : sunAbelRadius r (-t) = sunAbelRadius r t := by
    apply (sq_eq_sq₀ (sunAbelRadius_pos hr _).le (sunAbelRadius_pos hr _).le).mp
    rw [sunAbelRadius_sq hr.1.le, sunAbelRadius_sq hr.1.le, Real.cos_neg]
  unfold sunKrad
  rw [he]
theorem sun_axis_pair_tendsto {w : ℝ → ℝ} (hw : Continuous w)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ Real.pi) (x : ℝ) :
    Tendsto (fun r => ∫ y in l..u, (sunKrad r (x-y)+sunKrad r (x+y))*w y)
      (𝓝[<] (1:ℝ)) (𝓝 (∫ y in l..u, (sunK (x-y)+sunK (x+y))*w y)) := by
  have hs : Ioc l u ⊆ Ico (0:ℝ) (2*Real.pi) := by
    intro y hy
    exact ⟨hl.trans hy.1.le, by linarith only [hy.2, hu, Real.pi_pos]⟩
  have hW := sun_axis_cont_memLp hw
  have hi (t : ℝ) : IntegrableOn (fun y => sunK (t-y)*w y) (Ioc l u) := by
    have hi' : IntegrableOn (fun y => sunK (t-y)*w y) (Ico (0:ℝ) (2*Real.pi)) :=
      (sunK_row_memLp t).integrable_mul hW
    exact hi'.mono_set hs
  rw [sun_axis_pair_integral hlu sunK_neg hi x]
  refine ((sunKrad_integral_tendsto hs hW x).add
    (sunKrad_integral_tendsto hs hW (-x))).congr' ?_
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [he] with r hr
  have hj (t : ℝ) : IntegrableOn (fun y => sunKrad r (t-y)*w y) (Ioc l u) := by
    have hc : Continuous (fun y => sunKrad r (t-y)*w y) :=
      ((sunKrad_cont hr).comp (continuous_const.sub continuous_id)).mul hw
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (sun_axis_pair_integral hlu (sun_axis_rad_neg hr) hj x).symm
theorem SunAxisArcs.kernel {E : Set ℝ} {a b β τ : ℝ} {g : ℝ → ℝ}
    (h : SunAxisArcs E a b β τ g) (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (x : ℝ) :
    (∫ y in E, sunK (x+β-y)*g y) =
      (∫ y in (0:ℝ)..a, (sunK (x-y)+sunK (x+y))*g (y+β)) +
      (∫ y in Real.pi-b..Real.pi, (sunK (x-y)+sunK (x+y))*g (y+β)) := by
  have hw : Continuous (fun y => g (y+β)) := h.continuous.comp (continuous_id.add continuous_const)
  have ha := h.width.trans_le h.order
  have h₁ := sun_axis_pair_tendsto hw (le_refl 0) ha.le
    (by linarith only [h.width, h.separated]) x
  have h₂ := sun_axis_pair_tendsto hw (l := Real.pi-b) (u := Real.pi)
    (by linarith only [ha, h.separated]) (sub_le_self _ h.width.le) le_rfl x
  apply tendsto_nhds_unique (sunKrad_integral_tendsto hs (sun_axis_cont_memLp h.continuous) (x+β))
  refine (h₁.add h₂).congr' ?_
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [he] with r hr
  exact (h.kernel_cont (sunKrad_cont hr) (sunKrad_periodic hr) x).symm
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem sunPotential_fatou {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {b : ℕ → ℝ} {B : ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hp : ∀ i x, 0 ≤ F i x)
    (hu : ∀ i, (∫ x, F i x ∂μ) ≤ b i)
    (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hb : Tendsto b atTop (𝓝 B)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have aux (c : ℝ) (hc : B < c) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ c := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually (eventually_lt_nhds hc))
    have hshift : Tendsto (fun i : ℕ => N + i) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro k
      filter_upwards [eventually_ge_atTop k] with i hi'
      omega
    exact sun_fatou_bound (F := fun i => F (N+i)) (fun i => hi (N+i))
      (fun i => Eventually.of_forall (hp (N+i)))
      (fun i => (hu (N+i)).trans (hN (N+i) (by omega)).le)
      (Eventually.of_forall fun x => (ht x).comp hshift)
  refine ⟨(aux (B+1) (lt_add_one _)).1, ?_⟩
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := exists_between h
  exact hc'.not_ge (aux c hc).2
private theorem sunPotentialSmooth_sq (p : TrigPoly) {f : ℝ → ℝ} {r : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun x => (sunPotentialSmooth p r x - f x)^2) (Ico (0 : ℝ) (2*Real.pi)) ∧
    (∫ x in Ico (0 : ℝ) (2*Real.pi), (sunPotentialSmooth p r x - f x)^2) ≤
      4 * (1-r) * dirichletEnergy p +
        2 * ∫ x in Ico (0 : ℝ) (2*Real.pi), ((trigEval p x - p.1 0) - f x)^2 := by
  let D := Ico (0 : ℝ) (2*Real.pi)
  let u := fun x => trigEval p x - p.1 0
  let v := sunPotentialSmooth p r
  have hmem {g : ℝ → ℝ} (h : Continuous g) : MemLp g 2 (volume.restrict D) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
      ((h.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hu : MemLp u 2 (volume.restrict D) :=
    hmem ((analyticOnNhd_trigEval p).continuous.sub continuous_const)
  have hv : MemLp v 2 (volume.restrict D) := hmem (sunPotentialSmooth_continuous p r)
  have hi : IntegrableOn (fun x => (v x - f x)^2) D := (hv.sub hf).integrable_sq
  have hj : IntegrableOn (fun x => 2 * (u x - v x)^2) D := (hu.sub hv).integrable_sq.const_mul 2
  have hk : IntegrableOn (fun x => 2 * (u x - f x)^2) D := (hu.sub hf).integrable_sq.const_mul 2
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x in D, 2 * (u x - v x)^2 + 2 * (u x - f x)^2 := by
      refine integral_mono hi (hj.add hk) ?_
      intro x
      change (v x - f x)^2 ≤ 2 * (u x - v x)^2 + 2 * (u x - f x)^2
      linarith only [sq_nonneg (2 * u x - v x - f x)]
    _ ≤ _ := by
      rw [integral_add hj hk, integral_const_mul, integral_const_mul]
      have hgap : (∫ x in D, (u x - v x)^2) ≤ 2 * (1-r) * dirichletEnergy p :=
        sunPotentialSmooth_error p hr
      refine add_le_add ?_ le_rfl
      linarith only [hgap]
theorem sunPotentialSmooth_boundary {p : ℕ → TrigPoly} {f : ℝ → ℝ} {σ : ℝ}
    {P : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hp : Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 σ))
    (ht : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0))
    (ha : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x,
      Tendsto (fun n => sunPotentialSmooth (p n) r x) atTop (𝓝 (P r x)))
    (hl : ∀ x, Tendsto (fun r => P r x) (𝓝[<] (1 : ℝ)) (𝓝 (L x))) :
    L =ᵐ[volume.restrict (Ico (0 : ℝ) (2*Real.pi))] f := by
  let D := Ico (0 : ℝ) (2*Real.pi)
  have aux (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      IntegrableOn (fun x => (P r x - f x)^2) D ∧
      (∫ x in D, (P r x - f x)^2) ≤ 4 * (1-r) * σ := by
    have hu (i : ℕ) := sunPotentialSmooth_sq (p i) hf hr
    have hb := (hp.const_mul (4 * (1-r))).add (ht.const_mul (2 : ℝ))
    rw [mul_zero, add_zero] at hb
    exact sunPotential_fatou (μ := volume.restrict D)
      (F := fun i x => (sunPotentialSmooth (p i) r x - f x)^2) (f := fun x => (P r x - f x)^2)
      (fun i => (hu i).1) (fun _ _ => sq_nonneg _) (fun i => (hu i).2)
      (fun x => ((ha r hr x).sub_const (f x)).pow 2) hb
  obtain ⟨r, hr, hlim⟩ := sun_abel_radii
  have hr' : Tendsto r atTop (𝓝 1) := (tendsto_nhdsWithin_iff.mp hlim).1
  have hb := ((hr'.const_sub (1 : ℝ)).const_mul (4 : ℝ)).mul_const σ
  rw [sub_self, mul_zero, zero_mul] at hb
  obtain ⟨hi, hu⟩ := sunPotential_fatou (μ := volume.restrict D)
    (F := fun i x => (P (r i) x - f x)^2) (f := fun x => (L x - f x)^2)
    (fun i => (aux (r i) (hr i)).1) (fun _ _ => sq_nonneg _)
    (fun i => (aux (r i) (hr i)).2) (fun x => (((hl x).comp hlim).sub_const (f x)).pow 2) hb
  have hn : ∀ x, 0 ≤ (L x - f x)^2 := fun _ => sq_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp (le_antisymm hu (integral_nonneg hn))
  filter_upwards [hz] with x hx
  change (L x - f x)^2 = 0 at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem sunPotential_integral_sum {E : Set ℝ} {w : ℝ → ℝ} {r : ℝ}
    (hw : IntegrableOn w E) (hr : r ∈ Ioo (0 : ℝ) 1) (c x : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, c * ∫ y in E,
      r^(i+1) / ((i+1 : ℕ) : ℝ) * Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * w y)
      atTop (𝓝 (c * ∫ y in E, sunKrad r (x-y) * w y)) := by
  let a (i : ℕ) := r^(i+1) / ((i+1 : ℕ) : ℝ)
  let q (i : ℕ) (y : ℝ) := Real.cos (((i+1 : ℕ) : ℝ) * (x-y))
  let F (i : ℕ) (y : ℝ) := a i * q i y * w y
  let f (y : ℝ) := sunKrad r (x-y) * w y
  have hi (i : ℕ) : IntegrableOn (F i) E := by
    have hc : Continuous (q i) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hj : IntegrableOn (fun y => w y * q i y) E :=
      Integrable.mul_bdd (c := 1) hw hc.aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have he : F i = fun y => a i * (w y * q i y) := by
      funext y
      unfold F
      ring
    rw [he]
    exact hj.const_mul _
  have hb (i : ℕ) (y : ℝ) : |F i y| ≤ r^i * |w y| := by
    have hn : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
    have ha : 0 ≤ a i := div_nonneg (pow_nonneg hr.1.le _) (zero_le_one.trans hn)
    have hu : a i ≤ r^i := by
      refine (div_le_self (pow_nonneg hr.1.le _) hn).trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le
    unfold F
    rw [abs_mul, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right ha (Real.abs_cos_le_one _)).trans hu) (abs_nonneg _)
  have ht (y : ℝ) : HasSum (fun i => F i y) (f y) :=
    (sunKrad_hasSum hr (x-y)).mul_right (w y)
  have hs := (sunAbel_transfer (μ := volume.restrict E) (F := F) (f := f)
    (g := fun y => |w y|) hr hi hw.abs (fun _ => abs_nonneg _) hb ht).2
  refine (hs.const_mul c).congr' (Eventually.of_forall fun n => ?_)
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
theorem SunTraceLimit.potential {E : Set ℝ} {m : ℝ} {f : ℝ → ℝ}
    (h : SunTraceLimit (steklovEig 1 E) f)
    (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m) (hn : sunTraceVariance m E f = 1) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) (2*Real.pi)),
      Real.pi * f x = steklovEig 1 E *
        ∫ y in E, sunK (x-y) * (f y - (∫ t in E, f t) / m) := by
  obtain ⟨p, hp, ht, hu⟩ := h.euler hm hs he hv hn
  let D := Ico (0 : ℝ) (2*Real.pi)
  let c := (∫ t in E, f t) / m
  let w (y : ℝ) := f y - c
  let b := steklovEig 1 E / Real.pi
  let P (r x : ℝ) := b * ∫ y in E, sunKrad r (x-y) * w y
  let L (x : ℝ) := b * ∫ y in E, sunK (x-y) * w y
  have hc : MemLp (fun _ : ℝ => c) 2 (volume.restrict D) := memLp_const _
  have hw : MemLp w 2 (volume.restrict D) := h.square.sub hc
  have hwi : IntegrableOn w D := hw.integrable one_le_two
  have hfi : IntegrableOn f D := h.square.integrable one_le_two
  have ha (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
      Tendsto (fun i => sunPotentialSmooth (p i) r x) atTop (𝓝 (P r x)) := by
    let g (i : ℕ) := b * ∫ y in E,
      r^(i+1) / ((i+1 : ℕ) : ℝ) * Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * w y
    exact sunPotentialSmooth_tendsto (g := g) x hr hp
      (sunPotential_mode_limit hs (hfi.mono_set hs) hu r x)
      (sunPotential_integral_sum (hwi.mono_set hs) hr b x)
  have hl (x : ℝ) : Tendsto (fun r => P r x) (𝓝[<] (1 : ℝ)) (𝓝 (L x)) :=
    (sunKrad_integral_tendsto hs hw x).const_mul b
  have hz := sunPotentialSmooth_boundary (P := P) (L := L) h.square hp ht ha hl
  filter_upwards [hz] with x hx
  change b * (∫ y in E, sunK (x-y) * w y) = f x at hx
  rw [← hx, ← mul_assoc, show Real.pi * b = steklovEig 1 E by
    unfold b
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ Real.pi_pos.ne']]
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
structure SunCentered (E : Set ℝ) (k c : ℝ) (g : ℝ → ℝ) : Prop where
  scale : 0 < k
  continuous : Continuous g
  periodic : Function.Periodic g (2*Real.pi)
  mean : (∫ y in E, g y) = 0
  unit : (∫ y in E, g y ^ 2) = 1
  potential : ∀ x : ℝ, k * g x = c + ∫ y in E, sunK (x-y) * g y
private theorem sun_center_integrals {E : Set ℝ} {m : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi))
    (hv : volume E = ENNReal.ofReal m) (hn : sunTraceVariance m E f = 1)
    (hf : MemLp f 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    (∫ y in E, (f y - (∫ t in E, f t)/m)) = 0 ∧
    (∫ y in E, (f y - (∫ t in E, f t)/m)^2) = 1 := by
  let c := (∫ t in E, f t) / m
  have hi : IntegrableOn f E := IntegrableOn.mono_set (hf.integrable one_le_two) hs
  have hj : IntegrableOn (fun y => f y ^ 2) E := IntegrableOn.mono_set hf.integrable_sq hs
  have hc (d : ℝ) : IntegrableOn (fun _ : ℝ => d) E :=
    continuous_const.integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self)
  have hvol : volume.real E = m := by rw [measureReal_def, hv, ENNReal.toReal_ofReal hm.le]
  constructor
  · rw [integral_sub hi (hc c), setIntegral_const, smul_eq_mul, hvol]
    unfold c
    field_simp
    ring
  · have hdiff : IntegrableOn (fun y => f y ^ 2 - 2*c*f y) E := hj.sub (hi.const_mul _)
    change (∫ y in E, (f y - c)^2) = 1
    simp_rw [show ∀ y, (f y - c)^2 = f y ^ 2 - 2*c*f y + c^2 from fun y => by ring]
    rw [integral_add hdiff (hc _), integral_sub hj (hi.const_mul (2*c)),
      integral_const_mul, setIntegral_const, smul_eq_mul, hvol, ← hn]
    unfold sunTraceVariance c
    field_simp
    ring
theorem SunTraceLimit.centered {E : Set ℝ} {m : ℝ} {f : ℝ → ℝ}
    (h : SunTraceLimit (steklovEig 1 E) f)
    (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m) (hn : sunTraceVariance m E f = 1) :
    ∃ c g, SunCentered E (Real.pi / steklovEig 1 E) c g ∧
      ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)), g x = f x - (∫ t in E, f t)/m := by
  let d := (∫ t in E, f t)/m
  let w (y : ℝ) := f y - d
  let k := Real.pi / steklovEig 1 E
  let P (x : ℝ) := ∫ y in E, sunK (x-y) * w y
  let g (x : ℝ) := P x / k - d
  have hp : 0 < steklovEig 1 E :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le (sun_half_le_first hs he hm hv)
  have hk : 0 < k := div_pos Real.pi_pos hp
  have hw : MemLp w 2 (volume.restrict (Ico 0 (2*Real.pi))) :=
    h.square.sub (memLp_const d)
  have hc : Continuous g := ((sunK_integral_continuous hs hw).div_const k).sub continuous_const
  have ha : g =ᵐ[volume.restrict (Ico 0 (2*Real.pi))] w := by
    filter_upwards [h.potential hm hs he hv hn] with x hx
    change Real.pi * f x = steklovEig 1 E * P x at hx
    change P x / k - d = f x - d
    congr 1
    apply (div_eq_iff hk.ne').mpr
    unfold k
    field_simp
    linarith only [hx]
  have hae : g =ᵐ[volume.restrict E] w :=
    ha.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  obtain ⟨hmn, hu⟩ := sun_center_integrals hm hs hv hn h.square
  refine ⟨-(k*d), g, ⟨hk, hc, ?_, (integral_congr_ae hae).trans hmn,
    (integral_congr_ae (hae.pow_const 2)).trans hu, ?_⟩, ha⟩
  · intro x
    have hh : P (x+2*Real.pi) = P x := by
      unfold P
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [show x+2*Real.pi-y = x-y+2*Real.pi by ring, sunK_periodic (x-y)]
    unfold g
    rw [hh]
  · intro x
    have hh : (∫ y in E, sunK (x-y) * g y) = P x :=
      integral_congr_ae (hae.mono fun y hy => congrArg (sunK (x-y) * ·) hy)
    rw [hh]
    change k * (P x/k-d) = -(k*d) + P x
    rw [mul_sub, mul_div_cancel₀ _ hk.ne']
    ring
theorem sun_disk_measurable {E : Set ℝ} (he : MeasurableSet E) : Measurable (diskDensity E) := by
  have hm : Measurable (toIcoMod Real.two_pi_pos 0) := by
    have hh : toIcoMod Real.two_pi_pos 0 =
        fun x => Int.fract (x/(2*Real.pi)) * (2*Real.pi) :=
      funext (toIcoMod_eq_fract_mul Real.two_pi_pos)
    rw [hh]
    exact (measurable_id.div_const _).fract.mul_const _
  exact (measurable_const.indicator he).comp hm
theorem sun_disk_memLp {E : Set ℝ} {g : ℝ → ℝ} (he : MeasurableSet E) (hc : Continuous g) :
    MemLp (fun x => diskDensity E x * g x) 2 (volume.restrict (Ico 0 (2*Real.pi))) := by
  have hg : MemLp g 2 (volume.restrict (Ico 0 (2*Real.pi))) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  refine hg.mono ((sun_disk_measurable he).mul hc.measurable).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (diskDensity_range E x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (diskDensity_range E x).2
variable {E : Set ℝ} {k c : ℝ} {g : ℝ → ℝ}
theorem SunCentered.full (h : SunCentered E k c g) (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (he : MeasurableSet E) (x : ℝ) :
    k * g x = c + ∫ y in Ico (0:ℝ) (2*Real.pi), sunK (x-y) * (diskDensity E y * g y) := by
  rw [h.potential, ← diskDensity_mul_integral hs he, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_Ico_eq_integral_Ioc]
  simp only [mul_left_comm (diskDensity E _)]
theorem SunCentered.nonconstant (h : SunCentered E k c g) : ∃ x y, g x ≠ g y := by
  by_contra! hh
  have he : (∫ y in E, g y ^ 2) = g 0 * (∫ y in E, g y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      change g y ^ 2 = g 0 * g y
      rw [sq, hh y 0])
  rw [h.unit, h.mean, mul_zero] at he
  exact one_ne_zero he
theorem SunCentered.order (h : SunCentered E k c g) (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (he : MeasurableSet E) (hsign : SunReflectionSign (fun x => diskDensity E x * g x)) :
    SunReflectionOrder g :=
  sun_order_of_log h.scale ((diskDensity_periodic E).mul h.periodic) hsign
    (fun x => (sunK_row_memLp x).integrable_mul (sun_disk_memLp he h.continuous)) (h.full hs he)
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
def SunDualBound (α k : ℝ) : Prop :=
  ∀ E : Set ℝ, E ⊆ Ico (0:ℝ) (2*Real.pi) → MeasurableSet E →
    volume E = ENNReal.ofReal (2*Real.pi*α) →
    ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))) →
      (∫ y in E, g y) = 0 → (∫ y in E, g y ^ 2) = 1 →
      (∫ x in E, g x * (∫ y in E, sunK (x-y) * g y)) ≤ k
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
noncomputable def sunPolarPair (A B : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  sunK (z.1-z.2) * (A z.1 * A z.2 + B z.1 * B z.2) +
  sunK (z.1+z.2) * (A z.1 * B z.2 + B z.1 * A z.2)
noncomputable def sunPolarEnergy (A B : ℝ → ℝ) : ℝ :=
  ∫ z, sunPolarPair A B z ∂((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi)))
def SunPolarMax (p : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ,
    sunPolarEnergy (fun x => max (p (x+θ)) (p (-x+θ)))
      (fun x => min (p (x+θ)) (p (-x+θ))) ≤
    sunPolarEnergy (fun x => p (x+θ)) (fun x => p (-x+θ))
private theorem sun_polar_row_sq (x : ℝ) :
    (∫ y, sunK (x-y)^2 ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))) = ∫ y, sunK y ^ 2 ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi))) := by
  let f (t : ℝ) := sunK t ^ 2
  have hp : Function.Periodic f (2*Real.pi) := by
    intro t
    unfold f
    rw [sunK_periodic t]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*Real.pi) f x
  rw [sub_zero, show (∫ y in x-2*Real.pi..x, f y) = ∫ y in (0:ℝ)..2*Real.pi, f y by
    simpa only [sub_add_cancel, zero_add] using hp.intervalIntegral_add_eq (x-2*Real.pi) 0,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at h
  exact h
private theorem sun_polar_KLp {S : Set ℝ} [IsFiniteMeasure (volume.restrict S)]
    (hs : S ⊆ Ico (0:ℝ) (2*Real.pi)) {g : ℝ → ℝ} (hg : Measurable g) :
    MemLp (fun z : ℝ × ℝ => sunK (g z.1-z.2)) 2
      ((volume.restrict S).prod (volume.restrict S)) := by
  let μ := volume.restrict S
  let K (z : ℝ × ℝ) := sunK (g z.1-z.2)
  have hm : Measurable K := sunK_measurable.comp ((hg.comp measurable_fst).sub measurable_snd)
  have hsq : AEStronglyMeasurable (fun z => K z ^ 2) (μ.prod μ) :=
    ((continuous_pow 2).measurable.comp hm).aestronglyMeasurable
  have hi (x : ℝ) : IntegrableOn (fun y => sunK (g x-y) ^ 2) (Ico (0:ℝ) (2*Real.pi)) :=
    (sunK_row_memLp (g x)).integrable_sq
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((integrable_prod_iff hsq).mpr ⟨Eventually.of_forall (fun x => (hi x).mono_set hs), ?_⟩)
  refine (integrable_const (μ := μ) (∫ y, sunK y ^ 2 ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi))))).mono_nonneg
    hsq.norm.integral_prod_right'
    (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_
  apply Eventually.of_forall
  intro x
  have hle := setIntegral_mono_set (s := S) (hi x)
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall (fun _ hy => hs hy))
  change (∫ y, ‖sunK (g x-y) ^ 2‖ ∂μ) ≤ ∫ y, sunK y ^ 2 ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))
  have hr (u : ℝ) : ‖u ^ 2‖ = u ^ 2 := Real.norm_of_nonneg (sq_nonneg u)
  simp only [hr]
  exact hle.trans_eq (sun_polar_row_sq (g x))
private theorem sun_polar_tensor {μ : Measure ℝ} [SFinite μ] {A B : ℝ → ℝ}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    MemLp (fun z : ℝ × ℝ => A z.1 * B z.2) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => A z.1 * B z.2) (μ.prod μ) :=
    hA.aestronglyMeasurable.comp_fst.mul hB.aestronglyMeasurable.comp_snd
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [mul_pow]
  exact hA.integrable_sq.mul_prod hB.integrable_sq
theorem sun_polar_pair_integrable {A B : ℝ → ℝ} (hA : MemLp A 2 (volume.restrict (Ioo (0:ℝ) Real.pi)))
    (hB : MemLp B 2 (volume.restrict (Ioo (0:ℝ) Real.pi))) : Integrable (sunPolarPair A B) (((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi)))) := by
  have hs : Ioo (0:ℝ) Real.pi ⊆ Ico (0:ℝ) (2*Real.pi) :=
    fun _ hx => ⟨hx.1.le, by linarith only [hx.2, Real.pi_pos]⟩
  have hk := sun_polar_KLp hs (g := fun x => x) measurable_id
  have hl : MemLp (fun z : ℝ × ℝ => sunK (z.1+z.2)) 2 (((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi)))) := by
    have H := sun_polar_KLp hs (g := fun x => -x) measurable_id.neg
    have he (x y : ℝ) : sunK (-x-y) = sunK (x+y) := by
      rw [show -x-y = -(x+y) by ring, sunK_neg]
    simpa only [he] using H
  exact (hk.integrable_mul ((sun_polar_tensor hA hA).add (sun_polar_tensor hB hB))).add
    (hl.integrable_mul ((sun_polar_tensor hA hB).add (sun_polar_tensor hB hA)))
theorem sun_polar_halves {p : ℝ → ℝ} (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) (θ : ℝ) :
    MemLp (fun x => p (x+θ)) 2 (volume.restrict (Ioo (0:ℝ) Real.pi)) ∧ MemLp (fun x => p (-x+θ)) 2 (volume.restrict (Ioo (0:ℝ) Real.pi)) := by
  have hp' : Function.Periodic (fun x => p x ^ 2) (2*Real.pi) := by
    intro x
    change p (x+2*Real.pi) ^ 2 = p x ^ 2
    rw [hp x]
  have hi := (sun_reflect_pair_period hp' hLp.integrable_sq θ).1
  have hA : Measurable (fun x => p (x+θ)) := hm.comp (measurable_id.add measurable_const)
  have hB : Measurable (fun x => p (-x+θ)) := hm.comp (measurable_id.neg.add measurable_const)
  constructor
  · apply (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr
    exact Integrable.mono_nonneg hi ((continuous_pow 2).measurable.comp hA).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => le_add_of_nonneg_right (sq_nonneg _))
  · apply (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr
    exact Integrable.mono_nonneg hi ((continuous_pow 2).measurable.comp hB).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => le_add_of_nonneg_left (sq_nonneg _))
private theorem sun_polar_sign_pair {A B : ℝ → ℝ} (hA : MemLp A 2 (volume.restrict (Ioo (0:ℝ) Real.pi))) (hB : MemLp B 2 (volume.restrict (Ioo (0:ℝ) Real.pi)))
    (hmax : sunPolarEnergy (fun x => max (A x) (B x)) (fun x => min (A x) (B x)) ≤
      sunPolarEnergy A B) :
    (∀ᵐ y ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), 0 ≤ A y - B y) ∨ (∀ᵐ y ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), A y - B y ≤ 0) := by
  let K (x y : ℝ) := sunK (x-y) - sunK (x+y)
  let Δ (x : ℝ) := A x - B x
  let U (x : ℝ) := max (A x) (B x)
  let V (x : ℝ) := min (A x) (B x)
  have hmem : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), x ∈ Ioo (0:ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
  have hx : ∀ᵐ z ∂((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi))), z.1 ∈ Ioo (0:ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae hmem
  have hy : ∀ᵐ z ∂((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi))), z.2 ∈ Ioo (0:ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae hmem
  have hne : ∀ᵐ z ∂((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi))), z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => z.1 ≠ z.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
    exact Eventually.of_forall fun x =>
      ae_restrict_of_ae ((Measure.ae_ne volume x).mono fun _ hy' => Ne.symm hy')
  have hk : ∀ᵐ z ∂((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi))), 0 < K z.1 z.2 := by
    filter_upwards [hx, hy, hne] with z h₁ h₂ h₃
    unfold K
    rw [sunK_sub_add h₁ h₂ h₃]
    exact sunD_pos h₁.1 h₁.2 h₂.1 h₂.2 h₃
  have he : sunPolarGap K Δ = fun z => 2 * (sunPolarPair U V z - sunPolarPair A B z) := by
    funext z
    exact (sunPolar_sort (sunK (z.1-z.2)) (sunK (z.1+z.2))
      (A z.1) (B z.1) (A z.2) (B z.2)).symm
  have h₁ := sun_polar_pair_integrable hA hB
  have h₂ : Integrable (sunPolarPair U V) (((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi)))) :=
    sun_polar_pair_integrable (hA.sup hB) (hA.inf hB)
  apply sunPolar_constant_sign (Δ := Δ) hk
  · rw [he]
    exact (h₂.sub h₁).const_mul 2
  · rw [he, integral_const_mul, integral_sub h₂ h₁]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr hmax)
theorem sun_sign_of_polar {p : ℝ → ℝ} (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))))
    (hmax : SunPolarMax p) : SunReflectionSign p := by
  intro θ
  obtain ⟨hA,hB⟩ := sun_polar_halves hm hp hLp θ
  exact sun_polar_sign_pair hA hB (hmax θ)
theorem sun_polar_energy_eq {p : ℝ → ℝ} (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) (θ : ℝ) :
    sunPolarEnergy (fun x => p (x+θ)) (fun x => p (-x+θ)) =
      ∫ x, p x * (∫ y, sunK (x-y) * p y ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))) ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi))) := by
  let G (x y : ℝ) := sunK (x-y) * p y
  let W (x : ℝ) := p x * ∫ y, G x y ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))
  have hg (x : ℝ) : Function.Periodic (G x) (2*Real.pi) := by
    intro y
    unfold G
    rw [show x-(y+2*Real.pi) = x-y-2*Real.pi by ring, sunK_periodic.sub_eq, hp y]
  have hi (x : ℝ) : Integrable (G x) (volume.restrict (Ico (0:ℝ) (2*Real.pi))) := (sunK_row_memLp x).integrable_mul hLp
  have hW : Function.Periodic W (2*Real.pi) := by
    intro x
    have H : G (x+2*Real.pi) = G x := by
      funext y
      unfold G
      rw [show x+2*Real.pi-y = x-y+2*Real.pi by ring, sunK_periodic (x-y)]
    unfold W
    rw [hp x, H]
  have hWi : Integrable W (volume.restrict (Ico (0:ℝ) (2*Real.pi))) := by
    have hK := sun_polar_KLp (S := Ico (0:ℝ) (2*Real.pi)) Subset.rfl
      (g := fun x => x) measurable_id
    have hH := hK.integrable_mul (sun_polar_tensor hLp hLp)
    refine hH.integral_prod_left.congr (Eventually.of_forall ?_)
    intro x
    change (∫ y, sunK (x-y) * (p x * p y) ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))) = p x * ∫ y, G x y ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    unfold G
    ring
  obtain ⟨hA,hB⟩ := sun_polar_halves hm hp hLp θ
  have H (x : ℝ) := sun_reflect_pair_period (hg x) (hi x) θ
  change _ = ∫ x, W x ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))
  rw [sunPolarEnergy, integral_prod _ (sun_polar_pair_integrable hA hB),
    (sun_reflect_pair_period hW hWi θ).2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∫ y, sunPolarPair (fun t => p (t+θ)) (fun t => p (-t+θ)) (x,y) ∂(volume.restrict (Ioo (0:ℝ) Real.pi))) =
    W (x+θ) + W (-x+θ)
  unfold W
  rw [(H (x+θ)).2, (H (-x+θ)).2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (Integrable.const_mul (H (x+θ)).1 (p (x+θ)))
      (Integrable.const_mul (H (-x+θ)).1 (p (-x+θ)))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  unfold sunPolarPair G
  simp only [show x+θ-(y+θ) = x-y by ring, show -x+θ-(y+θ) = -(x+y) by ring,
    show x+θ-(-y+θ) = x+y by ring, show -x+θ-(-y+θ) = -(x-y) by ring, sunK_neg]
  ring
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
structure SunAxisProfile (a b τ k c : ℝ) (u : ℝ → ℝ) : Prop where
  order : b ≤ a
  width : 0 < b
  separated : a+b < Real.pi
  threshold : 0 < τ
  scale : 0 < k
  continuous : Continuous u
  monotone : StrictAntiOn u (Icc 0 Real.pi)
  left : u a = τ
  right : u (Real.pi-b) = -τ
  mean : (∫ x in (0:ℝ)..a, u x) + (∫ x in Real.pi-b..Real.pi, u x) = 0
  potential : ∀ x : ℝ, k * u x = c +
    ((∫ y in (0:ℝ)..a, (sunK (x-y)+sunK (x+y))*u y) +
      (∫ y in Real.pi-b..Real.pi, (sunK (x-y)+sunK (x+y))*u y))
theorem SunCentered.axis_profile {E : Set ℝ} {a b β τ k c s : ℝ} {g : ℝ → ℝ}
    (h : SunCentered E k c g) (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (ha : SunAxisArcs E a b β τ (fun x => s*g x)) :
    SunAxisProfile a b τ k (s*c) (fun x => s*g (x+β)) := by
  refine ⟨ha.order, ha.width, ha.separated, ha.threshold, h.scale,
    ha.continuous.comp (continuous_id.add continuous_const), ha.monotone,
    ha.left, ha.right, ha.mean, ?_⟩
  intro x
  rw [← ha.kernel hs x, mul_left_comm k, h.potential, mul_add, ← integral_const_mul]
  simp only [mul_left_comm s]
theorem SunAxisProfile.equations {a b τ k c : ℝ} {u z : ℝ → ℝ}
    (h : SunAxisProfile a b τ k c u)
    (hi : ∀ l r, IntervalIntegrable z volume l r)
    (hp : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi → (∫ x in l..r, z x) = u l-u r)
    (hn : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 ≤ z y)
    (he : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) Real.pi), SunLogRow (a-b) a τ k z x) :
    SunArcEquations (a-b) a τ k u z := by
  have hr : sunR (a-b) a = Real.pi-b := by unfold sunR; ring
  exact ⟨sub_nonneg.mpr h.order, by linarith only [h.width], by linarith only [h.separated],
    h.threshold, h.continuous, h.monotone.antitoneOn, h.left, by rw [hr, h.right],
    by rw [hr, h.mean], hi, hp, h.scale, hn, he⟩
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem sun_dual_trial {E : Set ℝ} {g : ℝ → ℝ} {L : ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (he : MeasurableSet E) (hv : 0 < volume E)
    (hl : 0 < L) (hb : L ≤ steklovEig 1 E)
    (hg : MemLp g 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))))
    (hm : (∫ x in E, g x) = 0) (hu : (∫ x in E, g x ^ 2) = 1) (p : TrigPoly) :
    Real.pi * (∫ x in E, g x * trigEval p x)^2 ≤ Real.pi / L * dirichletEnergy p := by
  let f (x : ℝ) := trigEval p x - sunMean E p
  have hc := (analyticOnNhd_trigEval p).continuous
  have hLp {v : ℝ → ℝ} (h : Continuous v) : MemLp v 2 (volume.restrict E) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
      ((h.pow 2).integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self))
  have hg' := hg.mono_measure (Measure.restrict_mono hs le_rfl)
  have hi : IntegrableOn g E := IntegrableOn.mono_set (hg.integrable one_le_two) hs
  have hEq : (∫ x in E, g x * f x) = ∫ x in E, g x * trigEval p x := by
    unfold f
    simp_rw [mul_sub]
    have hj : IntegrableOn (fun x => g x * trigEval p x) E := hg'.integrable_mul (hLp hc)
    rw [integral_sub hj (hi.mul_const (sunMean E p)),
      integral_mul_const, hm, zero_mul, sub_zero]
  have hf : Continuous f := hc.sub continuous_const
  have ha := sun_moment_pair_le hg' (hLp hf) (Subset.rfl : E ⊆ E)
  rw [hEq, hu, Real.sqrt_one, one_mul] at ha
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hsq
  have hm' : L * (∫ x in E, g x * trigEval p x)^2 ≤ dirichletEnergy p :=
    (mul_le_mul_of_nonneg_left hsq hl.le).trans
      ((first_lower_iff_variance hs he hv).mp hb p)
  calc
    _ = (Real.pi / L) * (L * (∫ x in E, g x * trigEval p x)^2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (div_nonneg Real.pi_pos.le hl.le)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem sunDual_finsupp (s : Finset ℕ) (f : ℕ → ℝ) :
    ∃ c : ℕ →₀ ℝ, ∀ w : ℕ → ℝ → ℝ, (∀ i, w i 0 = 0) →
      c.sum w = ∑ i ∈ s, w i (f i) := by
  let c : ℕ →₀ ℝ := Finsupp.onFinset s (fun i => if i ∈ s then f i else 0)
    (fun i h => by by_contra hn; simp [hn] at h)
  have hc : c.support ⊆ s := by
    intro i hi
    have hz := Finsupp.mem_support_iff.mp hi
    by_contra hn
    simp [c, Finsupp.onFinset_apply, hn] at hz
  refine ⟨c, fun w hw => ?_⟩
  rw [Finsupp.sum_of_support_subset c hc w (fun i _ => hw i)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [c, Finsupp.onFinset_apply, if_pos hi]
private theorem sunDual_trial (N : ℕ) (a b : ℕ → ℝ) :
    ∃ p : TrigPoly,
      (∀ x, trigEval p x = ∑ i ∈ Finset.range N,
        (a i * Real.cos (((i+1 : ℕ) : ℝ)*x) + b i * Real.sin (((i+1 : ℕ) : ℝ)*x))) ∧
      dirichletEnergy p = Real.pi * ∑ i ∈ Finset.range N,
        ((i+1 : ℕ) : ℝ) * ((a i)^2 + (b i)^2) := by
  obtain ⟨A, hA⟩ := sunDual_finsupp ((Finset.range N).image Nat.succ) (fun n => a (n-1))
  obtain ⟨B, hB⟩ := sunDual_finsupp (Finset.range N) b
  have hC (w : ℕ → ℝ → ℝ) (hw : ∀ i, w i 0 = 0) :
      A.sum w = ∑ i ∈ Finset.range N, w (i+1) (a i) := by
    rw [hA w hw, Finset.sum_image (g := Nat.succ) (fun _ _ _ _ h => Nat.succ.inj h)]
    simp
  refine ⟨(A, B), ?_, ?_⟩
  · intro x
    simp only [trigEval]
    rw [hC (fun i c => c * Real.cos ((i : ℝ)*x)) (by simp),
        hB (fun i c => c * Real.sin (((i+1 : ℕ) : ℝ)*x)) (by simp), Finset.sum_add_distrib]
  · simp only [dirichletEnergy]
    rw [hC (fun i c => (i : ℝ) * c^2) (by simp),
        hB (fun i c => ((i+1 : ℕ) : ℝ) * c^2) (by simp)]
    simp only [mul_add, Finset.sum_add_distrib]
private noncomputable def sunDual_C (g : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  g x * Real.cos (((i+1 : ℕ) : ℝ) * x)
private noncomputable def sunDual_S (g : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  g x * Real.sin (((i+1 : ℕ) : ℝ) * x)
private theorem sunDual_moments {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g μ) (i : ℕ) :
    Integrable (sunDual_C g i) μ ∧ Integrable (sunDual_S g i) μ := by
  have hc : Continuous (fun x : ℝ => Real.cos (((i+1 : ℕ) : ℝ)*x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hs : Continuous (fun x : ℝ => Real.sin (((i+1 : ℕ) : ℝ)*x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact ⟨Integrable.mul_bdd (c := 1) hg hc.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _),
    Integrable.mul_bdd (c := 1) hg hs.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)⟩
private theorem sunDual_partial {E : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hg : IntegrableOn g E) (hk : 0 < k)
    (hp : ∀ p : TrigPoly, Real.pi * (∫ x in E, g x * trigEval p x)^2 ≤ k * dirichletEnergy p)
    (N : ℕ) :
    (∑ i ∈ Finset.range N,
      ((∫ x in E, sunDual_C g i x)^2 + (∫ x in E, sunDual_S g i x)^2) / ((i+1 : ℕ) : ℝ)) ≤ k := by
  let C (i : ℕ) := ∫ x in E, sunDual_C g i x
  let S (i : ℕ) := ∫ x in E, sunDual_S g i x
  let n (i : ℕ) := ((i+1 : ℕ) : ℝ)
  let a (i : ℕ) := C i / n i
  let b (i : ℕ) := S i / n i
  let Q := ∑ i ∈ Finset.range N, ((C i)^2 + (S i)^2) / n i
  obtain ⟨p, ht, he⟩ := sunDual_trial N a b
  let F (i : ℕ) (x : ℝ) := a i * sunDual_C g i x + b i * sunDual_S g i x
  have hi (i : ℕ) : IntegrableOn (F i) E :=
    ((sunDual_moments hg i).1.const_mul (a i)).add ((sunDual_moments hg i).2.const_mul (b i))
  have hF (x : ℝ) : g x * trigEval p x = ∑ i ∈ Finset.range N, F i x := by
    rw [ht, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold F sunDual_C sunDual_S
    ring
  have hQ : (∫ x in E, g x * trigEval p x) = Q := by
    simp only [hF]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold F
    rw [integral_add ((sunDual_moments hg i).1.const_mul (a i))
      ((sunDual_moments hg i).2.const_mul (b i)), integral_const_mul, integral_const_mul]
    change a i * C i + b i * S i = _
    unfold a b
    ring
  have hE : dirichletEnergy p = Real.pi * Q := by
    rw [he]
    refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
    intro i _
    change n i * ((a i)^2 + (b i)^2) = _
    have hn : 0 < n i := Nat.cast_pos.mpr (Nat.succ_pos i)
    unfold a b
    field_simp
  have h := hp p
  rw [hQ, hE, mul_left_comm k Real.pi] at h
  have h' := le_of_mul_le_mul_left h Real.pi_pos
  change Q ≤ k
  by_contra! hlt
  exact (not_lt_of_ge h') (by rw [pow_two]; exact mul_lt_mul_of_pos_right hlt (hk.trans hlt))
theorem sun_dual_abel_rad {E : Set ℝ} {g : ℝ → ℝ} {k r : ℝ}
    (hg : IntegrableOn g E) (hk : 0 < k)
    (hp : ∀ p : TrigPoly, Real.pi * (∫ x in E, g x * trigEval p x)^2 ≤ k * dirichletEnergy p)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun x => g x * ∫ y in E, sunKrad r (x-y) * g y) E ∧
    (∫ x in E, g x * ∫ y in E, sunKrad r (x-y) * g y) ≤ k := by
  let μ := (volume : Measure ℝ).restrict E
  have : SFinite μ := by unfold μ; infer_instance
  have hw : Integrable g μ := hg
  let c (i : ℕ) := r^(i+1) / ((i+1 : ℕ) : ℝ)
  let F (i : ℕ) (p : ℝ × ℝ) := c i *
    (sunDual_C g i p.1 * sunDual_C g i p.2 + sunDual_S g i p.1 * sunDual_S g i p.2)
  let G (p : ℝ × ℝ) := |g p.1| * |g p.2|
  let f (p : ℝ × ℝ) := g p.1 * (sunKrad r (p.1-p.2) * g p.2)
  have hc (i : ℕ) := (sunDual_moments hw i).1.mul_prod (sunDual_moments hw i).1
  have hs (i : ℕ) := (sunDual_moments hw i).2.mul_prod (sunDual_moments hw i).2
  have hi (i : ℕ) : Integrable (F i) (μ.prod μ) := ((hc i).add (hs i)).const_mul (c i)
  have hG : Integrable G (μ.prod μ) := hw.abs.mul_prod hw.abs
  have hpos (p : ℝ × ℝ) : 0 ≤ G p := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have he (i : ℕ) (p : ℝ × ℝ) :
      F i p = c i * Real.cos (((i+1 : ℕ) : ℝ)*(p.1-p.2)) * (g p.1 * g p.2) := by
    rw [mul_sub, Real.cos_sub]
    unfold F sunDual_C sunDual_S
    ring
  have hbound (i : ℕ) (p : ℝ × ℝ) : |F i p| ≤ r ^ i * G p := by
    have hn : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
    have h₀ : 0 ≤ c i := div_nonneg (pow_nonneg hr.1.le _) (zero_le_one.trans hn)
    have hu : c i ≤ r^i := by
      refine (div_le_self (pow_nonneg hr.1.le _) hn).trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le
    rw [he, abs_mul, abs_mul, abs_of_nonneg h₀, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right h₀ (Real.abs_cos_le_one _)).trans hu) (hpos p)
  have hsum (p : ℝ × ℝ) : HasSum (fun i => F i p) (f p) := by
    refine (((sunKrad_hasSum hr (p.1-p.2)).mul_right (g p.2)).mul_left (g p.1)).congr_fun ?_
    intro i
    rw [he]
    unfold c
    ring
  obtain ⟨hint, hlim⟩ := sunAbel_transfer hr hi hG hpos hbound hsum
  have hle : (∫ p, f p ∂μ.prod μ) ≤ k := by
    refine le_of_tendsto hlim (Eventually.of_forall ?_)
    intro N
    refine le_trans ?_ (sunDual_partial hg hk hp N)
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_le_sum ?_
    intro i _
    unfold F
    rw [integral_const_mul, integral_add (hc i) (hs i), integral_prod_mul, integral_prod_mul]
    let C := ∫ x, sunDual_C g i x ∂μ
    let S := ∫ x, sunDual_S g i x ∂μ
    let A := (C^2 + S^2) / ((i+1 : ℕ) : ℝ)
    have hA : 0 ≤ A := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
    change c i * (C * C + S * S) ≤ A
    refine le_trans (b := r^(i+1) * A) ?_
      (mul_le_of_le_one_left hA (pow_le_one₀ hr.1.le hr.2.le))
    unfold c A
    exact le_of_eq (by ring)
  have hleft := hint.integral_prod_left
  rw [integral_prod f hint] at hle
  simp only [f, integral_const_mul] at hleft hle
  exact ⟨hleft, hle⟩
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem sun_dual_abel {E : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (hg : MemLp g 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))))
    (hk : 0 < k)
    (hp : ∀ p : TrigPoly, Real.pi * (∫ x in E, g x * trigEval p x)^2 ≤ k * dirichletEnergy p) :
    (∫ x in E, g x * ∫ y in E, sunK (x-y) * g y) ≤ k := by
  let F (r x : ℝ) := ∫ y in E, sunKrad r (x-y) * g y
  let P (x : ℝ) := ∫ y in E, sunK (x-y) * g y
  have hi : IntegrableOn g (Ico (0:ℝ) (2*Real.pi)) := hg.integrable one_le_two
  have he : IntegrableOn g E := hi.mono_set hs
  have hc : Continuous P := sunK_integral_continuous hs hg
  have hP : MemLp P 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hj : IntegrableOn (fun x => g x * P x) (Ico (0:ℝ) (2*Real.pi)) :=
    hg.integrable_mul hP
  have hd : IntegrableOn (fun x => |g x * P x| + |g x|) E :=
    (Integrable.abs (hj.mono_set hs)).add (Integrable.abs he)
  have hr : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hu : TendstoUniformly F P (𝓝[<] (1:ℝ)) := sunKrad_uniform hs hg
  have ht : Tendsto (fun r => ∫ x in E, g x * F r x) (𝓝[<] (1:ℝ))
      (𝓝 (∫ x in E, g x * P x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hd ?_
    · filter_upwards [hr] with r hr'
      exact (sun_dual_abel_rad he hk hp hr').1.aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.mp hu 1 one_pos] with r h
      apply Eventually.of_forall
      intro x
      have hb : dist (P x) (F r x) < 1 := h x
      rw [Real.dist_eq, abs_lt] at hb
      have hF : |F r x| ≤ |P x| + 1 := abs_le.mpr
        ⟨by linarith only [hb.2, neg_le_abs (P x)], by linarith only [hb.1, le_abs_self (P x)]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left hF (abs_nonneg (g x))).trans_eq (by ring)
    · exact Eventually.of_forall fun x => (hu.tendsto_at x).const_mul (g x)
  exact le_of_tendsto ht (hr.mono fun _ hr' => (sun_dual_abel_rad he hk hp hr').2)
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private noncomputable def sunSwapScore (θ : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sin (x-θ) * (p (2*θ-x) - p x)
noncomputable def sunSwap (θ : ℝ) (p f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < sunSwapScore θ p x then f (2*θ-x) else f x
variable {p f : ℝ → ℝ}
theorem sunSwap_measurable (θ : ℝ) (hp : Measurable p) (hf : Measurable f) :
    Measurable (sunSwap θ p f) := by
  have hm : Measurable (sunSwapScore θ p) :=
    (Real.continuous_sin.measurable.comp (measurable_id.sub measurable_const)).mul
      ((hp.comp (measurable_const.sub measurable_id)).sub hp)
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    (hf.comp (measurable_const.sub measurable_id)) hf
theorem sunSwap_periodic (θ : ℝ) (hp : Function.Periodic p (2*Real.pi))
    (hf : Function.Periodic f (2*Real.pi)) : Function.Periodic (sunSwap θ p f) (2*Real.pi) := by
  intro x
  have hr : 2*θ-(x+2*Real.pi) = 2*θ-x-2*Real.pi := by ring
  have he : sunSwapScore θ p (x+2*Real.pi) = sunSwapScore θ p x := by
    unfold sunSwapScore
    rw [hr, hp.sub_eq, hp x, show x+2*Real.pi-θ = x-θ+2*Real.pi by ring, Real.sin_add_two_pi]
  unfold sunSwap
  rw [he, hr, hf.sub_eq, hf x]
theorem sunSwap_point (θ : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    ∃ t, ∀ f : ℝ → ℝ, sunSwap θ p f x = f t := by
  by_cases h : 0 < sunSwapScore θ p x
  · exact ⟨2*θ-x, fun f => if_pos h⟩
  · exact ⟨x, fun f => if_neg h⟩
private theorem sunSwap_halves (θ : ℝ) (p f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) Real.pi) :
    sunSwap θ p f (x+θ) = (if p (x+θ) < p (-x+θ) then f (-x+θ) else f (x+θ)) ∧
    sunSwap θ p f (-x+θ) = (if p (x+θ) < p (-x+θ) then f (x+θ) else f (-x+θ)) := by
  have hr : 2*θ-(x+θ) = -x+θ := by ring
  have hl : 2*θ-(-x+θ) = x+θ := by ring
  have he : sunSwapScore θ p (-x+θ) = sunSwapScore θ p (x+θ) := by
    unfold sunSwapScore
    rw [hr, hl, add_sub_cancel_right, add_sub_cancel_right, Real.sin_neg]
    ring
  have h : 0 < sunSwapScore θ p (x+θ) ↔ p (x+θ) < p (-x+θ) := by
    unfold sunSwapScore
    rw [hr, add_sub_cancel_right, mul_pos_iff_of_pos_left
      (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2), sub_pos]
  simp only [sunSwap, he, h, hr, hl, and_self]
theorem sunSwap_integral (θ : ℝ) (hp : Function.Periodic p (2*Real.pi))
    (hf : Function.Periodic f (2*Real.pi)) (hi : Integrable f (volume.restrict (Ico (0:ℝ) (2*Real.pi))))
    (hj : Integrable (sunSwap θ p f) (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    (∫ x, sunSwap θ p f x ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))) = ∫ x, f x ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi))) := by
  rw [(sun_reflect_pair_period (sunSwap_periodic θ hp hf) hj θ).2,
    (sun_reflect_pair_period hf hi θ).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi))]
    with x hx
  obtain ⟨ha,hb⟩ := sunSwap_halves θ p f hx
  simp only [ha, hb]
  split <;> first | rfl | exact add_comm _ _
theorem sunSwap_memLp (θ : ℝ) (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    MemLp (sunSwap θ p p) 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))) := by
  have hp' : Function.Periodic (fun x => p x ^ 2) (2*Real.pi) := by
    intro x
    change p (x+2*Real.pi)^2 = p x ^ 2
    rw [hp x]
  have hi := hp'.intervalIntegrable₀ Real.two_pi_pos.ne'
    ((intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mpr hLp.integrable_sq)
    (2*θ) (2*θ-2*Real.pi)
  have hj := hi.comp_sub_left (2*θ)
  rw [sub_self, sub_sub_cancel] at hj
  have hh := (intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mp hj
  have hq := sunSwap_measurable θ hm hm
  apply (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr
  refine (hLp.integrable_sq.add hh).mono_nonneg
    ((continuous_pow 2).measurable.comp hq).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall ?_)
  intro x
  change sunSwap θ p p x ^ 2 ≤ p x ^ 2 + p (2*θ-x) ^ 2
  unfold sunSwap
  split
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)
theorem sunSwap_sq_integral (θ : ℝ) (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    (∫ x, sunSwap θ p p x ^ 2 ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))) = ∫ x, p x ^ 2 ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi))) := by
  have hp' : Function.Periodic (fun x => p x ^ 2) (2*Real.pi) := by
    intro x
    change p (x+2*Real.pi)^2 = p x ^ 2
    rw [hp x]
  have he : (fun x => sunSwap θ p p x ^ 2) = sunSwap θ p (fun x => p x ^ 2) := by
    funext x
    obtain ⟨t,ht⟩ := sunSwap_point θ p x
    rw [ht, ht]
  rw [he]
  apply sunSwap_integral θ hp hp' hLp.integrable_sq
  rw [← he]
  exact (sunSwap_memLp θ hm hp hLp).integrable_sq
theorem sunSwap_energy (θ : ℝ) (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    sunPolarEnergy (fun x => max (p (x+θ)) (p (-x+θ)))
      (fun x => min (p (x+θ)) (p (-x+θ))) =
    ∫ x, sunSwap θ p p x * (∫ y, sunK (x-y) * sunSwap θ p p y ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi)))) ∂(volume.restrict (Ico (0:ℝ) (2*Real.pi))) := by
  rw [← sun_polar_energy_eq (sunSwap_measurable θ hm hm) (sunSwap_periodic θ hp hp)
    (sunSwap_memLp θ hm hp hLp) θ]
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) Real.pi) :
      sunSwap θ p p (x+θ) = max (p (x+θ)) (p (-x+θ)) ∧
      sunSwap θ p p (-x+θ) = min (p (x+θ)) (p (-x+θ)) := by
    obtain ⟨ha,hb⟩ := sunSwap_halves θ p p hx
    rw [ha, hb]
    rcases lt_or_ge (p (x+θ)) (p (-x+θ)) with h | h
    · simp only [if_pos h, max_eq_right h.le, min_eq_left h.le, and_self]
    · simp only [if_neg h.not_gt, max_eq_left h, min_eq_right h, and_self]
  have hmem : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), x ∈ Ioo (0:ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
  have hx : ∀ᵐ z ∂((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi))), z.1 ∈ Ioo (0:ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae hmem
  have hy : ∀ᵐ z ∂((volume.restrict (Ioo (0:ℝ) Real.pi))).prod ((volume.restrict (Ioo (0:ℝ) Real.pi))), z.2 ∈ Ioo (0:ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae hmem
  apply integral_congr_ae
  filter_upwards [hx, hy] with z h₁ h₂
  simp only [sunPolarPair, (he _ h₁).1, (he _ h₁).2, (he _ h₂).1, (he _ h₂).2]
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
def SunDrop (u : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi → μ.real (Ioc l r) = u l - u r
private theorem sun_stieltjes_atomless (F : StieltjesFunction ℝ) (hc : Continuous F) :
    NullSingletonClass F.measure := by
  constructor
  intro x
  rw [F.measure_singleton, ContinuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]
  exact hc.continuousWithinAt
theorem sun_drop_exists {u : ℝ → ℝ} (hc : Continuous u)
    (hu : AntitoneOn u (Icc 0 Real.pi)) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧ NullSingletonClass μ ∧ SunDrop u μ := by
  let v (x : ℝ) := max 0 (min x Real.pi)
  have hv (x : ℝ) : v x ∈ Icc 0 Real.pi :=
    ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_right _ _)⟩
  have hm : Monotone v := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  have ht : Continuous (fun x => -u (v x)) :=
    (hc.comp (continuous_const.max (continuous_id.min continuous_const))).neg
  let F : StieltjesFunction ℝ :=
    ⟨fun x => -u (v x), fun x y h => neg_le_neg (hu (hv x) (hv y) (hm h)),
      fun x => ht.continuousWithinAt⟩
  have hF : Continuous F := ht
  refine ⟨F.measure, inferInstance, sun_stieltjes_atomless F hF, ?_⟩
  · intro l r hl hlr hr
    rw [measureReal_def, F.measure_Ioc]
    change (ENNReal.ofReal (-u (v r) - -u (v l))).toReal = _
    unfold v
    rw [min_eq_left hr, min_eq_left (hlr.trans hr), max_eq_right hl,
      max_eq_right (hl.trans hlr), neg_sub_neg]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hu ⟨hl,hlr.trans hr⟩ ⟨hl.trans hlr,hr⟩ hlr))
variable {u z : ℝ → ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
theorem SunDrop.restrict_eq (h : SunDrop u μ)
    (hi : Integrable z) (hn : ∀ᵐ y, 0 ≤ z y)
    (hp : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi → (∫ x in l..r, z x) = u l-u r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ Real.pi) :
    μ.restrict (Ioc s t) =
      (volume.restrict (Ioc s t)).withDensity (fun x => ENNReal.ofReal (z x)) := by
  apply Measure.ext_of_Ioc
  intro l r _
  rw [Measure.restrict_apply measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc]
  by_cases hh : max l s ≤ min r t
  · have hl := hs.trans (le_max_right l s)
    have hr := (min_le_right r t).trans ht
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hn),
      ← intervalIntegral.integral_of_le hh, hp _ _ hl hh hr, ← h _ _ hl hh hr,
      measureReal_def, ENNReal.ofReal_toReal measure_Ioc_lt_top.ne]
  · simp [Ioc_eq_empty_of_le (le_of_not_ge hh)]
theorem SunDrop.transfer (h : SunDrop u μ)
    (hi : Integrable z) (hn : ∀ᵐ y, 0 ≤ z y)
    (hp : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi → (∫ x in l..r, z x) = u l-u r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ Real.pi)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc s t) μ) :
    IntegrableOn (fun y => f y * z y) (Ioc s t) ∧
      (∫ y in Ioc s t, f y ∂μ) = ∫ y in Ioc s t, f y * z y := by
  let w (y : ℝ) := ENNReal.ofReal (z y)
  have hw : AEMeasurable w (volume.restrict (Ioc s t)) := hi.aemeasurable.restrict.ennreal_ofReal
  have hw' : ∀ᵐ y ∂volume.restrict (Ioc s t), w y < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hh : (fun y => (w y).toReal • f y) =ᵐ[volume.restrict (Ioc s t)] fun y => f y * z y := by
    filter_upwards [ae_restrict_of_ae hn] with y hy
    simp only [w, ENNReal.toReal_ofReal hy, smul_eq_mul, mul_comm]
  unfold IntegrableOn at hf
  rw [h.restrict_eq hi hn hp hs ht] at hf ⊢
  exact ⟨((integrable_withDensity_iff_integrable_smul₀' hw hw').mp hf).congr hh,
    (integral_withDensity_eq_integral_toReal_smul₀ hw hw' f).trans (integral_congr_ae hh)⟩
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private theorem sun_axis_triangle {f : ℝ → ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {s t : ℝ} (hst : s ≤ t) (hf : IntervalIntegrable f volume s t) :
    IntegrableOn (fun y => ∫ x in s..y, f x) (Ioc s t) μ ∧
    (∫ x in s..t, f x * μ.real (Ioc x t)) = ∫ y in Ioc s t, (∫ x in s..y, f x) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc s t)
  let ρ := μ.restrict (Ioc s t)
  have : IsFiniteMeasure ρ := by
    unfold ρ
    exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let D := {p : ℝ × ℝ | p.1 < p.2}
  let F := D.indicator (fun p : ℝ × ℝ => f p.1 * (1:ℝ))
  have hm : MeasurableSet D := measurableSet_lt measurable_fst measurable_snd
  have hf' : Integrable f ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hf
  have hz : Integrable (fun _ : ℝ => (1:ℝ)) ρ := integrable_const _
  have hF : Integrable F (ν.prod ρ) := (hf'.mul_prod hz).indicator hm
  have hx : (fun x => ∫ y, F (x,y) ∂ρ) =ᵐ[ν] fun x => f x * μ.real (Ioc x t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := s) (b := t))]
      with x hx
    have hc : Ioi x ∩ Ioc s t = Ioc x t := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1.trans h.1, h.2⟩⟩
    change (∫ y in Ioc s t, (Ioi x).indicator (fun _ => f x * (1:ℝ)) y ∂μ) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hc, setIntegral_const, smul_eq_mul, mul_one, mul_comm]
  have hy : (fun y => ∫ x, F (x,y) ∂ν) =ᵐ[ρ] fun y => ∫ x in s..y, f x := by
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioc (a := s) (b := t))]
      with y hy
    have hc : Iio y ∩ Ioc s t = Ioo s y := by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hy.2⟩⟩
    change (∫ x in Ioc s t, (Iio y).indicator (fun v => f v * (1:ℝ)) x) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hc, restrict_Ioo_eq_restrict_Ioc, intervalIntegral.integral_of_le hy.1.le]
    simp only [mul_one]
  refine ⟨hF.integral_prod_right.congr hy, ?_⟩
  rw [intervalIntegral.integral_of_le hst]
  exact (integral_congr_ae hx).symm.trans
    ((integral_integral_swap (f := fun x y => F (x,y)) hF).trans (integral_congr_ae hy))
theorem sun_axis_parts {J f u : ℝ → ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {s t : ℝ} (hu : Continuous u) (hst : s ≤ t) (hf : IntervalIntegrable f volume s t)
    (hJ : ∀ y, (∫ x in s..y, f x) = J y - J s)
    (hp : ∀ x ∈ Icc s t, μ.real (Ioc x t) = u x - u t) :
    (∫ y in s..t, f y * u y) = J t * u t - J s * u s + ∫ y in Ioc s t, J y ∂μ := by
  obtain ⟨hi, he⟩ := sun_axis_triangle (μ := μ) hst hf
  have : IsFiniteMeasure (μ.restrict (Ioc s t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hl : (∫ x in s..t, f x * μ.real (Ioc x t)) =
      ∫ x in s..t, f x * u x - f x * u t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro x hx
    change f x * μ.real (Ioc x t) = f x * u x - f x * u t
    rw [hp x hx, mul_sub]
  rw [hl, intervalIntegral.integral_sub (hf.mul_continuousOn hu.continuousOn) (hf.mul_const _),
    intervalIntegral.integral_mul_const, hJ t] at he
  have hr : (∫ y in Ioc s t, J y ∂μ) =
      ∫ y in Ioc s t, ((∫ x in s..y, f x) + J s) ∂μ := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change J y = (∫ x in s..y, f x) + J s
    rw [hJ y, sub_add_cancel]
  rw [hr, integral_add hi (integrable_const (J s)), setIntegral_const, smul_eq_mul,
    hp s ⟨le_rfl, hst⟩]
  linear_combination he
private theorem sun_axis_H_int {K : ℝ → ℝ} (hK : ∀ a b, IntervalIntegrable K volume a b)
    (x s t : ℝ) :
    IntervalIntegrable (fun y => K (x-y)) volume s t ∧
    IntervalIntegrable (fun y => K (x+y)) volume s t := by
  constructor
  · simpa only [sub_sub_cancel] using (hK (x-s) (x-t)).comp_sub_left x
  · simpa only [add_sub_cancel_right] using (hK (s+x) (t+x)).comp_add_left x
theorem sun_axis_kernel_diff {K : ℝ → ℝ} (hK : ∀ a b, IntervalIntegrable K volume a b)
    (s t l r : ℝ) :
    (∫ y in s..t, (K (l-y)+K (l+y)) - (K (r-y)+K (r+y))) =
      (∫ x in l..r, K (x-t)-K (x+t)) - (∫ x in l..r, K (x-s)-K (x+s)) := by
  have hl := sun_axis_H_int hK l s t
  have hr := sun_axis_H_int hK r s t
  have hm (y : ℝ) : IntervalIntegrable (fun x => K (x-y)) volume l r := by
    simpa only [sub_add_cancel] using (hK (l-y) (r-y)).comp_sub_right y
  have hp (y : ℝ) : IntervalIntegrable (fun x => K (x+y)) volume l r := by
    simpa only [add_sub_cancel_right] using (hK (l+y) (r+y)).comp_add_right y
  let V (b : ℝ) := ∫ x in (0:ℝ)..b, K x
  have hv (a b : ℝ) : (∫ x in a..b, K x) = V b - V a := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hK 0 a) (hK a b)
  rw [intervalIntegral.integral_sub (hl.1.add hl.2) (hr.1.add hr.2),
    intervalIntegral.integral_add hl.1 hl.2, intervalIntegral.integral_add hr.1 hr.2,
    intervalIntegral.integral_sub (hm t) (hp t), intervalIntegral.integral_sub (hm s) (hp s)]
  simp only [intervalIntegral.integral_comp_sub_left K, intervalIntegral.integral_comp_add_left K,
    intervalIntegral.integral_comp_sub_right K, intervalIntegral.integral_comp_add_right K, hv]
  ring
theorem sun_axis_primitive {K u : ℝ → ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {s t : ℝ}
    (hK : ∀ a b, IntervalIntegrable K volume a b) (hu : Continuous u)
    (hprim : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      μ.real (Ioc a b) = u a - u b)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) (l r : ℝ) :
    (∫ y in s..t, (K (l-y)+K (l+y))*u y) - (∫ y in s..t, (K (r-y)+K (r+y))*u y) =
      (∫ x in l..r, K (x-t)-K (x+t))*u t - (∫ x in l..r, K (x-s)-K (x+s))*u s +
      (∫ y in Ioc s t, (∫ x in l..r, K (x-y)-K (x+y)) ∂μ) := by
  have hl := sun_axis_H_int hK l s t
  have hr := sun_axis_H_int hK r s t
  have hL := hl.1.add hl.2
  have hR := hr.1.add hr.2
  rw [← intervalIntegral.integral_sub (hL.mul_continuousOn hu.continuousOn)
    (hR.mul_continuousOn hu.continuousOn)]
  simp only [← sub_mul]
  exact sun_axis_parts (J := fun y => ∫ x in l..r, K (x-y)-K (x+y))
    hu hst (hL.sub hR) (fun y => sun_axis_kernel_diff hK s y l r)
    (fun x hx => hprim x t (hs.trans hx.1) hx.2 ht)
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
noncomputable def sunDX (x y : ℝ) : ℝ := sunK (x-y) - sunK (x+y)
theorem sunK_intervalIntegrable (a b : ℝ) : IntervalIntegrable sunK volume a b := by
  refine sunK_periodic.intervalIntegrable₀ Real.two_pi_pos.ne' ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le]
  have hi : IntegrableOn (fun x => sunK (0-x)) (Ico (0:ℝ) (2*Real.pi)) :=
    (sunK_row_memLp 0).integrable one_le_two
  simpa only [zero_sub, sunK_neg] using hi
private theorem sunDX_as_rows (x y : ℝ) :
    sunDX x y = sunK (y-x) - sunK (-y-x) := by
  rw [sunDX, show y-x = -(x-y) by ring, show -y-x = -(x+y) by ring,
    sunK_neg, sunK_neg]
private theorem sunDX_subset : Ioc (0:ℝ) Real.pi ⊆ Ico (0:ℝ) (2*Real.pi) :=
  fun _ hx => ⟨hx.1.le, by linarith only [hx.2, Real.pi_pos]⟩
theorem sunDX_column (y : ℝ) :
    IntegrableOn (fun x => sunDX x y) (Ioc (0:ℝ) Real.pi) := by
  have hi (t : ℝ) : IntegrableOn (fun x => sunK (t-x)) (Ico (0:ℝ) (2*Real.pi)) :=
    (sunK_row_memLp t).integrable one_le_two
  simp only [sunDX_as_rows]
  exact ((hi y).mono_set sunDX_subset).sub ((hi (-y)).mono_set sunDX_subset)
private theorem sunDX_column_norm (y : ℝ) :
    (∫ x in Ico (0:ℝ) (2*Real.pi), ‖sunK (y-x)‖) =
      ∫ x in Ico (0:ℝ) (2*Real.pi), ‖sunK x‖ := by
  let f (t : ℝ) := ‖sunK t‖
  have hp : Function.Periodic f (2*Real.pi) := by
    intro t
    unfold f
    rw [sunK_periodic t]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*Real.pi) f y
  rw [sub_zero, show (∫ x in y-2*Real.pi..y, f x) = ∫ x in (0:ℝ)..2*Real.pi, f x by
    simpa only [sub_add_cancel, zero_add] using hp.intervalIntegral_add_eq (y-2*Real.pi) 0,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at h
  exact h
private theorem sunDX_kernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun p : ℝ × ℝ => sunK (g p.2-p.1))
      ((volume.restrict (Ico (0:ℝ) (2*Real.pi))).prod μ) := by
  have hm : Measurable (fun p : ℝ × ℝ => sunK (g p.2-p.1)) :=
    sunK_measurable.comp ((hg.comp measurable_snd).sub measurable_fst)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun y => (sunK_row_memLp (g y)).integrable one_le_two
  · simp only [sunDX_column_norm]
    exact integrable_const _
theorem sunDX_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ => sunDX p.1 p.2)
      ((volume.restrict (Ioc (0:ℝ) Real.pi)).prod μ) := by
  have h := (sunDX_kernel μ (g := fun y => y) measurable_id).sub
    (sunDX_kernel μ (g := fun y => -y) measurable_id.neg)
  simp only [sunDX_as_rows]
  exact h.mono_measure (Measure.prod_mono (Measure.restrict_mono sunDX_subset le_rfl) le_rfl)
theorem sunDX_fubini (μ : Measure ℝ) [IsFiniteMeasure μ] {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Real.pi) :
    (∫ x in l..r, (∫ y, sunDX x y ∂μ)) =
      ∫ y, (∫ x in l..r, sunK (x-y) - sunK (x+y)) ∂μ := by
  have hs : Ioc l r ⊆ Ioc (0:ℝ) Real.pi :=
    fun _ hx => ⟨hl.trans_lt hx.1, hx.2.trans hr⟩
  have hi : Integrable (Function.uncurry sunDX) ((volume.restrict (Ioc l r)).prod μ) :=
    (sunDX_integrable μ).mono_measure
      (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
  simp only [intervalIntegral.integral_of_le hlr]
  exact integral_integral_swap hi
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
private theorem sun_polar_disk_bin (E : Set ℝ) (x : ℝ) :
    diskDensity E x = 0 ∨ diskDensity E x = 1 := by
  by_cases h : toIcoMod Real.two_pi_pos 0 x ∈ E <;> simp [diskDensity, h]
private theorem sun_polar_disk_int {E : Set ℝ} (hs : E ⊆ (Ico (0:ℝ) (2*Real.pi))) (hm : MeasurableSet E)
    (w : ℝ → ℝ) : (∫ x, diskDensity E x * w x ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = ∫ x in E, w x := by
  have H := diskDensity_mul_integral hs hm w
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at H
  exact H
private theorem sun_polar_occupied {α : ℝ} {E : Set ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hs : E ⊆ (Ico (0:ℝ) (2*Real.pi))) (hm : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2*Real.pi*α))
    (hc : Continuous g) (hg : Function.Periodic g (2*Real.pi)) (θ : ℝ) :
    ∃ D : Set ℝ, D ⊆ (Ico (0:ℝ) (2*Real.pi)) ∧ MeasurableSet D ∧ volume D = ENNReal.ofReal (2*Real.pi*α) ∧
      ∀ x ∈ (Ico (0:ℝ) (2*Real.pi)), x ∉ D →
        sunSwap θ (fun t => diskDensity E t * g t) (fun t => diskDensity E t * g t) x = 0 := by
  let p (x : ℝ) := diskDensity E x * g x
  let d := sunSwap θ p (diskDensity E)
  let D := ((Ico (0:ℝ) (2*Real.pi))) ∩ {x | d x = 1}
  have hp : Function.Periodic p (2*Real.pi) := (diskDensity_periodic E).mul hg
  have hpm : Measurable p := (sun_disk_measurable hm).mul hc.measurable
  have hd : Measurable d := sunSwap_measurable θ hpm (sun_disk_measurable hm)
  have hD : MeasurableSet D :=
    measurableSet_Ico.inter (measurableSet_eq_fun hd measurable_const)
  have hsub : D ⊆ (Ico (0:ℝ) (2*Real.pi)) := inter_subset_left
  have hbin (x : ℝ) : d x = 0 ∨ d x = 1 := by
    obtain ⟨t,ht⟩ := sunSwap_point θ p x
    unfold d
    rw [ht]
    exact sun_polar_disk_bin E t
  have hd' : EqOn d (D.indicator (fun _ => (1:ℝ))) ((Ico (0:ℝ) (2*Real.pi))) := by
    intro x hx
    by_cases h : d x = 1
    · rw [indicator_of_mem (show x ∈ D from ⟨hx,h⟩)]
      exact h
    · rw [indicator_of_notMem (show x ∉ D from fun h' => h h'.2)]
      exact (hbin x).resolve_right h
  have hi : Integrable d (volume.restrict ((Ico (0:ℝ) (2*Real.pi)))) := by
    refine (integrable_const (μ := (volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) (1:ℝ)).mono_nonneg hd.aestronglyMeasurable
      (Eventually.of_forall ?_) (Eventually.of_forall ?_)
    · intro x
      change 0 ≤ d x
      rcases hbin x with h|h <;> norm_num [h]
    · intro x
      change d x ≤ 1
      rcases hbin x with h|h <;> norm_num [h]
  have he : (∫ x, d x ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = 2*Real.pi*α := by
    have H := diskDensity_integral hs hm hv hα
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at H
    exact (sunSwap_integral θ hp (diskDensity_periodic E)
      ((intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mp
        (diskDensity_integrable hm _ _)) hi).trans H
  rw [setIntegral_congr_fun measurableSet_Ico hd', setIntegral_indicator hD,
    inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul, mul_one] at he
  refine ⟨D, hsub, hD, ?_, ?_⟩
  · have hb : volume ((Ico (0:ℝ) (2*Real.pi))) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have hfin : volume D ≠ ⊤ := ((measure_mono hsub).trans_lt hb).ne
    rw [← he, ofReal_measureReal hfin]
  · intro x hx hn
    obtain ⟨t,ht⟩ := sunSwap_point θ p x
    have hn' : diskDensity E t ≠ 1 := fun ht' => hn ⟨hx, (ht (diskDensity E)).trans ht'⟩
    change sunSwap θ p p x = 0
    rw [ht]
    unfold p
    rw [(sun_polar_disk_bin E t).resolve_right hn', zero_mul]
private theorem sun_polar_restrict {D : Set ℝ} (hs : D ⊆ (Ico (0:ℝ) (2*Real.pi))) (hm : MeasurableSet D)
    {f : ℝ → ℝ} (hz : ∀ x ∈ (Ico (0:ℝ) (2*Real.pi)), x ∉ D → f x = 0) :
    (∫ x, f x ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = ∫ x in D, f x := by
  have he : EqOn f (D.indicator f) ((Ico (0:ℝ) (2*Real.pi))) := by
    intro x hx
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hz x hx h]
  rw [setIntegral_congr_fun measurableSet_Ico he, setIntegral_indicator hm,
    inter_eq_self_of_subset_right hs]
private theorem sun_polar_supported_bound {α k : ℝ} (hd : SunDualBound α k)
    {D : Set ℝ} (hs : D ⊆ (Ico (0:ℝ) (2*Real.pi))) (hm : MeasurableSet D)
    (hv : volume D = ENNReal.ofReal (2*Real.pi*α))
    {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) (hz : ∀ x ∈ (Ico (0:ℝ) (2*Real.pi)), x ∉ D → q x = 0)
    (hmean : (∫ x, q x ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = 0) (hunit : (∫ x, q x ^ 2 ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = 1) :
    (∫ x, q x * (∫ y, sunK (x-y) * q y ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) ≤ k := by
  rw [sun_polar_restrict hs hm hz] at hmean
  rw [sun_polar_restrict hs hm (f := fun x => q x ^ 2)
    (fun x hx hn => by simp [hz x hx hn])] at hunit
  have hinner (x : ℝ) : (∫ y, sunK (x-y) * q y ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = ∫ y in D, sunK (x-y) * q y :=
    sun_polar_restrict hs hm (f := fun y => sunK (x-y) * q y)
      (fun y hy hn => by simp [hz y hy hn])
  simp_rw [hinner]
  rw [sun_polar_restrict hs hm (f := fun x => q x * (∫ y in D, sunK (x-y) * q y))
    (fun x hx hn => by simp [hz x hx hn])]
  exact hd D hs hm hv q hq hmean hunit
theorem sun_polar_max_of_dual {α k c : ℝ} {E : Set ℝ} {g : ℝ → ℝ}
    (hd : SunDualBound α k) (hα : 0 < α) (hs : E ⊆ (Ico (0:ℝ) (2*Real.pi))) (hm : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2*Real.pi*α)) (h : SunCentered E k c g) :
    SunPolarMax (fun x => diskDensity E x * g x) := by
  let p (x : ℝ) := diskDensity E x * g x
  have hp : Function.Periodic p (2*Real.pi) := (diskDensity_periodic E).mul h.periodic
  have hpm : Measurable p := (sun_disk_measurable hm).mul h.continuous.measurable
  have hLp : MemLp p 2 (volume.restrict ((Ico (0:ℝ) (2*Real.pi)))) := sun_disk_memLp hm h.continuous
  have hi : IntegrableOn g E := h.continuous.integrableOn_Icc.mono_set
    (hs.trans Ico_subset_Icc_self)
  have hj : IntegrableOn (fun x => g x ^ 2) E :=
    (h.continuous.pow 2).integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self)
  have hmean : (∫ x, p x ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = 0 := (sun_polar_disk_int hs hm g).trans h.mean
  have hunit : (∫ x, p x ^ 2 ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = 1 := by
    have he (x : ℝ) : p x ^ 2 = diskDensity E x * g x ^ 2 := by
      unfold p
      rcases sun_polar_disk_bin E x with h'|h' <;> simp [h']
    simp_rw [he]
    exact (sun_polar_disk_int hs hm (fun x => g x ^ 2)).trans h.unit
  have henergy : (∫ x, p x * (∫ y, sunK (x-y) * p y ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = k := by
    have he (x : ℝ) : p x * (∫ y, sunK (x-y) * p y ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) =
        diskDensity E x * (k * g x ^ 2 - c * g x) := by
      have hh : (∫ y, sunK (x-y) * p y ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi))))) = k * g x - c := by
        have H : k * g x = c + ∫ y, sunK (x-y) * p y ∂(volume.restrict ((Ico (0:ℝ) (2*Real.pi)))) := h.full hs hm x
        rw [H]
        ring
      rw [hh]
      unfold p
      ring
    simp_rw [he]
    rw [sun_polar_disk_int hs hm (fun x => k * g x ^ 2 - c * g x),
      integral_sub (hj.const_mul k) (hi.const_mul c), integral_const_mul, integral_const_mul,
      h.mean, h.unit, mul_zero, mul_one, sub_zero]
  change SunPolarMax p
  intro θ
  rw [sunSwap_energy θ hpm hp hLp, sun_polar_energy_eq hpm hp hLp θ, henergy]
  obtain ⟨D,hD,hme,hv',hz⟩ := sun_polar_occupied hα hs hm hv h.continuous h.periodic θ
  have hq := sunSwap_memLp θ hpm hp hLp
  exact sun_polar_supported_bound hd hD hme hv' hq hz
    ((sunSwap_integral θ hp hp (hLp.integrable one_le_two) (hq.integrable one_le_two)).trans hmean)
    ((sunSwap_sq_integral θ hpm hp hLp).trans hunit)
theorem SunCentered.axis_of_dual {α k c : ℝ} {E : Set ℝ} {g : ℝ → ℝ}
    (h : SunCentered E k c g) (hd : SunDualBound α k) (hα : 0 < α)
    (hs : E ⊆ (Ico (0:ℝ) (2*Real.pi))) (hm : MeasurableSet E) (hv : volume E = ENNReal.ofReal (2*Real.pi*α)) :
    ∃ β : ℝ, (∀ x, g (-x+β) = g (x+β)) ∧
      StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi) := by
  have hmax := sun_polar_max_of_dual hd hα hs hm hv h
  have hsign := sun_sign_of_polar ((sun_disk_measurable hm).mul h.continuous.measurable)
    ((diskDensity_periodic E).mul h.periodic) (sun_disk_memLp hm h.continuous) hmax
  exact sun_axis_of_order h.continuous h.periodic h.nonconstant (h.order hs hm hsign)
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
noncomputable def sunDropField (μ : Measure ℝ) (a b τ x : ℝ) : ℝ :=
  (∫ y in Ioc (0:ℝ) a, sunDX x y ∂μ) +
  (∫ y in Ioc (Real.pi-b) Real.pi, sunDX x y ∂μ) +
  τ * (sunDX x a + sunDX x (Real.pi-b))
noncomputable def sunDropSlope (μ : Measure ℝ) (a b τ k : ℝ) : ℝ → ℝ :=
  (Ioc (0:ℝ) Real.pi).indicator (fun x => sunDropField μ a b τ x / k)
theorem sunDropSlope_eq (μ : Measure ℝ) (a b τ : ℝ) {k x : ℝ}
    (hk : 0 < k) (hx : x ∈ Ioc (0:ℝ) Real.pi) :
    k * sunDropSlope μ a b τ k x = sunDropField μ a b τ x := by
  rw [sunDropSlope, indicator_of_mem hx, ← mul_div_assoc, mul_div_cancel_left₀ _ hk.ne']
local instance sunDropFinite (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (s t : ℝ) :
    IsFiniteMeasure (μ.restrict (Ioc s t)) :=
  isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
private theorem sunDropField_part (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (s t : ℝ) :
    IntegrableOn (fun x => ∫ y in Ioc s t, sunDX x y ∂μ) (Ioc (0:ℝ) Real.pi) :=
  (sunDX_integrable (μ.restrict (Ioc s t))).integral_prod_left
theorem sunDropSlope_integrable (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (a b τ k : ℝ) :
    Integrable (sunDropSlope μ a b τ k) := by
  have hf : IntegrableOn (sunDropField μ a b τ) (Ioc (0:ℝ) Real.pi) :=
    ((sunDropField_part μ 0 a).add (sunDropField_part μ (Real.pi-b) Real.pi)).add
      (((sunDX_column a).add (sunDX_column (Real.pi-b))).const_mul τ)
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (Integrable.div_const hf k)
private theorem sunDropField_pos {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) Real.pi)
    (hy : y ∈ Ioo (0:ℝ) Real.pi) (hne : x ≠ y) : 0 ≤ sunDX x y := by
  rw [sunDX, sunK_sub_add hx hy hne]
  exact (sunD_pos hx.1 hx.2 hy.1 hy.2 hne).le
theorem sunDropSlope_nonneg (μ : Measure ℝ) [NullSingletonClass μ] {a b τ k : ℝ}
    (ha : a ∈ Ioo (0:ℝ) Real.pi) (hb : Real.pi-b ∈ Ioo (0:ℝ) Real.pi)
    (hτ : 0 < τ) (hk : 0 < k) :
    ∀ᵐ x, 0 ≤ sunDropSlope μ a b τ k x := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) Real.pi,
    Measure.ae_ne volume a, Measure.ae_ne volume (Real.pi-b)] with x hxπ hxa hxb
  by_cases hx : x ∈ Ioc (0:ℝ) Real.pi
  · have hx' : x ∈ Ioo (0:ℝ) Real.pi := ⟨hx.1, lt_of_le_of_ne hx.2 hxπ⟩
    have hu (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ Real.pi) :
        0 ≤ ∫ y in Ioc s t, sunDX x y ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioc (a := s) (b := t)),
        ae_restrict_of_ae (Measure.ae_ne μ Real.pi), ae_restrict_of_ae (Measure.ae_ne μ x)]
        with y hy hyπ hyx
      exact sunDropField_pos hx' ⟨hs.trans_lt hy.1, lt_of_le_of_ne (hy.2.trans ht) hyπ⟩ hyx.symm
    rw [sunDropSlope, indicator_of_mem hx, sunDropField]
    exact div_nonneg (add_nonneg
      (add_nonneg (hu 0 a le_rfl ha.2.le) (hu _ Real.pi hb.1.le le_rfl))
      (mul_nonneg hτ.le (add_nonneg (sunDropField_pos hx' ha hxa) (sunDropField_pos hx' hb hxb))))
      hk.le
  · simp [sunDropSlope, hx]
theorem sunDropSlope_integral (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (a b τ : ℝ)
    {k l r : ℝ} (hk : 0 < k) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Real.pi) :
    k * (∫ x in l..r, sunDropSlope μ a b τ k x) =
      (∫ y in Ioc (0:ℝ) a, (∫ x in l..r, sunK (x-y) - sunK (x+y)) ∂μ) +
      (∫ y in Ioc (Real.pi-b) Real.pi, (∫ x in l..r, sunK (x-y) - sunK (x+y)) ∂μ) +
      τ * ((∫ x in l..r, sunK (x-a) - sunK (x+a)) +
        (∫ x in l..r, sunK (x-(Real.pi-b)) - sunK (x+(Real.pi-b)))) := by
  have hs : Ioc l r ⊆ Ioc (0:ℝ) Real.pi :=
    fun _ hx => ⟨hl.trans_lt hx.1, hx.2.trans hr⟩
  have he : k * (∫ x in l..r, sunDropSlope μ a b τ k x) =
      ∫ x in l..r, sunDropField μ a b τ x := by
    rw [intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hlr,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := r))]
      with x hx using sunDropSlope_eq μ a b τ hk (hs hx)
  have hi (s t : ℝ) : IntervalIntegrable (fun x => ∫ y in Ioc s t, sunDX x y ∂μ) volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
      ((sunDropField_part μ s t).mono_set hs)
  have hj (y : ℝ) : IntervalIntegrable (fun x => sunDX x y) volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr ((sunDX_column y).mono_set hs)
  rw [he]
  unfold sunDropField
  rw [intervalIntegral.integral_add ((hi 0 a).add (hi (Real.pi-b) Real.pi))
        (((hj a).add (hj (Real.pi-b))).const_mul τ),
      intervalIntegral.integral_add (hi 0 a) (hi (Real.pi-b) Real.pi),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hj a) (hj (Real.pi-b)),
      sunDX_fubini (μ.restrict (Ioc 0 a)) hl hlr hr,
      sunDX_fubini (μ.restrict (Ioc (Real.pi-b) Real.pi)) hl hlr hr]
  rfl
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
theorem SunAxisProfile.slope_primitive {a b τ k c : ℝ} {u : ℝ → ℝ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (h : SunAxisProfile a b τ k c u) (hd : SunDrop u μ) :
    ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi →
      (∫ x in l..r, sunDropSlope μ a b τ k x) = u l-u r := by
  intro l r hl hlr hr
  have ha := h.width.trans_le h.order
  have h₀ : (∫ x in l..r, sunK (x-0)-sunK (x+0)) = 0 := by simp
  have he (x : ℝ) : sunK (x+Real.pi) = sunK (x-Real.pi) := by
    rw [show x+Real.pi = x-Real.pi+2*Real.pi by ring, sunK_periodic (x-Real.pi)]
  have hπ : (∫ x in l..r, sunK (x-Real.pi)-sunK (x+Real.pi)) = 0 := by simp [he]
  have h₁ := sun_axis_primitive (μ := μ) sunK_intervalIntegrable h.continuous hd
    (le_refl 0) ha.le (by linarith only [h.width, h.separated]) l r
  have h₂ := sun_axis_primitive (μ := μ) (s := Real.pi-b) (t := Real.pi)
    sunK_intervalIntegrable h.continuous hd (by linarith only [ha, h.separated])
    (sub_le_self _ h.width.le) le_rfl l r
  rw [h.left, h₀] at h₁
  rw [h.right, hπ] at h₂
  apply mul_left_cancel₀ h.scale.ne'
  rw [sunDropSlope_integral μ a b τ h.scale hl hlr hr, mul_sub k (u l), h.potential l, h.potential r]
  symm
  linear_combination h₁ + h₂
end SteklovOdd

namespace SteklovOdd
open Set Filter MeasureTheory
variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
variable {u : ℝ → ℝ} {a b τ k : ℝ}
private theorem sunDX_rows (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) Real.pi),
      IntegrableOn (sunDX x) (Ioc (0:ℝ) Real.pi) ν := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have : IsFiniteMeasure (ν.restrict (Ioc (0:ℝ) Real.pi)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact (sunDX_integrable (ν.restrict (Ioc (0:ℝ) Real.pi))).prod_right_ae
private theorem sunDX_ae {x : ℝ} (hx : x ∈ Ioo (0:ℝ) Real.pi) (z : ℝ → ℝ) :
    (fun y => sunDX x y * z y) =ᵐ[volume.restrict (Ioc (0:ℝ) Real.pi)]
      (fun y => sunD x y * z y) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
    ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
  exact congrArg (· * z y) (sunK_sub_add hx hy hne.symm)
private theorem sun_row_extend {z : ℝ → ℝ} {x : ℝ}
    (hi : IntegrableOn (fun y => sunD x y * z y) (Ioc (0:ℝ) Real.pi))
    (hz : ∀ y, y ∉ Ioc (0:ℝ) Real.pi → z y = 0) :
    ∀ l r, IntervalIntegrable (fun y => sunD x y * z y) volume l r := by
  have he : (Ioc (0:ℝ) Real.pi).indicator (fun y => sunD x y * z y) =
      fun y => sunD x y * z y := by
    funext y
    by_cases h : y ∈ Ioc (0:ℝ) Real.pi
    · exact indicator_of_mem h _
    · simp [h, hz y h]
  have hi' := (integrable_indicator_iff measurableSet_Ioc).mpr hi
  rw [he] at hi'
  exact fun _ _ => hi'.intervalIntegrable
theorem SunDrop.rows (h : SunDrop u μ) (ha : a ∈ Ioo (0:ℝ) Real.pi)
    (hb : Real.pi-b ∈ Ioo (0:ℝ) Real.pi) (hk : 0 < k)
    (hi : Integrable (sunDropSlope μ a b τ k))
    (hn : ∀ᵐ y, 0 ≤ sunDropSlope μ a b τ k y)
    (hp : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi →
      (∫ x in l..r, sunDropSlope μ a b τ k x) = u l-u r) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) Real.pi),
      SunLogRow (a-b) a τ k (sunDropSlope μ a b τ k) x := by
  let z := sunDropSlope μ a b τ k
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
    sunDX_rows μ, ae_restrict_of_ae (Measure.ae_ne volume a),
    ae_restrict_of_ae (Measure.ae_ne volume (Real.pi-b))] with x hx hx' hxa hxb
  have he := sunDX_ae hx z
  have hD := (h.transfer hi hn hp (s := 0) (t := Real.pi) le_rfl le_rfl hx').1
  have hfull : IntegrableOn (fun y => sunD x y * z y) (Ioc (0:ℝ) Real.pi) :=
    Integrable.congr hD he
  have hz (y : ℝ) (hy : y ∉ Ioc (0:ℝ) Real.pi) : z y = 0 := by
    unfold z sunDropSlope
    exact indicator_of_notMem hy _
  have part (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) :
      (∫ y in Ioc s t, sunDX x y ∂μ) = ∫ y in s..t, sunD x y * z y := by
    have hsub : Ioc s t ⊆ Ioc (0:ℝ) Real.pi :=
      fun _ hy => ⟨hs.trans_lt hy.1, hy.2.trans ht⟩
    rw [intervalIntegral.integral_of_le hst, (h.transfer hi hn hp hs ht (hx'.mono_set hsub)).2]
    exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  refine ⟨sun_row_extend hfull hz, ?_⟩
  have hra : sunR (a-b) a = Real.pi-b := by unfold sunR; ring
  have h₁ : sunDX x a = sunD x a := sunK_sub_add hx ha hxa
  have h₂ : sunDX x (Real.pi-b) = sunD x (Real.pi-b) := sunK_sub_add hx hb hxb
  rw [hra, sunDropSlope_eq μ a b τ hk ⟨hx.1, hx.2.le⟩, sunDropField,
    part 0 a le_rfl ha.1.le ha.2.le, part (Real.pi-b) Real.pi hb.1.le hb.2.le le_rfl, h₁, h₂]
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
theorem SunAxisProfile.toArcEquations {a b τ k c : ℝ} {u : ℝ → ℝ}
    (h : SunAxisProfile a b τ k c u) : ∃ z, SunArcEquations (a-b) a τ k u z := by
  obtain ⟨μ, hlf, hatom, hd⟩ := sun_drop_exists h.continuous h.monotone.antitoneOn
  have ha : a ∈ Ioo (0:ℝ) Real.pi :=
    ⟨h.width.trans_le h.order, by linarith only [h.width, h.separated]⟩
  have hb : Real.pi-b ∈ Ioo (0:ℝ) Real.pi :=
    ⟨by linarith only [ha.1, h.separated], by linarith only [h.width]⟩
  have hi := sunDropSlope_integrable μ a b τ k
  have hn := sunDropSlope_nonneg μ ha hb h.threshold h.scale
  have hp := h.slope_primitive hd
  exact ⟨sunDropSlope μ a b τ k, h.equations (fun _ _ => hi.intervalIntegrable) hp
    (ae_restrict_of_ae hn) (hd.rows ha hb h.scale hi hn hp)⟩
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
def Admissible (α : ℝ) (Γ : Set ℝ) : Prop :=
  Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet Γ ∧
    volume Γ = ENNReal.ofReal (2 * Real.pi * α)
theorem admissible_symArcs {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) : Admissible α (symArcs α m) :=
  ⟨fun _ hx => hx.1, measurableSet_symArcs _ _, volume_symArcs ha hm⟩
def CX_SUN_1 : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1,
    ∀ Γ, Admissible α Γ →
      steklovEig 1 (symArcs α 2) ≤ steklovEig 1 Γ
def CX_SUN_1_RIGID : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible t E →
    steklovEig 1 E = steklovEig 1 (symArcs t 2) →
      ∃ β : ℝ, volume (E \ rotSet β (symArcs t 2)) = 0 ∧
        volume (rotSet β (symArcs t 2) \ E) = 0
def CX_SUN_1_FULL : Prop := CX_SUN_1 ∧ CX_SUN_1_RIGID
theorem sun_first_lower_of_windows {Γ : Set ℝ} {α β : ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (he : SunArcMoments Γ (Real.pi*α/2) (Real.pi*α/2) β) :
    steklovEig 1 (symArcs α 2) ≤ steklovEig 1 Γ := by
  have hs := admissible_symArcs (m := 2) ha (Nat.succ_pos 1)
  have hv : 0 < ENNReal.ofReal (2 * Real.pi * α) :=
    ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
  apply (first_lower_iff_centered had.1 had.2.1 (hv.trans_eq had.2.2.symm)).mpr
  intro p hz
  obtain ⟨q, hq, hE⟩ := sun_rotate_trial p β
  have hc := (analyticOnNhd_trigEval p).continuous
  have hp := trigEval_periodic p
  have hzero : (∫ x in symArcs α 2, trigEval q x) = 0 := by
    rw [sun_arc_transfer had.1 had.2.1 ha he _ hc hp] at hz
    simpa only [hq] using hz
  have hmass : bdryL2 Γ p = bdryL2 (symArcs α 2) q := by
    have hh := sun_arc_transfer had.1 had.2.1 ha he (fun x => (trigEval p x)^2)
      (hc.pow 2) (fun x => congrArg (fun r : ℝ => r^2) (hp x))
    simpa only [bdryL2, hq] using hh
  rw [hmass, ← hE]
  exact first_mul_mass_le hs.1 hs.2.1 (hv.trans_eq hs.2.2.symm) q hzero
def SunFirstAttainment : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ E, Admissible α E ∧
    ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ
def SunFirstStationarity : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible α E →
    (∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) →
    ∃ a b β τ k : ℝ, ∃ u z : ℝ → ℝ, a + b = Real.pi * α ∧
      SunArcMoments E a b β ∧ SunArcSystem (a-b) a τ k u z
theorem sun_windows_of_stationarity (h : SunFirstStationarity)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {E : Set ℝ} (had : Admissible α E)
    (hle : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ β : ℝ, SunArcMoments E (Real.pi*α/2) (Real.pi*α/2) β := by
  obtain ⟨a, b, β, τ, k, u, z, hlen, hm, hs⟩ := h α ha E had hle
  obtain ⟨ha', hb'⟩ := hs.equal_widths hlen
  rw [ha', hb'] at hm
  exact ⟨β, hm⟩
theorem sun_full_of_stationarity (hex : SunFirstAttainment) (hst : SunFirstStationarity) :
    CX_SUN_1_FULL := by
  have hl : CX_SUN_1 := by
    intro α ha Γ had
    obtain ⟨E, hE, hle⟩ := hex α ha
    obtain ⟨β, hw⟩ := sun_windows_of_stationarity hst ha hE hle
    exact (sun_first_lower_of_windows ha hE hw).trans (hle Γ had)
  refine ⟨hl, ?_⟩
  intro α ha Γ had he
  have hle : ∀ E, Admissible α E → steklovEig 1 Γ ≤ steklovEig 1 E :=
    fun E hE => he.le.trans (hl α ha E hE)
  obtain ⟨β, hw⟩ := sun_windows_of_stationarity hst ha had hle
  exact sun_arc_rotation had.1 had.2.1 had.2.2 ha hw
def SunFirstProfiles : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible α E →
    (∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) →
    ∃ a b β τ k : ℝ, ∃ u z : ℝ → ℝ, a + b = Real.pi * α ∧
      SunArcMoments E a b β ∧ SunArcEquations (a-b) a τ k u z ∧
      k * steklovEig 1 E = Real.pi ∧
      SunOddIntegrable (a-b) a (sunNeg (sunSlopeDiff (a-b) z)) ∧
      SunSineExhaustion (a-b) a (sunNeg (sunSlopeDiff (a-b) z))
theorem sun_stationarity_of_profiles (h : SunFirstProfiles) : SunFirstStationarity := by
  intro α ha E had hmin
  obtain ⟨a,b,β,τ,k,u,z,hlen,hm,he,hk,hi,hA⟩ := h α ha E had hmin
  refine ⟨a,b,β,τ,k,u,z,hlen,hm,he,?_⟩
  intro hd
  have hs := mul_pos Real.pi_pos ha.1
  have hπ : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have ha' : a ≤ Real.pi * α := by linarith only [hlen, he.width]
  have hl : Real.pi ≤ k * steklovEig 1 (Set.Ioo (Real.pi-Real.pi*α) (Real.pi+Real.pi*α)) :=
    hk.ge.trans (mul_le_mul_of_nonneg_left (hmin _ (sun_middle_window ha)) he.scale.le)
  have hb := sun_odd_bound_of_sine he.order hs ha' hπ he.scale hl hi hA
  have hu := sun_dual_of_odd_test he.order he.width.le (ha'.trans hπ.le) hi hb
  exact ⟨he.rows hd (ha'.trans hπ.le) hi, hu⟩
theorem sun_full_of_profiles (hex : SunFirstAttainment) (h : SunFirstProfiles) :
    CX_SUN_1_FULL :=
  sun_full_of_stationarity hex (sun_stationarity_of_profiles h)
open Filter Topology
theorem sun_first_attainment : SunFirstAttainment := by
  intro α ha
  let V := {s : ℝ | ∃ Γ, Admissible α Γ ∧ steklovEig 1 Γ = s}
  have hm := mul_pos Real.two_pi_pos ha.1
  have hn : V.Nonempty :=
    ⟨_, Set.Ioo (Real.pi-Real.pi*α) (Real.pi+Real.pi*α), sun_middle_window ha, rfl⟩
  have hb : BddBelow V := by
    refine ⟨1/2, ?_⟩
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact sun_half_le_first hΓ.1 hΓ.2.1 hm hΓ.2.2
  have hl (Γ) (hΓ : Admissible α Γ) : sInf V ≤ steklovEig 1 Γ :=
    csInf_le hb ⟨Γ, hΓ, rfl⟩
  have hu (ε : ℝ) (he : 0 < ε) : ∃ Γ, Admissible α Γ ∧ steklovEig 1 Γ < sInf V + ε := by
    obtain ⟨_, ⟨Γ, hΓ, rfl⟩, h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf V) he)
    exact ⟨Γ, hΓ, h⟩
  obtain ⟨E, hE, h⟩ := sun_trace_attainment (P := Admissible α) ha (fun _ => Iff.rfl) hl hu
  exact ⟨E, hE, fun Γ hΓ => h.trans (hl Γ hΓ)⟩
theorem sun_minimizer_trace {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {E : Set ℝ}
    (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ f : ℝ → ℝ, SunTraceLimit (steklovEig 1 E) f ∧
      sunTraceVariance (2*Real.pi*α) E f = 1 ∧
      ∀ Γ, Admissible α Γ → sunTraceVariance (2*Real.pi*α) Γ f ≤ 1 := by
  have hm := mul_pos Real.two_pi_pos ha.1
  obtain ⟨f, hf, he⟩ := sun_fixed_trace hm hE.1 hE.2.1 hE.2.2
  refine ⟨f, hf, he, ?_⟩
  intro Γ hΓ
  have hp : 0 < steklovEig 1 Γ :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le (sun_half_le_first hΓ.1 hΓ.2.1 hm hΓ.2.2)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact (hf.bound hm hΓ.1 hΓ.2.1 hΓ.2.2).trans (hmin Γ hΓ)
def SunFirstArcData : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible α E →
    (∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) →
    ∃ a b β τ : ℝ, ∃ u z : ℝ → ℝ,
      SunArcMoments E a b β ∧
      SunArcEquations (a-b) a τ (Real.pi / steklovEig 1 E) u z
theorem sun_profiles_of_arc_data (h : SunFirstArcData) : SunFirstProfiles := by
  intro α ha E hE hmin
  obtain ⟨a,b,β,τ,u,z,hm,he⟩ := h α ha E hE hmin
  have hp : 0 < steklovEig 1 E :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le
      (sun_half_le_first hE.1 hE.2.1 (mul_pos Real.two_pi_pos ha.1) hE.2.2)
  exact ⟨a,b,β,τ,Real.pi / steklovEig 1 E,u,z,hm.length ha.1 hE.2.2,hm,he,
    div_mul_cancel₀ _ hp.ne',he.odd_integrals⟩
theorem sun_minimizer_threshold {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {E : Set ℝ}
    (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ f : ℝ → ℝ, SunTraceLimit (steklovEig 1 E) f ∧
      sunTraceVariance (2*Real.pi*α) E f = 1 ∧
      (∀ Γ, Admissible α Γ → sunTraceVariance (2*Real.pi*α) Γ f ≤ 1) ∧
      ∃ q : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
        (q < (f x - (∫ y in E, f y)/(2*Real.pi*α))^2 → x ∈ E) ∧
        ((f x - (∫ y in E, f y)/(2*Real.pi*α))^2 < q → x ∉ E) := by
  obtain ⟨f, hf, he, hu⟩ := sun_minimizer_trace ha hE hmin
  exact ⟨f, hf, he, hu, sun_trace_threshold ha hf.measurable
    (hf.square.integrable one_le_two) hf.square.integrable_sq hE
    (fun Γ hΓ => (hu Γ hΓ).trans_eq he.symm)⟩
structure SunOptimalTrace (α : ℝ) (E : Set ℝ) (f : ℝ → ℝ) (q : ℝ) : Prop where
  limit : SunTraceLimit (steklovEig 1 E) f
  unit : sunTraceVariance (2*Real.pi*α) E f = 1
  maximum : ∀ Γ, Admissible α Γ → sunTraceVariance (2*Real.pi*α) Γ f ≤ 1
  threshold : ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
    (q < (f x - (∫ y in E, f y)/(2*Real.pi*α))^2 → x ∈ E) ∧
    ((f x - (∫ y in E, f y)/(2*Real.pi*α))^2 < q → x ∉ E)
  euler : ∀ p : ℕ → TrigPoly,
    Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 (steklovEig 1 E)) →
    Tendsto (fun n => ∫ x in Set.Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0) →
    ∀ v : TrigPoly, Tendsto (fun n => energyPair (p n) v) atTop
      (𝓝 (steklovEig 1 E * sunCov (2*Real.pi*α) E f (trigEval v)))
theorem sun_optimal_trace {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {E : Set ℝ}
    (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ f q, SunOptimalTrace α E f q := by
  obtain ⟨f, hf, he, hu, q, hq⟩ := sun_minimizer_threshold ha hE hmin
  exact ⟨f, q, hf, he, hu, hq, fun p hp ht =>
    sun_euler_limit (p := p) (mul_pos Real.two_pi_pos ha.1) hE.1 hE.2.1 hE.2.2
      hf.square he hp ht⟩
theorem sun_full_of_first_profiles (h : SunFirstProfiles) : CX_SUN_1_FULL :=
  sun_full_of_profiles sun_first_attainment h
def SunFirstAxisLaw : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible α E →
    (∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) →
    ∀ f q, SunOptimalTrace α E f q →
    ∃ a b β τ s : ℝ, ∃ g u z : ℝ → ℝ, q = τ^2 ∧ s^2 = 1 ∧
      Function.Periodic g (2*Real.pi) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
        g x = s * (f x - (∫ y in E, f y)/(2*Real.pi*α))) ∧
      (∀ x ∈ Set.Ioo (-Real.pi) Real.pi, g (x+β) = u |x|) ∧
      StrictAntiOn u (Set.Icc (0:ℝ) Real.pi) ∧
      SunArcEquations (a-b) a τ (Real.pi / steklovEig 1 E) u z
theorem sun_arc_data_of_axis (h : SunFirstAxisLaw) : SunFirstArcData := by
  intro α ha E hE hmin
  obtain ⟨f, q, hf⟩ := sun_optimal_trace ha hE hmin
  obtain ⟨a,b,β,τ,s,g,u,z,hq,hs,hg,hcent,haxis,hmono,he⟩ := h α ha E hE hmin f q hf
  have hc : ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
      (τ^2 < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < τ^2 → x ∉ E) := by
    filter_upwards [hcent, hf.threshold] with x hx hx'
    rw [hx, mul_pow, hs, one_mul, ← hq]
    exact hx'
  have hab : a + b < Real.pi := by linarith only [he.separated]
  have hb : 0 < b := by linarith only [he.width]
  have hr : u (Real.pi-b) = -τ := by
    rw [show Real.pi-b = sunR (a-b) a by unfold sunR; ring]
    exact he.right
  have hw := sun_axis_moments hE.1 hE.2.1 (he.order.trans_lt he.width) hb hab
    he.threshold hmono he.left hr (sun_axis_cut hg haxis hc)
  exact ⟨a,b,β,τ,u,z,hw,he⟩
theorem sun_first_dual {α : ℝ} (ha : α ∈ Set.Ioo (0:ℝ) 1) {E : Set ℝ}
    (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    SunDualBound α (Real.pi / steklovEig 1 E) := by
  have hm := mul_pos Real.two_pi_pos ha.1
  have hl : 0 < steklovEig 1 E :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le (sun_half_le_first hE.1 hE.2.1 hm hE.2.2)
  intro Γ hs he hv g hg hmean hu
  have hv' : 0 < volume Γ := by rw [hv]; exact ENNReal.ofReal_pos.mpr hm
  exact sun_dual_abel hs hg (div_pos Real.pi_pos hl)
    (sun_dual_trial hs he hv' hl (hmin Γ ⟨hs, he, hv⟩) hg hmean hu)
theorem SunOptimalTrace.windows {α : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {q : ℝ}
    (hf : SunOptimalTrace α E f q) (ha : α ∈ Set.Ioo (0:ℝ) 1) (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ a b β τ s c : ℝ, ∃ g : ℝ → ℝ, q = τ^2 ∧ s^2 = 1 ∧
      (∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
        g x = s * (f x - (∫ y in E, f y)/(2*Real.pi*α))) ∧
      SunAxisArcs E a b β τ g ∧
      SunAxisProfile a b τ (Real.pi / steklovEig 1 E) c (fun x => g (x+β)) := by
  obtain ⟨c, g, hg, hfg⟩ :=
    hf.limit.centered (mul_pos Real.two_pi_pos ha.1) hE.1 hE.2.1 hE.2.2 hf.unit
  obtain ⟨β, heven, hanti⟩ :=
    hg.axis_of_dual (sun_first_dual ha hE hmin) ha.1 hE.1 hE.2.1 hE.2.2
  have hc : ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
      (q < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < q → x ∉ E) := by
    filter_upwards [hfg, hf.threshold] with x hx hx'
    rw [hx]
    exact hx'
  obtain ⟨hq, a, b, γ, s, hs, hw⟩ := sun_axis_ordered hE.1 hE.2.1 hE.2.2 ha
    hg.continuous hg.periodic heven hanti hg.mean hg.unit hc
  refine ⟨a, b, γ, Real.sqrt q, s, s*c, fun x => s*g x, (Real.sq_sqrt hq.le).symm,
    hs, ?_, hw, hg.axis_profile hE.1 hw⟩
  exact hfg.mono fun x hx => congrArg (s * ·) hx
theorem sun_first_axis_law : SunFirstAxisLaw := by
  intro α ha E hE hmin f q hf
  obtain ⟨a,b,β,τ,s,c,g,hq,hs,hfg,hw,hp⟩ := hf.windows ha hE hmin
  obtain ⟨z, he⟩ := hp.toArcEquations
  refine ⟨a,b,β,τ,s,g,fun x => g (x+β),z,hq,hs,hw.periodic,hfg,?_,hw.monotone,he⟩
  intro x _
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    exact (hw.axis x).symm
theorem sun_first_arc_data : SunFirstArcData :=
  sun_arc_data_of_axis sun_first_axis_law
theorem sun_first_profiles : SunFirstProfiles :=
  sun_profiles_of_arc_data sun_first_arc_data
theorem sun_first_full : CX_SUN_1_FULL :=
  sun_full_of_first_profiles sun_first_profiles
end SteklovOdd

end DiskStep1

open DiskStep1.SteklovOdd MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem OMA.solution : OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1.H1 := by
  intro t ht E hE
  exact ⟨sun_first_full.1 t ht E hE, sun_first_full.2 t ht E hE⟩
