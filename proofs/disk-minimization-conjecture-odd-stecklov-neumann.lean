import OMAStatements.S_disk_minimization_conjecture_odd_stecklov_neumann

/- Odd Steklov–Neumann disk minimization. Formal proof by randogelist with Codex.
Based on the conjecture of Kao, Osting, Tan and Viator (arXiv:2509.15975),
the work of Jihua Sun (arXiv:2612.11040), and the statement by @TurtlesMaster1.
Goal restates the target as a proposition. The statement is copyright 2026
Guillaume Baud and the Left to Solve contributors.
The proof combines the first eigenvalue and equality case with an odd-index
comparison via the concavity of the reciprocal cosine profile.
Apache-2.0. -/

namespace OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
open MeasureTheory
def Goal : Prop :=
    ∀ (k : ℕ), 3 ≤ k → Odd k →
      ∀ (α : ℝ), 0 < α → α < 1 →
        ∀ (Γ : Set ℝ),
          Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) →
          MeasurableSet Γ →
          volume Γ = ENNReal.ofReal (2 * Real.pi * α) →
          steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
          (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
            ∃ ϕ : ℝ,
              volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
              volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0)
end OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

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
noncomputable def angularWeight (n m : ℕ) : ℝ :=
  ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ))
noncomputable def angularEntry (p : TrigPoly) (n m : ℕ) (x : ℝ) : ℝ :=
  angularWeight n m *
    ((p.1 n * p.1 m + sineCoeff p n * sineCoeff p m) * Real.cos (((n : ℝ) - (m : ℝ)) * x) +
      (sineCoeff p n * p.1 m - p.1 n * sineCoeff p m) * Real.sin (((n : ℝ) - (m : ℝ)) * x))
noncomputable def angularEnergy (p : TrigPoly) (x : ℝ) : ℝ :=
  ∑ n ∈ angularSupport p, ∑ m ∈ angularSupport p, angularEntry p n m x
theorem continuous_angularEntry (p : TrigPoly) (n m : ℕ) : Continuous (angularEntry p n m) := by
  have hc : Continuous (fun x : ℝ => ((n : ℝ) - (m : ℝ)) * x) :=
    continuous_const.mul continuous_id
  exact continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp hc)).add
    (continuous_const.mul (Real.continuous_sin.comp hc)))
theorem continuous_angularEnergy (p : TrigPoly) : Continuous (angularEnergy p) :=
  continuous_finsetSum _ fun n _ =>
    continuous_finsetSum _ fun m _ => continuous_angularEntry p n m
theorem angularEnergy_periodic (p : TrigPoly) :
    Function.Periodic (angularEnergy p) (2 * Real.pi) := by
  intro x
  have h (n m : ℕ) : angularEntry p n m (x + 2 * Real.pi) = angularEntry p n m x := by
    simp only [angularEntry, sub_mul, Real.cos_sub, Real.sin_sub]
    simp only [mul_add,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  simp only [angularEnergy, h]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem radial_moment (k : ℕ) :
    (∫ r in (0 : ℝ)..1, r ^ k) = 1 / ((k : ℝ) + 1) := by
  have hd (t : ℝ) :
      HasDerivAt (fun r : ℝ => r ^ (k + 1)) (((k : ℝ) + 1) * t ^ k) t := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) t
  have hk : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
  rw [eq_div_iff hk.ne', mul_comm,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_const.mul (continuous_pow k)).intervalIntegrable _ _),
    one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
noncomputable def radialMonomial (n : ℕ) (r : ℝ) : ℝ := (n : ℝ) * r ^ (n - 1)
private theorem radialMonomial_continuous (n : ℕ) : Continuous (radialMonomial n) :=
  continuous_const.mul (continuous_pow _)
theorem angularWeight_integral (n m : ℕ) :
    (∫ r in (0 : ℝ)..1, r * (radialMonomial n r * radialMonomial m r)) =
      angularWeight n m := by
  cases n with
  | zero => simp [radialMonomial, angularWeight]
  | succ n =>
    cases m with
    | zero => simp [radialMonomial, angularWeight]
    | succ m =>
      have he (r : ℝ) : r * (radialMonomial (n + 1) r * radialMonomial (m + 1) r) =
          (((n : ℝ) + 1) * ((m : ℝ) + 1)) * r ^ (n + m + 1) := by
        simp only [radialMonomial, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
          pow_add, pow_one]
        ring
      change (∫ r in (0 : ℝ)..1, r * (radialMonomial (n + 1) r * radialMonomial (m + 1) r)) =
        angularWeight (n + 1) (m + 1)
      simp only [he]
      rw [intervalIntegral.integral_const_mul, radial_moment, angularWeight]
      have h : (n : ℝ) + m + 1 + 1 = ((n : ℝ) + 1) + ((m : ℝ) + 1) := by ring
      simp only [Nat.cast_add, Nat.cast_one, h, ← mul_div_assoc, mul_one]
noncomputable def radialComponent (s : Finset ℕ) (u : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ n ∈ s, radialMonomial n r * u n
theorem radialComponent_continuous (s : Finset ℕ) (u : ℕ → ℝ) :
    Continuous (radialComponent s u) := by
  unfold radialComponent
  refine continuous_finsetSum s ?_
  exact fun n _ => (radialMonomial_continuous n).mul continuous_const
theorem radialComponent_sq_integral (s : Finset ℕ) (u : ℕ → ℝ) :
    (∫ r in (0 : ℝ)..1, r * radialComponent s u r ^ 2) =
      ∑ n ∈ s, ∑ m ∈ s, angularWeight n m * (u n * u m) := by
  let D (n m : ℕ) (r : ℝ) := (u n * u m) * (r * (radialMonomial n r * radialMonomial m r))
  have hc (n m : ℕ) : Continuous (D n m) :=
    continuous_const.mul (continuous_id.mul
      ((radialMonomial_continuous n).mul (radialMonomial_continuous m)))
  have hs (n : ℕ) : Continuous (fun r => ∑ m ∈ s, D n m r) := by
    refine continuous_finsetSum s ?_
    exact fun m _ => hc n m
  have he (r : ℝ) : r * radialComponent s u r ^ 2 = ∑ n ∈ s, ∑ m ∈ s, D n m r := by
    unfold radialComponent
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    refine Finset.sum_congr rfl ?_
    intro m _
    unfold D
    ring
  simp only [he]
  rw [intervalIntegral.integral_finsetSum (s := s) (f := fun n r => ∑ m ∈ s, D n m r)
    (fun n _ => (hs n).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [intervalIntegral.integral_finsetSum (s := s) (f := D n)
    (fun m _ => (hc n m).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro m _
  unfold D
  rw [intervalIntegral.integral_const_mul, angularWeight_integral, mul_comm]
noncomputable def radialCoeff (p : TrigPoly) (x : ℝ) (n : ℕ) : ℝ :=
  p.1 n * Real.cos (n * x) + sineCoeff p n * Real.sin (n * x)
noncomputable def tangentialCoeff (p : TrigPoly) (x : ℝ) (n : ℕ) : ℝ :=
  sineCoeff p n * Real.cos (n * x) - p.1 n * Real.sin (n * x)
theorem angularEnergy_radial (p : TrigPoly) (x : ℝ) :
    angularEnergy p x = ∫ r in (0 : ℝ)..1, r *
      (radialComponent (angularSupport p) (radialCoeff p x) r ^ 2 +
       radialComponent (angularSupport p) (tangentialCoeff p x) r ^ 2) := by
  have hi (u : ℕ → ℝ) :
      IntervalIntegrable (fun r => r * radialComponent (angularSupport p) u r ^ 2) volume 0 1 :=
    (continuous_id.mul ((radialComponent_continuous _ u).pow 2)).intervalIntegrable _ _
  simp only [mul_add]
  rw [intervalIntegral.integral_add (hi (radialCoeff p x)) (hi (tangentialCoeff p x)),
    radialComponent_sq_integral,
    radialComponent_sq_integral, ← Finset.sum_add_distrib]
  unfold angularEnergy
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  simp only [angularEntry, sub_mul, Real.cos_sub, Real.sin_sub]
  unfold radialCoeff tangentialCoeff
  ring
theorem angularEnergy_nonneg (p : TrigPoly) (x : ℝ) : 0 ≤ angularEnergy p x := by
  rw [angularEnergy_radial]
  exact intervalIntegral.integral_nonneg zero_le_one fun r hr =>
    mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem angular_difference_zero {n m : ℕ} (hne : n ≠ m) :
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
private theorem angularEntry_offdiag (p : TrigPoly) {n m : ℕ} (hne : n ≠ m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, angularEntry p n m x) = 0 := by
  obtain ⟨hc, hs⟩ := angular_difference_zero hne
  have hC (a : ℝ) : Continuous (fun x : ℝ => a * Real.cos (((n : ℝ) - m) * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hS (a : ℝ) : Continuous (fun x : ℝ => a * Real.sin (((n : ℝ) - m) * x)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  simp only [angularEntry]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hC _).intervalIntegrable _ _) ((hS _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, hc, hs, mul_zero, add_zero]
private theorem angularEntry_diag (p : TrigPoly) (n : ℕ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, angularEntry p n n x) =
      Real.pi * ((n : ℝ) * (p.1 n) ^ 2 + (n : ℝ) * (sineCoeff p n) ^ 2) := by
  have h : angularWeight n n = (n : ℝ) / 2 := by
    unfold angularWeight
    by_cases hn : n = 0
    · simp [hn]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact (div_eq_iff (add_pos hn' hn').ne').mpr (by ring)
  simp only [angularEntry, h, sub_self, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring
private theorem angular_sine_sum (p : TrigPoly) :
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
theorem angularEnergy_total (p : TrigPoly) :
    (∫ x in (0 : ℝ)..2 * Real.pi, angularEnergy p x) = dirichletEnergy p := by
  have hrow (n : ℕ) : Continuous (fun x => ∑ m ∈ angularSupport p, angularEntry p n m x) :=
    continuous_finsetSum _ (fun m _ => continuous_angularEntry p n m)
  have hc : (∑ n ∈ angularSupport p, (n : ℝ) * (p.1 n) ^ 2) =
      p.1.sum (fun n a => (n : ℝ) * a ^ 2) :=
    (Finsupp.sum_of_support_subset p.1
      (show p.1.support ⊆ angularSupport p from Finset.subset_union_left)
      (fun n a => (n : ℝ) * a ^ 2) (by simp)).symm
  unfold angularEnergy
  rw [intervalIntegral.integral_finsetSum (s := angularSupport p)
    (f := fun n x => ∑ m ∈ angularSupport p, angularEntry p n m x)
    (fun n _ => (hrow n).intervalIntegrable _ _), dirichletEnergy,
    ← hc, ← angular_sine_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [intervalIntegral.integral_finsetSum (s := angularSupport p)
    (f := angularEntry p n) (fun m _ => (continuous_angularEntry p n m).intervalIntegrable _ _),
    Finset.sum_eq_single_of_mem n hn]
  · exact angularEntry_diag p n
  · exact fun m _ hmn => angularEntry_offdiag p hmn.symm
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
noncomputable def mirrorArg (a b t : ℝ) : ℝ :=
  a + ((b - a) / Real.pi) * |t|
private theorem mirror_halves {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => f (mirrorArg a b t)) volume (-Real.pi) 0 ∧
      IntervalIntegrable (fun t => f (mirrorArg a b t)) volume 0 Real.pi := by
  let c := (b - a) / Real.pi
  have hc : 0 < c := div_pos (sub_pos.mpr hab) Real.pi_pos
  have he : (b - a) / c = Real.pi :=
    (div_eq_iff hc.ne').mpr (mul_div_cancel₀ (b - a) Real.pi_pos.ne').symm
  have hi := (hf.comp_add_left a).comp_mul_left (c := c)
  rw [sub_self, zero_div, he] at hi
  have hp : IntervalIntegrable (fun t => f (mirrorArg a b t)) volume 0 Real.pi := by
    apply hi.congr_uIoo
    rw [Set.uIoo_of_le Real.pi_pos.le]
    intro t ht
    change f (a + c * t) = f (a + c * |t|)
    rw [abs_of_nonneg ht.1.le]
  refine ⟨?_, hp⟩
  simpa only [neg_one_mul, div_neg, div_one, neg_zero, mirrorArg, abs_neg] using
    hp.symm.comp_mul_left (c := (-1 : ℝ))
theorem integral_mirrorArg {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ t in -Real.pi..Real.pi, f (mirrorArg a b t)) =
      (2 * Real.pi / (b - a)) * (∫ x in a..b, f x) := by
  obtain ⟨hn, hp⟩ := mirror_halves hab f (hf a b)
  have he : (∫ t in -Real.pi..(0 : ℝ), f (mirrorArg a b t)) =
      ∫ t in (0 : ℝ)..Real.pi, f (mirrorArg a b t) := by
    simpa only [mirrorArg, abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (fun t => f (mirrorArg a b t))
        (a := 0) (b := Real.pi)).symm
  have hpos : (∫ t in (0 : ℝ)..Real.pi, f (mirrorArg a b t)) =
      (Real.pi / (b - a)) * (∫ x in a..b, f x) := by
    calc
      _ = ∫ t in (0 : ℝ)..Real.pi, f (a + ((b - a) / Real.pi) * t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
        intro t ht
        simp only [mirrorArg, abs_of_nonneg ht.1.le]
      _ = _ := by
        have hc := div_pos (sub_pos.mpr hab) Real.pi_pos
        rw [intervalIntegral.integral_comp_add_mul f hc.ne' a, mul_zero, add_zero,
          div_mul_cancel₀ _ Real.pi_pos.ne', add_comm a (b - a), sub_add_cancel,
          inv_div, smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hn hp, he, hpos,
    ← two_mul, ← mul_assoc, ← mul_div_assoc]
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
theorem band_mass_le_cost {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {p u v : TrigPoly} (he : ∀ x, trigEval p x = trigEval u x + trigEval v x)
    {C D U V : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hu : bdryL2 Γ u ≤ C * U) (hv : bdryL2 Γ v ≤ D * V) :
    bdryL2 Γ p ≤ (C + D) * (U + V) := by
  have ct (r : ℝ) (q : TrigPoly) : Continuous (fun x => r * (trigEval q x) ^ 2) :=
    continuous_const.mul ((analyticOnNhd_trigEval q).continuous.pow 2)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f Γ volume :=
    hf.integrableOn_Icc.mono_set (hΓ.trans Set.Ico_subset_Icc_self)
  have hs : Continuous (fun x => (C + D) * D * (trigEval u x) ^ 2 +
      (C + D) * C * (trigEval v x) ^ 2) :=
    (ct ((C + D) * D) u).add (ct ((C + D) * C) v)
  have h : C * D * bdryL2 Γ p ≤
      (C + D) * D * bdryL2 Γ u + (C + D) * C * bdryL2 Γ v := by
    unfold bdryL2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi (ct ((C + D) * D) u)) (hi (ct ((C + D) * C) v))]
    refine integral_mono (hi (ct (C * D) p)) (hi hs) ?_
    intro x
    change C * D * (trigEval p x) ^ 2 ≤
      (C + D) * D * (trigEval u x) ^ 2 + (C + D) * C * (trigEval v x) ^ 2
    rw [he x]
    linarith only [sq_nonneg (D * trigEval u x - C * trigEval v x)]
  refine le_of_mul_le_mul_left ?_ (mul_pos hc hd)
  calc
    _ ≤ (C + D) * D * bdryL2 Γ u + (C + D) * C * bdryL2 Γ v := h
    _ ≤ (C + D) * D * (C * U) + (C + D) * C * (D * V) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (mul_pos (add_pos hc hd) hd).le)
        (mul_le_mul_of_nonneg_left hv (mul_pos (add_pos hc hd) hc).le)
    _ = _ := by ring
theorem band_mass_le {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {p u v : TrigPoly} (he : ∀ x, trigEval p x = trigEval u x + trigEval v x)
    {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hu : bdryL2 Γ u ≤ C * dirichletEnergy u) (hv : bdryL2 Γ v ≤ D * dirichletEnergy v) :
    bdryL2 Γ p ≤ (C + D) * (dirichletEnergy u + dirichletEnergy v) :=
  band_mass_le_cost hΓ he hc hd hu hv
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
theorem exists_kernel_of_det_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a ≤ b) (A : ℝ → Matrix ι ι ℝ)
    (hA : ContinuousOn A (Set.Icc a b)) (hend : (A b).det = -(A a).det) :
    ∃ t ∈ Set.Icc a b, ∃ v : ι → ℝ, v ≠ 0 ∧ (A t).mulVec v = 0 := by
  have hc : Continuous (fun M : Matrix ι ι ℝ => M.det) :=
    Continuous.matrix_det (A := fun M : Matrix ι ι ℝ => M) continuous_id
  have hd : ContinuousOn (fun t => (A t).det) (Set.Icc a b) :=
    hc.comp_continuousOn hA
  have hz : (0 : ℝ) ∈ (fun t => (A t).det) '' Set.Icc a b := by
    rcases le_total (A a).det 0 with h | h
    · have h' : 0 ≤ (A b).det := by
        rw [hend]
        exact neg_nonneg.mpr h
      exact intermediate_value_Icc hab hd ⟨h, h'⟩
    · have h' : (A b).det ≤ 0 := by
        rw [hend]
        exact neg_nonpos.mpr h
      exact intermediate_value_Icc' hab hd ⟨h', h⟩
  obtain ⟨t, ht, hzero⟩ := hz
  exact ⟨t, ht, Matrix.exists_mulVec_eq_zero_iff.mpr hzero⟩
theorem exists_zero_moments_of_row_cycle {m : ℕ} (hm : 1 ≤ m) (he : Even m)
    {a b : ℝ} (hab : a ≤ b) (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hA : ContinuousOn A (Set.Icc a b))
    (hcycle : ∀ i j, A b i j = A a (finRotate m i) j) :
    ∃ t ∈ Set.Icc a b, ∃ v : Fin m → ℝ, v ≠ 0 ∧ ∀ i, ∑ j, A t i j * v j = 0 := by
  have hp : A b = (A a).submatrix (finRotate m) id := by
    apply Matrix.ext
    exact hcycle
  have ho : Odd (m - 1) := Nat.Even.sub_odd hm he odd_one
  have hend : (A b).det = -(A a).det := by
    rw [hp, Matrix.det_permute, sign_finRotate, ho.neg_one_pow]
    simp
  obtain ⟨t, ht, v, hv, hAv⟩ := exists_kernel_of_det_neg hab A hA hend
  exact ⟨t, ht, v, hv, fun i => congrFun hAv i⟩
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
theorem continuous_sector_integral {f l r : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun z => ∫ x in l z..r z, f x) := by
  have h := intervalIntegral.continuous_primitive hf 0
  have he : (fun z => ∫ x in l z..r z, f x) =
      (fun z => (∫ x in (0 : ℝ)..r z, f x) - ∫ x in (0 : ℝ)..l z, f x) := by
    funext z
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (intervalIntegral.integral_add_adjacent_intervals (hf 0 (l z)) (hf (l z) (r z)))))
  rw [he]
  exact (h.comp hr).sub (h.comp hl)
theorem continuous_moment_matrix {ι : Type*} (A : ℝ → Matrix ι ι ℝ)
    (f l r : ι → ℝ → ℝ)
    (hf : ∀ j a b, IntervalIntegrable (f j) volume a b)
    (hl : ∀ i, Continuous (l i)) (hr : ∀ i, Continuous (r i))
    (hA : ∀ z i j, A z i j = ∫ x in l i z..r i z, f j x) :
    Continuous A := by
  apply continuous_matrix
  intro i j
  simp only [hA]
  exact continuous_sector_integral (hf j) (hl i) (hr i)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
variable {k : ℕ}
noncomputable def cutMoments (cut : ℝ → ℝ) (q : ℝ) (f : Fin (k + 1) → ℝ → ℝ)
    (z : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    ∫ x in cut (z + (i.val : ℝ) * q)..cut (z + (i.val : ℝ) * q + q), f j x
variable {cut : ℝ → ℝ} {q T : ℝ} {f : Fin (k + 1) → ℝ → ℝ}
theorem continuous_cutMoments (hc : Continuous cut)
    (hf : ∀ j a b, IntervalIntegrable (f j) volume a b) :
    Continuous (cutMoments cut q f) := by
  refine continuous_moment_matrix (cutMoments cut q f) f
    (fun i z => cut (z + (i.val : ℝ) * q))
    (fun i z => cut (z + (i.val : ℝ) * q + q)) hf ?_ ?_ (fun _ _ _ => rfl)
  · intro i
    have h : Continuous (fun z : ℝ => z + (i.val : ℝ) * q) :=
      continuous_id.add continuous_const
    exact hc.comp h
  · intro i
    have h : Continuous (fun z : ℝ => z + (i.val : ℝ) * q) :=
      continuous_id.add continuous_const
    have h' : Continuous (fun z : ℝ => z + (i.val : ℝ) * q + q) :=
      h.add continuous_const
    exact hc.comp h'
theorem cutMoments_translate (hcut : ∀ t, cut (t + ((k : ℝ) + 1) * q) = cut t + T)
    (hp : ∀ j, Function.Periodic (f j) T) (z : ℝ) (i j : Fin (k + 1)) :
    cutMoments cut q f (z + q) i j = cutMoments cut q f z (finRotate (k + 1) i) j := by
  change (∫ x in cut (z + q + (i.val : ℝ) * q)..cut (z + q + (i.val : ℝ) * q + q), f j x) =
    ∫ x in cut (z + ((finRotate (k + 1) i).val : ℝ) * q)..
      cut (z + ((finRotate (k + 1) i).val : ℝ) * q + q), f j x
  by_cases hi : i = Fin.last k
  · subst i
    rw [finRotate_last, Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    have h₁ : z + q + (k : ℝ) * q = z + ((k : ℝ) + 1) * q := by ring
    have h₂ : z + q + (k : ℝ) * q + q = z + q + ((k : ℝ) + 1) * q := by ring
    rw [h₂, h₁, hcut z, hcut (z + q), ← intervalIntegral.integral_comp_add_right]
    simp only [show ∀ x, f j (x + T) = f j x from hp j]
  · rw [coe_finRotate_of_ne_last hi, Nat.cast_add, Nat.cast_one]
    rw [show z + q + (i.val : ℝ) * q = z + ((i.val : ℝ) + 1) * q by ring]
theorem cutMoments_row_cycle (hcut : ∀ t, cut (t + ((k : ℝ) + 1) * q) = cut t + T)
    (hp : ∀ j, Function.Periodic (f j) T) (i j : Fin (k + 1)) :
    cutMoments cut q f q i j = cutMoments cut q f 0 (finRotate (k + 1) i) j := by
  simpa only [zero_add] using cutMoments_translate hcut hp 0 i j
theorem exists_zero_cutMoments (hk : Odd k) (hq : 0 ≤ q) (hc : Continuous cut)
    (hcut : ∀ t, cut (t + ((k : ℝ) + 1) * q) = cut t + T)
    (hf : ∀ j a b, IntervalIntegrable (f j) volume a b)
    (hp : ∀ j, Function.Periodic (f j) T) :
    ∃ z ∈ Set.Icc (0 : ℝ) q, ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧
      ∀ i, ∑ j, cutMoments cut q f z i j * c j = 0 :=
  exists_zero_moments_of_row_cycle (Nat.succ_pos k) hk.add_one hq (cutMoments cut q f)
    (continuous_cutMoments hc hf).continuousOn (cutMoments_row_cycle hcut hp)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {k : ℕ} {ρ : ℝ → ℝ}
theorem trigEval_periodic (p : TrigPoly) :
    Function.Periodic (trigEval p) (2 * Real.pi) := by
  intro x
  simp only [trigEval, mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
theorem trialColumn_periodic (hp : Function.Periodic ρ (2 * Real.pi)) (p : TrigPoly) :
    Function.Periodic (fun x => ρ x * trigEval p x) (2 * Real.pi) := by
  intro x
  exact congrArg₂ (· * ·) (hp x) (trigEval_periodic p x)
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
theorem oddCosValues_bddBelow (α : ℝ) : BddBelow (oddCosValues α) := by
  refine ⟨0, ?_⟩
  rintro q ⟨a, _, rfl⟩
  exact oddCosQuot_nonneg α a
theorem oddCosInf_le {α : ℝ} {a : ℕ →₀ ℝ}
    (hp : 0 < bdryL2 (symArcs α 2) (baseMode 1 a)) :
    oddCosInf α ≤ oddCosQuot α a :=
  csInf_le (oddCosValues_bddBelow α) ⟨a, hp, rfl⟩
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
theorem steklovEig_upper_oddCosInf (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hr : 0 < r) (hk : k + 1 = 2 * r) :
    steklovEig k (symArcs α (k + 1)) ≤ (r : ℝ) * oddCosInf α :=
  steklovEig_upper_of_trials
    (symmetric_upper_trials (orthogonalTrials_of_oddCosInf ha hr hk le_rfl))
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
private theorem full_cosine_pair_le {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos ((i : ℝ) * x) * Real.cos ((j : ℝ) * x)) =
      if i = j then Real.pi else 0 := by
  let w : ℝ → ℝ := fun _ => 1
  have hw (a b : ℝ) : IntervalIntegrable w volume a b := intervalIntegrable_const
  have hm := Nat.succ_pos (i + j)
  have hp : Function.Periodic w (2 * Real.pi / ((i + j + 1 : ℕ) : ℝ)) := fun _ => rfl
  have hplus := weighted_trig_zero hm hw hp (show 0 < i + j by omega) (Nat.lt_succ_self _)
  by_cases he : i = j
  · have hminus :
        (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos (((j - i : ℕ) : ℝ) * x)) = 2 * Real.pi ∧
        (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin (((j - i : ℕ) : ℝ) * x)) = 0 := by
      simp [he, w, intervalIntegral.integral_const, smul_eq_mul]
    have hc := (weighted_trig_block hij hw hplus hminus).1
    simp only [w, one_mul] at hc
    rw [hc, if_pos he]
    ring
  · have hminus := weighted_trig_zero hm hw hp (show 0 < j - i by omega) (by omega)
    simpa only [w, one_mul, if_neg he, zero_div] using
      (weighted_trig_block hij hw hplus hminus).1
theorem full_cosine_pair {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos ((i : ℝ) * x) * Real.cos ((j : ℝ) * x)) =
      if i = j then Real.pi else 0 := by
  rcases le_or_gt i j with hij | hji
  · exact full_cosine_pair_le hi hij
  · have he (x : ℝ) : Real.cos ((j : ℝ) * x) * Real.cos ((i : ℝ) * x) =
        Real.cos ((i : ℝ) * x) * Real.cos ((j : ℝ) * x) := mul_comm _ _
    simpa only [he, if_neg hji.ne, if_neg hji.ne'] using full_cosine_pair_le hj hji.le
theorem full_cosine_sum (a : ℕ →₀ ℝ) (f : ℕ → ℕ) (hf : Function.Injective f)
    (hp : ∀ i, 0 < f i) :
    (∫ x in (0 : ℝ)..2 * Real.pi,
      (∑ l ∈ a.support, a l * Real.cos ((f l : ℝ) * x)) ^ 2) =
      Real.pi * ∑ l ∈ a.support, (a l) ^ 2 := by
  let C (i : ℕ) (x : ℝ) := a i * Real.cos ((f i : ℝ) * x)
  let F (x : ℝ) := ∑ i ∈ a.support, C i x
  have hc (i : ℕ) : Continuous (C i) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hs : Continuous F := by
    unfold F
    refine continuous_finsetSum a.support ?_
    exact fun i _ => hc i
  have hpair (i j : ℕ) :
      (∫ x in (0 : ℝ)..2 * Real.pi, C i x * C j x) =
        (a i * a j) * (if f i = f j then Real.pi else 0) := by
    have he (x : ℝ) : C i x * C j x =
        (a i * a j) * (Real.cos ((f i : ℝ) * x) * Real.cos ((f j : ℝ) * x)) := by
      unfold C
      ring
    simp only [he]
    rw [intervalIntegral.integral_const_mul, full_cosine_pair (hp i) (hp j)]
  have he (x : ℝ) : F x ^ 2 = ∑ i ∈ a.support, C i x * F x := by
    rw [pow_two]
    exact Finset.sum_mul a.support (fun i => C i x) (F x)
  change (∫ x in (0 : ℝ)..2 * Real.pi, F x ^ 2) = _
  simp only [he]
  rw [intervalIntegral.integral_finsetSum (s := a.support) (f := fun i x => C i x * F x)
    (fun i _ => ((hc i).mul hs).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [F, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s := a.support) (f := fun j x => C i x * C j x)
    (fun j _ => ((hc i).mul (hc j)).intervalIntegrable _ _), Finset.sum_eq_single_of_mem i hi]
  · rw [hpair, if_pos rfl]
    ring
  · intro j _ hji
    have hne : f i ≠ f j := fun h => hji (hf h).symm
    rw [hpair, if_neg hne, mul_zero]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem full_baseMode_mass (a : ℕ →₀ ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 a) x) ^ 2) =
      Real.pi * ∑ l ∈ a.support, (a l) ^ 2 := by
  simp only [eval_baseMode]
  apply full_cosine_sum
  · intro i j h
    simp only [modeFreq, Nat.mul_one] at h
    omega
  · intro i
    simp [modeFreq]
theorem mass_baseMode_le_energy {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (a : ℕ →₀ ℝ) :
    bdryL2 Γ (baseMode 1 a) ≤ dirichletEnergy (baseMode 1 a) := by
  let f (x : ℝ) := (trigEval (baseMode 1 a) x) ^ 2
  have hc : Continuous f := (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hi : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
    hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hb : bdryL2 Γ (baseMode 1 a) ≤ ∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), f x :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hΓ h)
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hb
  unfold f at hb
  rw [full_baseMode_mass] at hb
  rw [energy_baseMode_formula Nat.one_pos]
  refine hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_pos.le)
  intro i _
  exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (le_modeFreq 1 i))
theorem one_le_oddCosInf {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ oddCosInf α := by
  apply le_csInf (oddCosValues_nonempty ha)
  rintro q ⟨a, hp, rfl⟩
  apply (le_div_iff₀ hp).mpr
  rw [one_mul]
  exact mass_baseMode_le_energy (fun _ hx => hx.1) a
noncomputable def oddCosRecip (t : ℝ) : ℝ :=
  if t = 0 then 0 else if t = 1 then 1 else (oddCosInf t)⁻¹
theorem oddCosRecip_zero : oddCosRecip 0 = 0 := by simp [oddCosRecip]
theorem oddCosRecip_one : oddCosRecip 1 = 1 := by simp [oddCosRecip]
theorem oddCosRecip_interior {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip α = (oddCosInf α)⁻¹ := by
  rw [oddCosRecip, if_neg ha.1.ne', if_neg ha.2.ne]
theorem oddCosRecip_bounds {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < oddCosRecip α ∧ oddCosRecip α ≤ 1 := by
  rw [oddCosRecip_interior ha]
  have h := one_le_oddCosInf ha
  have hp := zero_lt_one.trans_le h
  exact ⟨inv_pos.mpr hp, (inv_le_one₀ hp).mpr h⟩
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def lowBand (N : ℕ) (a : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  a.filter (fun i => i < N)
noncomputable def highBand (N : ℕ) (a : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  a.filter (fun i => N ≤ i)
theorem lowBand_support (N : ℕ) (a : ℕ →₀ ℝ) :
    (lowBand N a).support ⊆ Finset.range N := by
  intro i hi
  rw [lowBand, Finsupp.support_filter] at hi
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
private theorem sum_band_split (N : ℕ) (a : ℕ →₀ ℝ) (g : ℕ → ℝ → ℝ) :
    a.sum g = (lowBand N a).sum g + (highBand N a).sum g := by
  have h : highBand N a = a.filter (fun i => ¬i < N) := by
    apply Finsupp.ext
    intro i
    by_cases hi : i < N
    · simp only [highBand, Finsupp.filter_apply, if_neg (not_le.mpr hi), if_neg (not_not.mpr hi)]
    · simp only [highBand, Finsupp.filter_apply, if_pos (le_of_not_gt hi), if_pos hi]
  rw [h]
  exact (Finsupp.sum_filter_add_sum_filter_not (fun i => i < N) a g).symm
theorem eval_band_split (N : ℕ) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode 1 a) x =
      trigEval (baseMode 1 (lowBand N a)) x + trigEval (baseMode 1 (highBand N a)) x := by
  simp only [eval_baseMode]
  exact sum_band_split N a (fun i b => b * Real.cos ((modeFreq 1 i : ℝ) * x))
theorem energy_band_split (N : ℕ) (a : ℕ →₀ ℝ) :
    dirichletEnergy (baseMode 1 a) =
      dirichletEnergy (baseMode 1 (lowBand N a)) + dirichletEnergy (baseMode 1 (highBand N a)) := by
  simp only [energy_baseMode_formula Nat.one_pos]
  rw [← mul_add]
  exact congrArg (Real.pi * ·) (sum_band_split N a (fun i b => (modeFreq 1 i : ℝ) * b ^ 2))
theorem highBand_mass_le {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (N : ℕ) (a : ℕ →₀ ℝ) :
    bdryL2 Γ (baseMode 1 (highBand N a)) ≤
      (1 / (2 * (N : ℝ) + 1)) * dirichletEnergy (baseMode 1 (highBand N a)) := by
  let f (x : ℝ) := (trigEval (baseMode 1 (highBand N a)) x) ^ 2
  have hc : Continuous f := (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hi : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
    hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hb : bdryL2 Γ (baseMode 1 (highBand N a)) ≤ ∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), f x :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hΓ h)
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hb
  unfold f at hb
  rw [full_baseMode_mass] at hb
  have hN : 0 < 2 * (N : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg zero_lt_two.le (Nat.cast_nonneg N)) one_pos
  refine hb.trans ?_
  rw [energy_baseMode_formula Nat.one_pos, mul_comm (1 / (2 * (N : ℝ) + 1)), ← mul_div_assoc, mul_one,
    le_div_iff₀ hN, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_pos.le
  intro i hi
  rw [highBand, Finsupp.support_filter] at hi
  have h : N ≤ i := (Finset.mem_filter.mp hi).2
  have hf : 2 * N + 1 ≤ modeFreq 1 i := by
    simp only [modeFreq, Nat.mul_one]
    omega
  have hr : 2 * (N : ℝ) + 1 ≤ modeFreq 1 i := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (Nat.cast_le.mpr hf : ((2 * N + 1 : ℕ) : ℝ) ≤ modeFreq 1 i)
  rw [mul_comm ((highBand N a i) ^ 2)]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem symArcs_nested {α β : ℝ} (hab : α ≤ β) (m : ℕ) :
    symArcs α m ⊆ symArcs β m := by
  rintro x ⟨hx, j, hj⟩
  exact ⟨hx, j, hj.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hab Real.pi_pos.le) (Nat.cast_nonneg m))⟩
theorem bdryL2_symArcs_mono (m : ℕ) (p : TrigPoly) :
    Monotone (fun α => bdryL2 (symArcs α m) p) := by
  intro α β hab
  let f (x : ℝ) := (trigEval p x) ^ 2
  have hc : Continuous f := (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hi₀ : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
    hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hi : IntegrableOn f (symArcs β m) volume := hi₀.mono_set (fun _ hx => hx.1)
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ h => symArcs_nested hab m h)
theorem oddCosInf_antitone : AntitoneOn oddCosInf (Set.Ioo (0 : ℝ) 1) := by
  intro α ha β _ hab
  apply le_csInf (oddCosValues_nonempty ha)
  rintro q ⟨a, hp, rfl⟩
  have hm : bdryL2 (symArcs α 2) (baseMode 1 a) ≤ bdryL2 (symArcs β 2) (baseMode 1 a) :=
    bdryL2_symArcs_mono 2 (baseMode 1 a) hab
  exact (oddCosInf_le (hp.trans_le hm)).trans
    (div_le_div_of_nonneg_left (energy_nonneg _) hp hm)
theorem oddCosRecip_monotone : MonotoneOn oddCosRecip (Set.Icc (0 : ℝ) 1) := by
  intro α ha β hb hab
  rcases hab.lt_or_eq with h | rfl
  · rcases ha.1.lt_or_eq with h₀ | h₀
    · have ha' : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀, h.trans_le hb.2⟩
      rcases hb.2.lt_or_eq with h₁ | h₁
      · have hb' : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀.trans h, h₁⟩
        rw [oddCosRecip_interior ha', oddCosRecip_interior hb']
        exact inv_anti₀ (zero_lt_one.trans_le (one_le_oddCosInf hb'))
          (oddCosInf_antitone ha' hb' hab)
      · rw [h₁, oddCosRecip_one]
        exact (oddCosRecip_bounds ha').2
    · rw [← h₀, oddCosRecip_zero]
      rcases hb.2.lt_or_eq with h₁ | h₁
      · exact (oddCosRecip_bounds ⟨ha.1.trans_lt h, h₁⟩).1.le
      · rw [h₁, oddCosRecip_one]
        exact zero_le_one
  · exact le_rfl
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem mass_le_oddCosRecip {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      oddCosRecip α * dirichletEnergy (baseMode 1 a) := by
  rcases (mass_nonneg (symArcs α 2) (baseMode 1 a)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (oddCosRecip_bounds ha).1.le (energy_nonneg _)
  rw [oddCosRecip_interior ha, le_inv_mul_iff₀ (zero_lt_one.trans_le (one_le_oddCosInf ha))]
  exact (le_div_iff₀ h).mp (oddCosInf_le h)
theorem oddCosRecip_le_of_mass {α C : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < C)
    (h : ∀ a : ℕ →₀ ℝ, bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      C * dirichletEnergy (baseMode 1 a)) :
    oddCosRecip α ≤ C := by
  have hb : 1 / C ≤ oddCosInf α := by
    apply le_csInf (oddCosValues_nonempty ha)
    rintro q ⟨a, hp, rfl⟩
    unfold oddCosQuot
    apply (div_le_div_iff₀ hc hp).mpr
    rw [one_mul, mul_comm (dirichletEnergy _)]
    exact h a
  have hi := inv_anti₀ (one_div_pos.mpr hc) hb
  rw [one_div, inv_inv] at hi
  rw [oddCosRecip_interior ha]
  exact hi
noncomputable def bandRatio (α : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  bdryL2 (symArcs α 2) (baseMode 1 a) / dirichletEnergy (baseMode 1 a)
def bandValues (N : ℕ) (α : ℝ) : Set ℝ :=
  {z | ∃ a : ℕ →₀ ℝ, a.support ⊆ Finset.range N ∧ z = bandRatio α a}
noncomputable def bandProfile (N : ℕ) (α : ℝ) : ℝ := sSup (bandValues N α)
theorem bandValues_nonempty (N : ℕ) (α : ℝ) : (bandValues N α).Nonempty :=
  ⟨_, 0, by simp, rfl⟩
theorem bandRatio_le {α C : ℝ} {a : ℕ →₀ ℝ} (hc : 0 ≤ C)
    (h : bdryL2 (symArcs α 2) (baseMode 1 a) ≤ C * dirichletEnergy (baseMode 1 a)) :
    bandRatio α a ≤ C := by
  rcases (energy_nonneg (baseMode 1 a)).eq_or_lt with he | he
  · rw [bandRatio, ← he, div_zero]
    exact hc
  exact (div_le_iff₀ he).mpr h
theorem bandValues_bdd (N : ℕ) (α : ℝ) : BddAbove (bandValues N α) := by
  refine ⟨1, ?_⟩
  rintro z ⟨a, _, rfl⟩
  apply bandRatio_le zero_le_one
  rw [one_mul]
  exact mass_baseMode_le_energy (fun _ hx => hx.1) a
theorem bandRatio_le_bandProfile {N : ℕ} {a : ℕ →₀ ℝ}
    (ha : a.support ⊆ Finset.range N) (α : ℝ) :
    bandRatio α a ≤ bandProfile N α :=
  le_csSup (bandValues_bdd N α) ⟨a, ha, rfl⟩
theorem bandProfile_le_of_mass {N : ℕ} {α C : ℝ} (hc : 0 ≤ C)
    (h : ∀ a : ℕ →₀ ℝ, a.support ⊆ Finset.range N →
      bdryL2 (symArcs α 2) (baseMode 1 a) ≤ C * dirichletEnergy (baseMode 1 a)) :
    bandProfile N α ≤ C := by
  apply csSup_le (bandValues_nonempty N α)
  rintro z ⟨a, ha, rfl⟩
  exact bandRatio_le hc (h a ha)
theorem mass_le_bandProfile {N : ℕ} {a : ℕ →₀ ℝ}
    (ha : a.support ⊆ Finset.range N) (α : ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      bandProfile N α * dirichletEnergy (baseMode 1 a) := by
  rcases (energy_nonneg (baseMode 1 a)).eq_or_lt with he | he
  · rw [← he, mul_zero, he]
    exact mass_baseMode_le_energy (fun _ hx => hx.1) a
  exact (div_le_iff₀ he).mp (bandRatio_le_bandProfile ha α)
theorem bandProfile_le_oddCosRecip (N : ℕ) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bandProfile N α ≤ oddCosRecip α :=
  bandProfile_le_of_mass (oddCosRecip_bounds ha).1.le (fun a _ => mass_le_oddCosRecip ha a)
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
open MeasureTheory
theorem cosine_centered_mass (a : ℝ) :
    (∫ x in -a..a, Real.cos x ^ 2) = a + Real.sin (2 * a) / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x / 2 + Real.sin (2 * x) / 4)
      (Real.cos t ^ 2) t := by
    have he : (1 : ℝ) / 2 + Real.cos (2 * t) * (2 * 1) / 4 = Real.cos t ^ 2 := by
      rw [Real.cos_two_mul]
      ring
    rw [← he]
    exact ((hasDerivAt_id' t).div_const 2).add
      (((hasDerivAt_id' t).const_mul 2).sin.div_const 4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _), mul_neg, Real.sin_neg]
  ring
theorem cosine_arcs_mass (α : ℝ) :
    2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), Real.cos x ^ 2) =
      Real.pi * α + Real.sin (Real.pi * α) := by
  rw [cosine_centered_mass, show 2 * (Real.pi * α / 2) = Real.pi * α by ring]
  ring
theorem cosine_arcs_value {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Real.pi * α < 2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), Real.cos x ^ 2) := by
  have h : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  rw [cosine_arcs_mass]
  exact lt_add_of_pos_right _ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1) h)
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
theorem cosine_window_mass {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bdryL2 (symArcs α 2) (baseMode 1 (Finsupp.single 0 1)) =
      2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), (Real.cos x) ^ 2) := by
  have he (x : ℝ) : trigEval (baseMode 1 (Finsupp.single 0 1)) x = Real.cos x := by
    simp [eval_baseMode, modeFreq]
  unfold bdryL2
  simp only [he]
  refine two_arc_window_integral (f := fun x => (Real.cos x) ^ 2) ha
    ((continuous_pow 2).comp Real.continuous_cos) ?_
  intro x
  simp only [Real.cos_add_pi, neg_sq]
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem cosine_single_energy :
    dirichletEnergy (baseMode 1 (Finsupp.single 0 1)) = Real.pi := by
  rw [energy_baseMode_formula Nat.one_pos]
  simp [modeFreq]
theorem cosine_single_mass {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bdryL2 (symArcs α 2) (baseMode 1 (Finsupp.single 0 1)) =
      Real.pi * α + Real.sin (Real.pi * α) :=
  (cosine_window_mass ha).trans (cosine_arcs_mass α)
theorem oddCosInf_le_cosine {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosInf α ≤ Real.pi / (Real.pi * α + Real.sin (Real.pi * α)) := by
  have h := oddCosInf_le (oddCos_single_mass_pos ha)
  rw [oddCosQuot, cosine_single_energy, cosine_single_mass ha] at h
  exact h
theorem oddCosRecip_cosine_bound {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    α + Real.sin (Real.pi * α) / Real.pi ≤ oddCosRecip α := by
  have h := inv_anti₀ (zero_lt_one.trans_le (one_le_oddCosInf ha)) (oddCosInf_le_cosine ha)
  rw [inv_div, add_div, mul_comm Real.pi α, mul_div_cancel_right₀ _ Real.pi_pos.ne',
    mul_comm α Real.pi] at h
  rw [oddCosRecip_interior ha]
  exact h
theorem lt_oddCosRecip {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    α < oddCosRecip α := by
  have h := cosine_arcs_value ha
  rw [cosine_arcs_mass] at h
  have hp : 0 < Real.sin (Real.pi * α) := by linarith only [h]
  exact (lt_add_of_pos_right α (div_pos hp Real.pi_pos)).trans_le
    (oddCosRecip_cosine_bound ha)
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem bandProfile_pos {N : ℕ} (hN : 0 < N) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bandProfile N α := by
  have hs : (Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ).support ⊆ Finset.range N := by
    simpa using hN
  refine lt_of_lt_of_le ?_ (bandRatio_le_bandProfile hs α)
  rw [bandRatio, cosine_single_energy]
  exact div_pos (oddCos_single_mass_pos ha) Real.pi_pos
theorem oddCosRecip_le_bandProfile {N : ℕ} (hN : 0 < N)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip α ≤ bandProfile N α + 1 / (2 * (N : ℝ) + 1) := by
  have hc := bandProfile_pos hN ha
  have hd : 0 < 1 / (2 * (N : ℝ) + 1) :=
    one_div_pos.mpr (add_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hN)) one_pos)
  have hΓ : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  apply oddCosRecip_le_of_mass ha (add_pos hc hd)
  intro a
  rw [energy_band_split N a]
  exact band_mass_le hΓ (eval_band_split N a) hc hd
    (mass_le_bandProfile (lowBand_support N a) α) (highBand_mass_le hΓ N a)
theorem oddCosRecip_band_error {N : ℕ} (hN : 0 < N)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    |oddCosRecip α - bandProfile N α| ≤ 1 / (2 * (N : ℝ) + 1) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (bandProfile_le_oddCosRecip N ha))]
  linarith only [oddCosRecip_le_bandProfile hN ha]
end SteklovOdd

namespace SteklovOdd
open Filter Set
theorem band_error_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → 1 / (2 * (n : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hp : 0 < N := Nat.cast_pos.mp ((one_div_pos.mpr hε).trans hN)
  refine ⟨N, hp, ?_⟩
  intro n hn
  have h := hN.trans_le (Nat.cast_le.mpr hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he : 1 / ε < 2 * (n : ℝ) + 1 := by linarith only [h, hn0]
  have hpos := (one_div_pos.mpr hε).trans he
  rw [div_lt_iff₀ hpos, mul_comm]
  exact (div_lt_iff₀ hε).mp he
theorem bandProfile_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Ioo (0 : ℝ) 1,
      |oddCosRecip t - bandProfile n t| < ε := by
  intro ε hε
  obtain ⟨N, hp, h⟩ := band_error_small hε
  exact ⟨N, fun n hn _ ht => (oddCosRecip_band_error (hp.trans_le hn) ht).trans_lt (h n hn)⟩
theorem tendsto_bandProfile {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => bandProfile n t) atTop (nhds (oddCosRecip t)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := bandProfile_uniform ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, abs_sub_comm]
  exact hN n hn t ht
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem split_cosine_sum (a : ℕ →₀ ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ a.support, g i (a i)) =
      g 0 (a 0) + ∑ i ∈ (a.erase 0).support, g i ((a.erase 0) i) :=
  (Finsupp.add_sum_erase' a 0 g hg).symm
theorem cosine_split (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode 1 a) x = a 0 * Real.cos x + trigEval (baseMode 1 (a.erase 0)) x := by
  rw [eval_baseMode, eval_baseMode]
  refine (split_cosine_sum a (fun i b => b * Real.cos ((modeFreq 1 i : ℝ) * x))
    (fun _ => zero_mul _)).trans ?_
  rw [show modeFreq 1 0 = 1 from rfl, Nat.cast_one, one_mul]
theorem cosine_full_split (a : ℕ →₀ ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 a) x) ^ 2) =
      Real.pi * (a 0) ^ 2 +
        (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 (a.erase 0)) x) ^ 2) := by
  rw [full_baseMode_mass, full_baseMode_mass, ← mul_add]
  exact congrArg (Real.pi * ·) (split_cosine_sum a (fun _ b => b ^ 2) (by simp))
theorem cosine_tail_energy (a : ℕ →₀ ℝ) :
    Real.pi * (a 0) ^ 2 +
      3 * (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 (a.erase 0)) x) ^ 2) ≤
      dirichletEnergy (baseMode 1 a) := by
  rw [full_baseMode_mass, energy_baseMode_formula Nat.one_pos,
    mul_left_comm (3 : ℝ) Real.pi, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [split_cosine_sum a (fun i b => (modeFreq 1 i : ℝ) * b ^ 2) (by simp),
    show modeFreq 1 0 = 1 from rfl, Nat.cast_one, one_mul, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro i hi
  rw [Finsupp.support_erase] at hi
  have h := (Finset.mem_erase.mp hi).1
  have hf : 3 ≤ modeFreq 1 i := by
    simp only [modeFreq, Nat.mul_one]
    omega
  have hr : (3 : ℝ) ≤ modeFreq 1 i := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le.mpr hf : ((3 : ℕ) : ℝ) ≤ modeFreq 1 i)
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def cosineFraction (α : ℝ) : ℝ :=
  α + Real.sin (Real.pi * α) / Real.pi
theorem cosineFraction_bounds {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    cosineFraction α ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp := mul_pos Real.pi_pos ha.1
  have hu : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hs : Real.sin (Real.pi * α) < Real.pi - Real.pi * α := by
    have hd := sub_pos.mpr hu
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hd
      Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
    rw [Real.sin_zero, sub_zero, sub_zero] at he
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (hx.2.le.trans (sub_le_self _ hp.le)) hx.1
    rw [Real.cos_zero, he, Real.sin_pi_sub] at hc
    exact (div_lt_one hd).mp hc
  refine ⟨add_pos ha.1 (div_pos (Real.sin_pos_of_pos_of_lt_pi hp hu) Real.pi_pos), ?_⟩
  unfold cosineFraction
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ Real.pi_pos, sub_mul, one_mul, mul_comm α]
  exact hs
theorem cosine_head_mass {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    (∫ x in symArcs α 2, (c * Real.cos x) ^ 2) =
      cosineFraction α * (Real.pi * c ^ 2) := by
  have he (x : ℝ) : trigEval (baseMode 1 (Finsupp.single 0 1)) x = Real.cos x := by
    simp [eval_baseMode, modeFreq]
  have hm := cosine_single_mass ha
  unfold bdryL2 at hm
  simp only [he] at hm
  simp only [mul_pow]
  rw [MeasureTheory.integral_const_mul, hm, cosineFraction, ← mul_assoc, add_mul,
    div_mul_cancel₀ _ Real.pi_pos.ne', mul_comm α, mul_comm (c ^ 2)]
theorem cosine_head_full (c : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (c * Real.cos x) ^ 2) = Real.pi * c ^ 2 := by
  have hf : (∫ x in (0 : ℝ)..2 * Real.pi, (Real.cos x) ^ 2) = Real.pi := by
    have h := full_cosine_pair Nat.one_pos Nat.one_pos
    rw [if_pos rfl] at h
    simpa only [Nat.cast_one, one_mul, pow_two] using h
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, hf, mul_comm]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def windowMoment (α w : ℝ) : ℝ :=
  if w = 0 then Real.pi * α else 2 * Real.sin (w * (Real.pi * α / 2)) / w
noncomputable def bandEntry (α : ℝ) (i j : ℕ) : ℝ :=
  windowMoment α (2 * ((i : ℝ) - j)) + windowMoment α (2 * ((i : ℝ) + j + 1))
theorem integral_windowMoment (α w : ℝ) :
    (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), Real.cos (w * x)) =
      windowMoment α w := by
  by_cases hw : w = 0
  · rw [windowMoment, if_pos hw]
    simp only [hw, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · have hd (t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (w * x) / w)
        (Real.cos (w * t)) t := by
      simpa only [mul_one, mul_div_cancel_right₀ _ hw] using
        (((hasDerivAt_id' t).const_mul w).sin.div_const w)
    have hc : Continuous (fun x : ℝ => Real.cos (w * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _), mul_neg, Real.sin_neg, windowMoment, if_neg hw]
    ring
theorem integral_bandEntry (α : ℝ) (i j : ℕ) :
    2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2),
      Real.cos ((modeFreq 1 i : ℝ) * x) * Real.cos ((modeFreq 1 j : ℝ) * x)) =
        bandEntry α i j := by
  let d := 2 * ((i : ℝ) - j)
  let s := 2 * ((i : ℝ) + j + 1)
  have hd : d = (modeFreq 1 i : ℝ) - (modeFreq 1 j : ℝ) := by
    simp only [d, modeFreq, Nat.mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hs : s = (modeFreq 1 i : ℝ) + (modeFreq 1 j : ℝ) := by
    simp only [s, modeFreq, Nat.mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have he (x : ℝ) :
      2 * (Real.cos ((modeFreq 1 i : ℝ) * x) * Real.cos ((modeFreq 1 j : ℝ) * x)) =
        Real.cos (d * x) + Real.cos (s * x) := by
    rw [hd, hs, sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  have hc (w : ℝ) : Continuous (fun x : ℝ => Real.cos (w * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [← intervalIntegral.integral_const_mul, bandEntry]
  simp only [he]
  rw [intervalIntegral.integral_add ((hc d).intervalIntegrable _ _) ((hc s).intervalIntegrable _ _),
    integral_windowMoment, integral_windowMoment]
theorem band_gram {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) =
      ∑ i ∈ a.support, ∑ j ∈ a.support, a i * a j * bandEntry α i j := by
  have hp : Function.Periodic (fun x => (trigEval (baseMode 1 a) x) ^ 2) Real.pi := by
    intro x
    have h := eval_baseMode_anti Nat.one_pos a x
    rw [Nat.mul_one, Nat.cast_ofNat, show 2 * Real.pi / 2 = Real.pi by ring] at h
    simp only [h, neg_sq]
  have hc : Continuous (fun x => (trigEval (baseMode 1 a) x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  let C (i : ℕ) (x : ℝ) := a i * Real.cos ((modeFreq 1 i : ℝ) * x)
  let F (x : ℝ) := ∑ i ∈ a.support, C i x
  have hC (i : ℕ) : Continuous (C i) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hF : Continuous F := by
    unfold F
    exact continuous_finsetSum a.support (fun i _ => hC i)
  have hpair (i j : ℕ) :
      2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), C i x * C j x) =
        a i * a j * bandEntry α i j := by
    have he (x : ℝ) : C i x * C j x = a i * a j *
        (Real.cos ((modeFreq 1 i : ℝ) * x) * Real.cos ((modeFreq 1 j : ℝ) * x)) := by
      unfold C
      ring
    simp only [he]
    rw [intervalIntegral.integral_const_mul, mul_left_comm (2 : ℝ), integral_bandEntry]
  have he (x : ℝ) : F x ^ 2 = ∑ i ∈ a.support, C i x * F x := by
    rw [pow_two]
    exact Finset.sum_mul a.support (fun i => C i x) (F x)
  rw [bdryL2, two_arc_window_integral ha hc hp]
  simp only [eval_baseMode]
  change 2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), F x ^ 2) = _
  simp only [he]
  rw [intervalIntegral.integral_finsetSum (s := a.support) (f := fun i x => C i x * F x)
    (fun i _ => ((hC i).mul hF).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [F, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s := a.support) (f := fun j x => C i x * C j x)
    (fun j _ => ((hC i).mul (hC j)).intervalIntegrable _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hpair i j)
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def matrixMass {N : ℕ} (α : ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, v i * v j * bandEntry α i.val j.val
noncomputable def matrixEnergy {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Real.pi * ∑ i : Fin N, (2 * (i.val : ℝ) + 1) * (v i) ^ 2
noncomputable def matrixRatio {N : ℕ} (α : ℝ) (v : Fin N → ℝ) : ℝ :=
  matrixMass α v / matrixEnergy v
noncomputable def matrixProfile (N : ℕ) (α : ℝ) : ℝ :=
  sSup (Set.range (matrixRatio (N := N) α))
private theorem finite_band_sum {N : ℕ} {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ a.support, g i (a i)) = ∑ i : Fin N, g i.val (a i.val) :=
  (Finsupp.sum_of_support_subset a hs g (fun i _ => hg i)).trans
    (Finset.sum_range (n := N) (fun i => g i (a i)))
theorem band_mass_eq_matrixMass {N : ℕ} {α : ℝ} {a : ℕ →₀ ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hs : a.support ⊆ Finset.range N) :
    bdryL2 (symArcs α 2) (baseMode 1 a) = matrixMass α (fun i : Fin N => a i.val) := by
  rw [band_gram ha, matrixMass]
  refine (finite_band_sum hs
    (fun i u => ∑ j ∈ a.support, u * a j * bandEntry α i j) (by simp)).trans ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  exact finite_band_sum hs (fun j u => a i.val * u * bandEntry α i.val j) (by simp)
theorem band_energy_eq_matrixEnergy {N : ℕ} {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N) :
    dirichletEnergy (baseMode 1 a) = matrixEnergy (fun i : Fin N => a i.val) := by
  rw [energy_baseMode_formula Nat.one_pos, matrixEnergy]
  apply congrArg (Real.pi * ·)
  simpa only [modeFreq, Nat.mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    using finite_band_sum hs (fun i u => (modeFreq 1 i : ℝ) * u ^ 2) (by simp)
theorem bandRatio_eq_matrixRatio {N : ℕ} {α : ℝ} {a : ℕ →₀ ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hs : a.support ⊆ Finset.range N) :
    bandRatio α a = matrixRatio α (fun i : Fin N => a i.val) := by
  rw [bandRatio, band_mass_eq_matrixMass ha hs, band_energy_eq_matrixEnergy hs, matrixRatio]
theorem exists_band_extension {N : ℕ} (v : Fin N → ℝ) :
    ∃ a : ℕ →₀ ℝ, a.support ⊆ Finset.range N ∧ (fun i : Fin N => a i.val) = v := by
  let x (i : ℕ) := if h : i < N then v ⟨i, h⟩ else 0
  have hx : ∀ i, x i ≠ 0 → i ∈ Finset.range N := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra hn
    exact hi (by simp only [x, dif_neg hn])
  refine ⟨Finsupp.onFinset (Finset.range N) x hx, Finsupp.support_onFinset_subset, ?_⟩
  funext i
  simp only [Finsupp.onFinset_apply, x, dif_pos i.isLt]
theorem bandValues_eq_matrixRange (N : ℕ) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bandValues N α = Set.range (matrixRatio (N := N) α) := by
  ext z
  constructor
  · rintro ⟨a, hs, rfl⟩
    exact ⟨_, (bandRatio_eq_matrixRatio ha hs).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨a, hs, hv⟩ := exists_band_extension v
    refine ⟨a, hs, ?_⟩
    rw [bandRatio_eq_matrixRatio ha hs, hv]
theorem bandProfile_eq_matrixProfile (N : ℕ) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bandProfile N α = matrixProfile N α :=
  congrArg sSup (bandValues_eq_matrixRange N ha)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
private theorem half_cos_integral (a : ℝ) (ha : Real.sin (a * Real.pi) = 0) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (a * x)) = if a = 0 then Real.pi else 0 := by
  by_cases hz : a = 0
  · simp [hz]
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (a * x) / a)
      (Real.cos (a * t)) t := by
    simpa only [mul_one, mul_div_cancel_right₀ _ hz] using
      (((hasDerivAt_id' t).const_mul a).sin.div_const a)
  have hc : Continuous (fun x : ℝ => Real.cos (a * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _), ha, mul_zero, Real.sin_zero, sub_self, if_neg hz]
private theorem half_trig_pair (i j : ℕ) :
    ((∫ x in (0 : ℝ)..Real.pi, Real.cos (((i + 1 : ℕ) : ℝ) * x) *
      Real.cos (((j + 1 : ℕ) : ℝ) * x)) = if i = j then Real.pi / 2 else 0) ∧
    ((∫ x in (0 : ℝ)..Real.pi, Real.sin (((i + 1 : ℕ) : ℝ) * x) *
      Real.sin (((j + 1 : ℕ) : ℝ) * x)) = if i = j then Real.pi / 2 else 0) := by
  let a : ℝ := ((i + 1 : ℕ) : ℝ)
  let b : ℝ := ((j + 1 : ℕ) : ℝ)
  have ha : Real.sin (a * Real.pi) = 0 := Real.sin_nat_mul_pi (i + 1)
  have hb : Real.sin (b * Real.pi) = 0 := Real.sin_nat_mul_pi (j + 1)
  have hp : 0 < a + b :=
    add_pos (Nat.cast_pos.mpr (Nat.succ_pos i)) (Nat.cast_pos.mpr (Nat.succ_pos j))
  have hz : a - b = 0 ↔ i = j := by
    rw [sub_eq_zero]
    simp [a, b]
  have hd := half_cos_integral (a - b) (by rw [sub_mul, Real.sin_sub, ha, hb]; ring)
  have hs := half_cos_integral (a + b) (by rw [add_mul, Real.sin_add, ha, hb]; ring)
  have hc (w : ℝ) : Continuous (fun x => Real.cos (w * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have ht (w : ℝ) : Continuous (fun x => Real.sin (w * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcc : IntervalIntegrable (fun x => Real.cos (a*x) * Real.cos (b*x)) volume 0 Real.pi := ((hc a).mul (hc b)).intervalIntegrable 0 Real.pi (μ := volume)
  have htt : IntervalIntegrable (fun x => Real.sin (a*x) * Real.sin (b*x)) volume 0 Real.pi := ((ht a).mul (ht b)).intervalIntegrable 0 Real.pi (μ := volume)
  simp only [sub_mul, Real.cos_sub, hz] at hd
  simp only [add_mul, Real.cos_add, if_neg hp.ne'] at hs
  rw [intervalIntegral.integral_add hcc htt] at hd
  rw [intervalIntegral.integral_sub hcc htt] at hs
  change ((∫ x in (0 : ℝ)..Real.pi, Real.cos (a * x) * Real.cos (b * x)) =
    if i = j then Real.pi / 2 else 0) ∧
    ((∫ x in (0 : ℝ)..Real.pi, Real.sin (a * x) * Real.sin (b * x)) =
    if i = j then Real.pi / 2 else 0)
  by_cases h : i = j
  · rw [if_pos h] at hd ⊢
    constructor <;> linarith only [hd, hs]
  · rw [if_neg h] at hd ⊢
    constructor <;> linarith only [hd, hs]
theorem half_cosine_pair (i j : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (((i + 1 : ℕ) : ℝ) * x) *
      Real.cos (((j + 1 : ℕ) : ℝ) * x)) = if i = j then Real.pi / 2 else 0 :=
  (half_trig_pair i j).1
theorem half_sine_pair (i j : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin (((i + 1 : ℕ) : ℝ) * x) *
      Real.sin (((j + 1 : ℕ) : ℝ) * x)) = if i = j then Real.pi / 2 else 0 :=
  (half_trig_pair i j).2
private noncomputable def halfSum (U : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, v i * U i x
private theorem halfSum_continuous {U : ℕ → ℝ → ℝ} (hU : ∀ i, Continuous (U i))
    (v : ℕ → ℝ) (N : ℕ) : Continuous (halfSum U v N) := by
  unfold halfSum
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (hU i)
private theorem halfSum_integral {U : ℕ → ℝ → ℝ} (hU : ∀ i, Continuous (U i))
    {f : ℝ → ℝ} (hf : Continuous f) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, f x * halfSum U v N x) =
      ∑ i ∈ Finset.range N, v i * ∫ x in (0 : ℝ)..Real.pi, f x * U i x := by
  simp only [halfSum, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
    (f := fun i x => f x * (v i * U i x))
    (fun i _ => (hf.mul (continuous_const.mul (hU i))).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  exact mul_left_comm _ _ _
private theorem halfSum_sq {U : ℕ → ℝ → ℝ} (hU : ∀ i, Continuous (U i))
    (ho : ∀ i j, (∫ x in (0 : ℝ)..Real.pi, U i x * U j x) =
      if i = j then Real.pi / 2 else 0) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (halfSum U v N x) ^ 2) =
      Real.pi / 2 * ∑ i ∈ Finset.range N, (v i) ^ 2 := by
  have hs := halfSum_continuous hU v N
  simp only [pow_two]
  rw [halfSum_integral hU hs, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have he (x : ℝ) : halfSum U v N x * U i x = U i x * halfSum U v N x := mul_comm _ _
  simp only [he]
  rw [halfSum_integral hU (hU i), Finset.sum_eq_single_of_mem i hi]
  · rw [ho, if_pos rfl]
    ring
  · intro j _ hji
    rw [ho, if_neg hji.symm, mul_zero]
private theorem halfSum_bessel {U : ℕ → ℝ → ℝ} (hU : ∀ i, Continuous (U i))
    (ho : ∀ i j, (∫ x in (0 : ℝ)..Real.pi, U i x * U j x) =
      if i = j then Real.pi / 2 else 0) {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ) :
    (2 / Real.pi) * ∑ i ∈ Finset.range N, (∫ x in (0 : ℝ)..Real.pi, f x * U i x) ^ 2 ≤
      ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
  let m (i : ℕ) := ∫ x in (0 : ℝ)..Real.pi, f x * U i x
  let S := halfSum U m N
  let C := Real.pi / 2
  have hS : Continuous S := halfSum_continuous hU m N
  have hs : (∫ x in (0 : ℝ)..Real.pi, S x ^ 2) = C * ∑ i ∈ Finset.range N, m i ^ 2 :=
    halfSum_sq hU ho m N
  have hm : (∫ x in (0 : ℝ)..Real.pi, f x * S x) = ∑ i ∈ Finset.range N, m i ^ 2 := by
    simpa only [S, m, pow_two] using halfSum_integral hU hf m N
  have h₁ : Continuous (fun x => C ^ 2 * f x ^ 2) := continuous_const.mul (hf.pow 2)
  have h₂ : Continuous (fun x => (2 * C) * (f x * S x)) := continuous_const.mul (hf.mul hS)
  have h : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, (C * f x - S x) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le fun _ => sq_nonneg _
  have he (x : ℝ) : (C * f x - S x) ^ 2 =
      (C ^ 2 * f x ^ 2 - (2 * C) * (f x * S x)) + S x ^ 2 := by ring
  simp only [he] at h
  rw [intervalIntegral.integral_add (f := fun x => C ^ 2 * f x ^ 2 - (2 * C) * (f x * S x))
      (g := fun x => S x ^ 2) ((h₁.sub h₂).intervalIntegrable _ _)
      ((hS.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hm, hs] at h
  have hb : ∑ i ∈ Finset.range N, m i ^ 2 ≤ C * ∫ x in (0 : ℝ)..Real.pi, f x ^ 2 := by
    apply le_of_mul_le_mul_left _ (half_pos Real.pi_pos : 0 < C)
    unfold C at h ⊢
    linarith only [h]
  change 2 / Real.pi * (∑ i ∈ Finset.range N, m i ^ 2) ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  unfold C at hb
  linarith only [hb]
noncomputable def cosMoment (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos (((i + 1 : ℕ) : ℝ) * x)
noncomputable def sinMoment (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (((i + 1 : ℕ) : ℝ) * x)
noncomputable def halfSeries (v : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, v i * Real.cos (((i + 1 : ℕ) : ℝ) * x)
private theorem half_cos_continuous (i : ℕ) :
    Continuous (fun x => Real.cos (((i + 1 : ℕ) : ℝ) * x)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)
theorem continuous_halfSeries (v : ℕ → ℝ) (N : ℕ) : Continuous (halfSeries v N) :=
  halfSum_continuous (U := fun i x => Real.cos (((i + 1 : ℕ) : ℝ) * x))
    half_cos_continuous v N
theorem halfSeries_sq (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (halfSeries v N x) ^ 2) =
      Real.pi / 2 * ∑ i ∈ Finset.range N, (v i) ^ 2 :=
  halfSum_sq (U := fun i x => Real.cos (((i + 1 : ℕ) : ℝ) * x))
    half_cos_continuous half_cosine_pair v N
theorem halfSeries_mean (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, halfSeries v N x) = 0 := by
  unfold halfSeries
  rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
    (f := fun i x => v i * Real.cos (((i + 1 : ℕ) : ℝ) * x))
    (fun i _ => (continuous_const.mul (half_cos_continuous i)).intervalIntegrable _ _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hp : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  rw [intervalIntegral.integral_const_mul, half_cos_integral _ (Real.sin_nat_mul_pi (i + 1)),
    if_neg hp.ne', mul_zero]
theorem integral_mul_halfSeries {f : ℝ → ℝ} (hf : Continuous f) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, f x * halfSeries v N x) =
      ∑ i ∈ Finset.range N, v i * cosMoment f i :=
  halfSum_integral (U := fun i x => Real.cos (((i + 1 : ℕ) : ℝ) * x))
    half_cos_continuous hf v N
theorem cosMoment_bessel {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ) :
    (2 / Real.pi) * ∑ i ∈ Finset.range N, (cosMoment f i) ^ 2 ≤
      ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 :=
  halfSum_bessel (U := fun i x => Real.cos (((i + 1 : ℕ) : ℝ) * x))
    half_cos_continuous half_cosine_pair hf N
theorem sinMoment_bessel {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ) :
    (2 / Real.pi) * ∑ i ∈ Finset.range N, (sinMoment f i) ^ 2 ≤
      ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 :=
  halfSum_bessel (U := fun i x => Real.sin (((i + 1 : ℕ) : ℝ) * x))
    (fun _ => Real.continuous_sin.comp (continuous_const.mul continuous_id))
    half_sine_pair hf N
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem emptySector_mass_le {Γ : Set ℝ} (hm : MeasurableSet Γ) (p : TrigPoly)
    {a b : ℝ} (hab : a < b) (h : (∫ x in a..b, diskDensity Γ x) = 0) :
    (∫ x in a..b, diskDensity Γ x * (trigEval p x) ^ 2) ≤ 0 := by
  have hc : IsCompact (Set.Icc a b) := isCompact_Icc
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (analyticOnNhd_trigEval p).continuous.pow 2
  obtain ⟨M, hM⟩ := (hc.image hg).bddAbove
  calc
    _ ≤ ∫ x in a..b, diskDensity Γ x * M := by
      refine intervalIntegral.integral_mono_on hab.le (diskDensity_mul_integrable hm hg a b)
        ((diskDensity_integrable hm a b).mul_const M) ?_
      intro x hx
      exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) (diskDensity_range Γ x).1
    _ = 0 := by rw [intervalIntegral.integral_mul_const, h, zero_mul]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
theorem exists_weighted_cuts {w : ℝ → ℝ} {d T Q : ℝ}
    (hd : 0 < d) (hw : ∀ x, d ≤ w x)
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (hp : Function.Periodic w T) (ht : (∫ x in (0 : ℝ)..T, w x) = Q) :
    ∃ X : ℝ → ℝ, Continuous X ∧ StrictMono X ∧ X 0 = 0 ∧
      (∀ z, X (z + Q) = X z + T) ∧
      ∀ z q : ℝ, (∫ x in X z..X (z + q), w x) = q := by
  let A : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, w x
  have hc : Continuous A := intervalIntegral.continuous_primitive hi 0
  have h0 : A 0 = 0 := intervalIntegral.integral_same
  have hadd (a b : ℝ) : A a + (∫ x in a..b, w x) = A b :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
  have hlo (a b : ℝ) (hab : a ≤ b) : (b - a) * d ≤ A b - A a := by
    have h := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := d)) (hi a b) (fun x _ => hw x)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith only [h, hadd a b]
  have hm : StrictMono A := by
    intro a b hab
    exact sub_pos.mp ((mul_pos (sub_pos.mpr hab) hd).trans_le (hlo a b hab.le))
  have hs : Function.Surjective A := by
    intro y
    have he : y / d * d = y := div_mul_cancel₀ _ hd.ne'
    rcases le_total 0 y with hy | hy
    · have h := div_nonneg hy hd.le
      have hb := hlo 0 (y / d) h
      rw [sub_zero, he, h0, sub_zero] at hb
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc h hc.continuousOn
        (show y ∈ Set.Icc (A 0) (A (y / d)) from ⟨h0.le.trans hy, hb⟩)
      exact ⟨x, hx⟩
    · have h := div_nonpos_of_nonpos_of_nonneg hy hd.le
      have hb := hlo (y / d) 0 h
      rw [zero_sub, neg_mul, he, h0, zero_sub, neg_le_neg_iff] at hb
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc h hc.continuousOn
        (show y ∈ Set.Icc (A (y / d)) (A 0) from ⟨hb, hy.trans h0.ge⟩)
      exact ⟨x, hx⟩
  choose X hX using hs
  have hx : StrictMono X := by
    intro a b hab
    apply hm.lt_iff_lt.mp
    rwa [hX, hX]
  have hsurj : Function.Surjective X := fun t => ⟨A t, hm.injective (hX (A t))⟩
  refine ⟨X, hx.monotone.continuous_of_surjective hsurj, hx,
    hm.injective ((hX 0).trans h0.symm), ?_, ?_⟩
  · intro z
    apply hm.injective
    rw [hX, ← hadd (X z) (X z + T), hX, hp.intervalIntegral_add_eq (X z) 0,
      zero_add, ht]
  · intro z q
    have h := hadd (X z) (X (z + q))
    rw [hX, hX] at h
    exact add_left_cancel h
theorem affine_weight_integral {ρ : ℝ → ℝ} {a b : ℝ}
    (hi : IntervalIntegrable ρ volume a b) (d s : ℝ) :
    (∫ x in a..b, d + s * ρ x) = (b - a) * d + s * ∫ x in a..b, ρ x := by
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul s),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
theorem affine_cut_fraction {ρ : ℝ → ℝ} {a b d s q : ℝ}
    (hi : IntervalIntegrable ρ volume a b)
    (hr : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) (hab : a < b)
    (he : (∫ x in a..b, d + s * ρ x) = q) :
    (∫ x in a..b, ρ x) / (b - a) ∈ Set.Icc (0 : ℝ) 1 ∧
      (b - a) * (d + s * ((∫ x in a..b, ρ x) / (b - a))) = q := by
  have hw := sub_pos.mpr hab
  have h₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun x => (hr x).1)
  have h₁ := intervalIntegral.integral_mono_on hab.le hi
    (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => (hr x).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h₁
  refine ⟨⟨div_nonneg h₀ hw.le, (div_le_one hw).mpr h₁⟩, ?_⟩
  rw [affine_weight_integral hi] at he
  rw [mul_add, mul_left_comm (b - a) s, mul_div_cancel₀ _ hw.ne', he]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
theorem exists_affine_cuts {ρ : ℝ → ℝ} {d s T α Q : ℝ}
    (hd : 0 < d) (hs : 0 ≤ s)
    (hi : ∀ a b, IntervalIntegrable ρ volume a b)
    (hr : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) (hp : Function.Periodic ρ T)
    (hm : (∫ x in (0 : ℝ)..T, ρ x) = T * α) (hQ : Q = T * (d + s * α)) :
    ∃ X : ℝ → ℝ, Continuous X ∧ StrictMono X ∧ X 0 = 0 ∧
      (∀ z, X (z + Q) = X z + T) ∧
      ∀ z q : ℝ, 0 < q →
        ∃ t ∈ Set.Icc (0 : ℝ) 1,
          (∫ x in X z..X (z + q), ρ x) = (X (z + q) - X z) * t ∧
          (X (z + q) - X z) * (d + s * t) = q := by
  let w : ℝ → ℝ := fun x => d + s * ρ x
  have hw (x : ℝ) : d ≤ w x := le_add_of_nonneg_right (mul_nonneg hs (hr x).1)
  have hwi (a b : ℝ) : IntervalIntegrable w volume a b :=
    intervalIntegrable_const.add ((hi a b).const_mul s)
  have hwp : Function.Periodic w T := by
    intro x
    simp only [w, hp x]
  have hwt : (∫ x in (0 : ℝ)..T, w x) = Q := by
    unfold w
    rw [affine_weight_integral (hi 0 T), sub_zero, hm, hQ]
    ring
  obtain ⟨X, hc, hx, h0, ht, he⟩ := exists_weighted_cuts hd hw hwi hwp hwt
  refine ⟨X, hc, hx, h0, ht, ?_⟩
  intro z q hq
  have hab := hx (lt_add_of_pos_right z hq)
  obtain ⟨hf, hcost⟩ := affine_cut_fraction (hi _ _) hr hab (he z q)
  exact ⟨_, hf, (mul_div_cancel₀ _ (sub_pos.mpr hab).ne').symm, hcost⟩
end SteklovOdd

namespace SteklovOdd
section Sector
variable {ι : Type*}
variable {F P : ℝ → ℝ} {α q π₀ : ℝ}
variable {width frac mass energy : ι → ℝ}
variable [Fintype ι]
theorem sectorSum
    (hπ : 0 < π₀)
    (hc : ∀ i, width i * F (frac i) ≤ q)
    (he : ∀ i, 0 ≤ energy i)
    (hb : ∀ i, mass i ≤ (width i * F (frac i) / π₀) * energy i) :
    (∑ i, mass i) ≤ (q / π₀) * ∑ i, energy i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (hb i).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hc i) hπ.le) (he i))
theorem sectorRayleigh
    (hπ : 0 < π₀) (hq : 0 < q)
    (hc : ∀ i, width i * F (frac i) ≤ q)
    (he : ∀ i, 0 ≤ energy i)
    (hb : ∀ i, mass i ≤ (width i * F (frac i) / π₀) * energy i)
    (hm : 0 < ∑ i, mass i) :
    π₀ / q ≤ (∑ i, energy i) / ∑ i, mass i := by
  have h := sectorSum hπ hc he hb
  rw [div_mul_eq_mul_div] at h
  rw [div_le_div_iff₀ hq hm, mul_comm π₀, mul_comm _ q]
  exact (le_div_iff₀ hπ).mp h
end Sector
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
def SectorEstimate (m : ℕ) (Γ : Set ℝ) (p : TrigPoly) (F : ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ width frac mass energy : Fin m → ℝ,
    bdryL2 Γ p = (∑ i, mass i) ∧
    dirichletEnergy p = (∑ i, energy i) ∧
    (∀ i, width i * F (frac i) ≤ q) ∧
    (∀ i, 0 ≤ energy i) ∧
    (∀ i, mass i ≤ (width i * F (frac i) / Real.pi) * energy i)
theorem lower_of_moving_sectors {k : ℕ} (hk : Odd k) {Γ : Set ℝ}
    {F : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hne : ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u)
    (hbd : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      BddAbove (trialValues Γ u))
    (hmove : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      ∃ A : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
        ContinuousOn A (Set.Icc 0 q) ∧
        (∀ i j, A q i j = A 0 (finRotate (k + 1) i) j) ∧
        ∀ z ∈ Set.Icc (0 : ℝ) q, ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          (∀ i, ∑ j, A z i j * c j = 0) →
          SectorEstimate (k + 1) Γ (∑ j, c j • u j) F q) :
    Real.pi / q ≤ steklovEig k Γ := by
  apply steklovEig_lower hne hbd
  intro u hu
  obtain ⟨A, hA, hcycle, hsector⟩ := hmove u hu
  obtain ⟨z, hz, c, hc, hzero⟩ :=
    exists_zero_moments_of_row_cycle (Nat.succ_pos k) hk.add_one hq.le A hA hcycle
  obtain ⟨w, t, B, E, hB, hE, hcost, hpos, hlocal⟩ := hsector z hz c hc hzero
  refine ⟨c, hc, ?_⟩
  have hm := hu c hc
  rw [hB] at hm
  unfold trialQuot
  rw [hB, hE]
  exact sectorRayleigh Real.pi_pos hq hcost hpos hlocal hm
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
variable {k : ℕ} {X : ℝ → ℝ} {q T : ℝ}
theorem sum_cut_integrals (hX : ∀ t, X (t + ((k : ℝ) + 1) * q) = X t + T)
    {g : ℝ → ℝ} (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hp : Function.Periodic g T) (z : ℝ) :
    (∑ i : Fin (k + 1), ∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
      g x) = ∫ x in (0 : ℝ)..T, g x := by
  let a : ℕ → ℝ := fun i => X (z + (i : ℝ) * q)
  have he (i : ℕ) : a (i + 1) = X (z + (i : ℝ) * q + q) := by
    unfold a
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := k + 1)
    (fun i _ => hi (a i) (a (i + 1)))
  rw [← Fin.sum_univ_eq_sum_range] at h
  have ha : a 0 = X z := by simp [a]
  have hb : a (k + 1) = X z + T := by
    unfold a
    rw [Nat.cast_add, Nat.cast_one, hX]
  rw [ha, hb, hp.intervalIntegral_add_eq (X z) 0, zero_add] at h
  simp only [he] at h
  exact h
def ReflectedBound (ρ F : ℝ → ℝ) (p : TrigPoly) : Prop :=
  ∃ e : ℝ → ℝ, (∀ a b, IntervalIntegrable e volume a b) ∧
    Function.Periodic e (2 * Real.pi) ∧ (∀ x, 0 ≤ e x) ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, e x) = dirichletEnergy p ∧
    ∀ a b t : ℝ, a < b → b < a + 2 * Real.pi → t ∈ Set.Icc (0 : ℝ) 1 →
      (∫ x in a..b, ρ x) = (b - a) * t →
      (∫ x in a..b, ρ x * trigEval p x) = 0 →
      (∫ x in a..b, ρ x * (trigEval p x) ^ 2) ≤
        ((b - a) * F t / Real.pi) * ∫ x in a..b, e x
theorem sectorEstimate_of_cuts {Γ : Set ℝ} {ρ F : ℝ → ℝ} {p : TrigPoly}
    {d s : ℝ} (hk : 0 < k) (hq : 0 < q)
    (hx : StrictMono X) (hX : ∀ t, X (t + ((k : ℝ) + 1) * q) = X t + 2 * Real.pi)
    (hcost : ∀ y : ℝ, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ x in X y..X (y + q), ρ x) = (X (y + q) - X y) * t ∧
      (X (y + q) - X y) * (d + s * t) = q)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ d + s * t)
    (hi : ∀ a b, IntervalIntegrable (fun x => ρ x * (trigEval p x) ^ 2) volume a b)
    (hp : Function.Periodic (fun x => ρ x * (trigEval p x) ^ 2) (2 * Real.pi))
    (hm : (∫ x in (0 : ℝ)..2 * Real.pi, ρ x * (trigEval p x) ^ 2) = bdryL2 Γ p)
    (hr : ReflectedBound ρ F p) (z : ℝ)
    (hz : ∀ i : Fin (k + 1),
      (∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
        ρ x * trigEval p x) = 0) :
    SectorEstimate (k + 1) Γ p F q := by
  obtain ⟨e, hei, hep, hen, het, hel⟩ := hr
  let y (i : Fin (k + 1)) := z + (i.val : ℝ) * q
  have hab (i : Fin (k + 1)) := hx (lt_add_of_pos_right (y i) hq)
  have hlen (i : Fin (k + 1)) : X (y i + q) < X (y i) + 2 * Real.pi := by
    rw [← hX]
    apply hx
    apply add_lt_add_right
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [add_mul, one_mul]
    exact lt_add_of_pos_left _ (mul_pos hk' hq)
  choose t ht hmass heq using fun i => hcost (y i)
  refine ⟨fun i => X (y i + q) - X (y i), t,
    fun i => ∫ x in X (y i)..X (y i + q), ρ x * (trigEval p x) ^ 2,
    fun i => ∫ x in X (y i)..X (y i + q), e x,
    ((sum_cut_integrals hX hi hp z).trans hm).symm,
    ((sum_cut_integrals hX hei hep z).trans het).symm, ?_, ?_, ?_⟩
  · intro i
    exact (mul_le_mul_of_nonneg_left (hs _ (ht i)) (sub_nonneg.mpr (hab i).le)).trans
      (heq i).le
  · intro i
    exact intervalIntegral.integral_nonneg_of_forall (hab i).le hen
  · intro i
    exact hel _ _ _ (hab i) (hlen i) (ht i) (hmass i) (hz i)
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
def MirrorInequality (Γ : Set ℝ) : Prop :=
  ∀ (p : TrigPoly) (a b t : ℝ), a < b → b < a + 2 * Real.pi → t ∈ Set.Ioc (0 : ℝ) 1 →
    (∫ y in -Real.pi..Real.pi, diskDensity Γ (mirrorArg a b y)) = 2 * Real.pi * t →
    (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * trigEval p (mirrorArg a b y)) = 0 →
    (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * (trigEval p (mirrorArg a b y)) ^ 2) ≤
      oddCosRecip t * (2 * ∫ x in a..b, angularEnergy p x)
theorem mirror_scale {L F E : ℝ} (hL : 0 < L) :
    2 * Real.pi / L * (L * F / Real.pi * E) = F * (2 * E) := by
  have he : 2 * Real.pi / L * L = 2 * Real.pi := div_mul_cancel₀ _ hL.ne'
  rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, he, mul_right_comm 2 Real.pi F,
    mul_div_cancel_right₀ _ Real.pi_pos.ne']
  ring
theorem reflectedBound_of_mirror {Γ : Set ℝ} (hm : MeasurableSet Γ)
    (h : MirrorInequality Γ) (p : TrigPoly) :
    ReflectedBound (diskDensity Γ) oddCosRecip p := by
  refine ⟨angularEnergy p, (continuous_angularEnergy p).intervalIntegrable,
    angularEnergy_periodic p, angularEnergy_nonneg p, angularEnergy_total p, ?_⟩
  intro a b t hab hlen ht hmass hmean
  rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← ht0, mul_zero] at hmass
    rw [← ht0, oddCosRecip_zero, mul_zero, zero_div, zero_mul]
    exact emptySector_mass_le hm p hab hmass
  have hL := sub_pos.mpr hab
  have hm' := integral_mirrorArg hab (diskDensity Γ) (diskDensity_integrable hm)
  rw [hmass, ← mul_assoc, div_mul_cancel₀ _ hL.ne'] at hm'
  have hz := integral_mirrorArg hab (fun x => diskDensity Γ x * trigEval p x)
    (trialColumn_integrable (diskDensity_integrable hm) p)
  rw [hmean, mul_zero] at hz
  have hs := h p a b t hab hlen ⟨ht0, ht.2⟩ hm' hz
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hi := integral_mirrorArg hab (fun x => diskDensity Γ x * (trigEval p x) ^ 2)
    (diskDensity_mul_integrable hm hg)
  refine le_of_mul_le_mul_left ?_ (div_pos Real.two_pi_pos hL)
  rw [mirror_scale hL, ← hi]
  exact hs
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
structure HalfWeight (w : ℝ → ℝ) (t : ℝ) : Prop where
  integrable : IntervalIntegrable w volume 0 Real.pi
  bounds : ∀ x ∈ Icc (0 : ℝ) Real.pi, w x ∈ Icc (0 : ℝ) 1
  mass : (∫ x in (0 : ℝ)..Real.pi, w x) = Real.pi * t
noncomputable def halfMass (w f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, w x * (f x)^2
variable {w f g : ℝ → ℝ} {t : ℝ}
theorem HalfWeight.sq_int (hw : HalfWeight w t) (hf : Continuous f) :
    IntervalIntegrable (fun x => w x * (f x)^2) volume 0 Real.pi :=
  hw.integrable.mul_continuousOn (hf.pow 2).continuousOn
theorem HalfWeight.mass_le (hw : HalfWeight w t) (hf : Continuous f) :
    halfMass w f ≤ ∫ x in (0 : ℝ)..Real.pi, (f x)^2 := by
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (hw.sq_int hf) ((hf.pow 2).intervalIntegrable _ _) ?_
  intro x hx
  exact mul_le_of_le_one_left (sq_nonneg _) (hw.bounds x hx).2
private theorem center_pointwise (f g c d s w : ℝ) (hw : 0 ≤ w) (hs : 0 ≤ s) :
    s * (w * f ^ 2) ≤ (1+s) * (w * (f - (c+g))^2) +
      (1+s)*s * (w * (g-d)^2) + (2*s*(c+d)) * (w*f) := by
  have h := mul_nonneg hw (add_nonneg (sq_nonneg (f - (c+g) - s*(g-d)))
    (mul_nonneg hs (sq_nonneg (c+d))))
  linarith only [h]
theorem HalfWeight.centered_estimate (hw : HalfWeight w t) (hf : Continuous f)
    (hg : Continuous g) (hz : (∫ x in (0 : ℝ)..Real.pi, w x * f x) = 0)
    (c d : ℝ) {s : ℝ} (hs : 0 < s) :
    s * halfMass w f ≤ (1+s) * (∫ x in (0 : ℝ)..Real.pi, (f x - (c + g x))^2) +
      (1+s)*s * halfMass w (fun x => g x - d) := by
  let e := fun x => f x - (c + g x)
  let h := fun x => g x - d
  have he : Continuous e := hf.sub (continuous_const.add hg)
  have hh : Continuous h := hg.sub continuous_const
  have hl := (hw.integrable.mul_continuousOn hf.continuousOn).const_mul (2*s*(c+d))
  have hi := (hw.sq_int he).const_mul (1+s)
  have hj := (hw.sq_int hh).const_mul ((1+s)*s)
  have hcmp : s * halfMass w f ≤ (1+s) * halfMass w e + (1+s)*s * halfMass w h +
      2*s*(c+d) * (∫ x in (0 : ℝ)..Real.pi, w x * f x) := by
    unfold halfMass
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hi hj, ← intervalIntegral.integral_add (hi.add hj) hl]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le ((hw.sq_int hf).const_mul s)
      ((hi.add hj).add hl) ?_
    intro x hx
    exact center_pointwise (f x) (g x) c d s (w x) (hw.bounds x hx).1 hs.le
  rw [hz, mul_zero, add_zero] at hcmp
  exact hcmp.trans (add_le_add (mul_le_mul_of_nonneg_left (hw.mass_le he)
    (add_nonneg zero_le_one hs.le)) le_rfl)
end SteklovOdd

namespace SteklovOdd
noncomputable def halfCost (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.pi / 2 * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (v i) ^ 2
def HalfEstimate (w : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ (v : ℕ → ℝ) (N : ℕ), ∃ d : ℝ,
    halfMass w (fun x => halfSeries v N x - d) ≤ oddCosRecip t * halfCost v N
theorem HalfWeight.series_mass_le_cost {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (v : ℕ → ℝ) (N : ℕ) : halfMass w (halfSeries v N) ≤ halfCost v N := by
  refine (hw.mass_le (continuous_halfSeries v N)).trans ?_
  rw [halfSeries_sq, halfCost]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (half_pos Real.pi_pos).le
  intro i _
  exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos i))
theorem halfEstimate_full {w : ℝ → ℝ} (hw : HalfWeight w 1) : HalfEstimate w 1 := by
  intro v N
  refine ⟨0, ?_⟩
  simpa only [sub_zero, oddCosRecip_one, one_mul] using hw.series_mass_le_cost v N
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def excessCost (f : ℝ → ℝ) (t d q : ℝ) : ℝ :=
  q * (Real.pi * t) + ∫ x in (0 : ℝ)..Real.pi, max ((f x - d)^2 - q) 0
theorem HalfWeight.excess_le {w f : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (hf : Continuous f) (d q : ℝ) :
    halfMass w (fun x => f x - d) ≤ excessCost f t d q := by
  have hc : Continuous (fun x => f x - d) := hf.sub continuous_const
  have hp : Continuous (fun x => max ((f x - d)^2 - q) 0) :=
    ((hc.pow 2).sub continuous_const).max continuous_const
  rw [halfMass, excessCost, ← hw.mass, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hw.integrable.const_mul q) (hp.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le (hw.sq_int hc)
    ((hw.integrable.const_mul q).add (hp.intervalIntegrable _ _)) ?_
  intro x hx
  have ht := (mul_le_mul_of_nonneg_left (le_max_left ((f x - d)^2 - q) 0)
    (hw.bounds x hx).1).trans (mul_le_of_le_one_left (le_max_right _ _) (hw.bounds x hx).2)
  linarith only [ht]
end SteklovOdd

namespace SteklovOdd
open Set
noncomputable def halfEnvelope (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, |v i|
noncomputable def halfNormSq (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.pi / 2 * ∑ i ∈ Finset.range N, (v i)^2
theorem halfSeries_bound (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    |halfSeries v N x| ≤ halfEnvelope v N := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
theorem excess_zero (v : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    excessCost (halfSeries v N) t 0 0 = halfNormSq v N := by
  simp only [excessCost, sub_zero, max_eq_left (sq_nonneg _), zero_mul, zero_add]
  exact halfSeries_sq v N
theorem excess_envelope (v : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    excessCost (halfSeries v N) t 0 (halfEnvelope v N ^ 2) =
      halfEnvelope v N ^ 2 * (Real.pi * t) := by
  have he (x : ℝ) : max ((halfSeries v N x - 0)^2 - halfEnvelope v N ^ 2) 0 = 0 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (halfSeries_bound v N x) 2
    rw [sq_abs] at h
    rw [sub_zero, max_eq_right (sub_nonpos.mpr h)]
  simp only [excessCost, he, intervalIntegral.integral_zero, add_zero]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
noncomputable def blockRate (A p : ℝ) : ℝ := A + (1 - A) * p
noncomputable def blockFactor (A p : ℝ) : ℝ := blockRate A p * (1-p) / A
theorem blockRate_pos {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1) :
    0 < blockRate A p := by
  rw [blockRate, show A + (1-A) * p = p + A * (1-p) by ring]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg ha.le (sub_nonneg.mpr hu))
theorem blockFactor_nonneg {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1) :
    0 ≤ blockFactor A p :=
  div_nonneg (mul_nonneg (blockRate_pos ha hp hu).le (sub_nonneg.mpr hu)) ha.le
theorem block_square {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1) (x y : ℝ) :
    (x+y)^2 ≤ blockFactor A p * x^2 + blockRate A p / p * (p*x+y)^2 := by
  have he : A*p * (blockFactor A p * x^2 + blockRate A p / p * (p*x+y)^2 - (x+y)^2) =
      (1-p) * (p*(1-A)*x - A*y)^2 := by
    have h₁ : blockFactor A p * A = blockRate A p * (1-p) := div_mul_cancel₀ _ ha.ne'
    have h₂ : blockRate A p / p * p = blockRate A p := div_mul_cancel₀ _ hp.ne'
    calc
      _ = p * x^2 * (blockFactor A p * A) + A * (p*x+y)^2 * (blockRate A p / p * p)
            - A*p * (x+y)^2 := by ring
      _ = _ := by rw [h₁, h₂, blockRate]; ring
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (mul_pos ha hp)
  rw [mul_zero, he]
  exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
private theorem block_max {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1) (x y q : ℝ) :
    max ((x+y)^2 - blockFactor A p * q) 0 ≤
      blockFactor A p * max (x^2-q) 0 + blockRate A p / p * (p*x+y)^2 := by
  have hk := blockFactor_nonneg ha hp hu
  apply max_le
  · have hm := mul_le_mul_of_nonneg_left (le_max_left (x^2-q) 0) hk
    linarith only [hm, block_square ha hp hu x y]
  · exact add_nonneg (mul_nonneg hk (le_max_right _ _))
      (mul_nonneg (div_nonneg (blockRate_pos ha hp hu).le hp.le) (sq_nonneg _))
theorem excessCost_block {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t q : ℝ) :
    excessCost (fun x => f x + g x) t 0 (blockFactor A p * q) ≤
      blockFactor A p * excessCost f t 0 q +
        blockRate A p / p * (∫ x in (0 : ℝ)..Real.pi, (p*f x+g x)^2) := by
  let H (x : ℝ) := max ((f x+g x)^2 - blockFactor A p * q) 0
  let F (x : ℝ) := max ((f x)^2 - q) 0
  let G (x : ℝ) := (p*f x+g x)^2
  have hc : Continuous H := (((hf.add hg).pow 2).sub continuous_const).max continuous_const
  have hF : Continuous F := ((hf.pow 2).sub continuous_const).max continuous_const
  have hG : Continuous G := ((continuous_const.mul hf).add hg).pow 2
  have hi := (hF.intervalIntegrable 0 Real.pi (μ := volume)).const_mul (blockFactor A p)
  have hj := (hG.intervalIntegrable 0 Real.pi (μ := volume)).const_mul (blockRate A p / p)
  have h : (∫ x in (0 : ℝ)..Real.pi, H x) ≤
      blockFactor A p * (∫ x in (0 : ℝ)..Real.pi, F x) +
        blockRate A p / p * (∫ x in (0 : ℝ)..Real.pi, G x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi hj]
    exact intervalIntegral.integral_mono_on Real.pi_pos.le
      (hc.intervalIntegrable _ _) (hi.add hj) (fun x _ => block_max ha hp hu (f x) (g x) q)
  unfold H F G at h
  simp only [excessCost, sub_zero]
  linarith only [h]
end SteklovOdd

namespace SteklovOdd
noncomputable def afterModes (v : ℕ → ℝ) (M i : ℕ) : ℝ :=
  if i < M then 0 else v i
private theorem series_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ Finset.range N, g i (v i)) =
      (∑ i ∈ Finset.range M, g i (v i)) + ∑ i ∈ Finset.range N, g i (afterModes v M i) := by
  let f (i : ℕ) := if i < M then g i (v i) else 0
  have he : (∑ i ∈ Finset.range M, g i (v i)) = ∑ i ∈ Finset.range N, f i := by
    calc
      _ = ∑ i ∈ Finset.range M, f i := by
        exact Finset.sum_congr rfl fun i hi => (if_pos (Finset.mem_range.mp hi)).symm
      _ = _ := Finset.sum_subset (Finset.range_mono hm)
        (fun i _ hi => if_neg (fun h => hi (Finset.mem_range.mpr h)))
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i < M <;> simp [f, afterModes, h, hg]
theorem halfSeries_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) (x : ℝ) :
    halfSeries v N x = halfSeries v M x + halfSeries (afterModes v M) N x :=
  series_blocks v hm (fun i a => a * Real.cos (((i+1 : ℕ) : ℝ) * x)) (by simp)
theorem halfCost_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) :
    halfCost v N = halfCost v M + halfCost (afterModes v M) N := by
  unfold halfCost
  rw [series_blocks v hm (fun i a => ((i+1 : ℕ) : ℝ) * a^2) (by simp), mul_add]
theorem halfNormSq_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) :
    halfNormSq v N = halfNormSq v M + halfNormSq (afterModes v M) N := by
  unfold halfNormSq
  rw [series_blocks v hm (fun _ a => a^2) (by simp), mul_add]
theorem halfNormSq_after (v : ℕ → ℝ) (M N : ℕ) :
    ((M+1 : ℕ) : ℝ) * halfNormSq (afterModes v M) N ≤ halfCost (afterModes v M) N := by
  unfold halfNormSq halfCost
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_div_two_pos.le
  intro i _
  by_cases h : i < M
  · simp [afterModes, h]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg _)
end SteklovOdd

namespace SteklovOdd
theorem halfSeries_block_sq (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) (p : ℝ) :
    (∫ x in (0 : ℝ)..Real.pi,
      (p * halfSeries v M x + halfSeries (afterModes v M) N x) ^ 2) =
      p ^ 2 * halfNormSq v M + halfNormSq (afterModes v M) N := by
  let w (i : ℕ) := if i < M then p * v i else v i
  have ha : afterModes w M = afterModes v M := by
    funext i
    by_cases h : i < M <;> simp [afterModes, w, h]
  have hl (x : ℝ) : halfSeries w M x = p * halfSeries v M x := by
    unfold halfSeries
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [w, if_pos (Finset.mem_range.mp hi), mul_assoc]
  have he (x : ℝ) : p * halfSeries v M x + halfSeries (afterModes v M) N x =
      halfSeries w N x := by
    rw [halfSeries_blocks w hm, ha, hl]
  have hs : (∑ i ∈ Finset.range M, (w i) ^ 2) =
      p ^ 2 * ∑ i ∈ Finset.range M, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [w, if_pos (Finset.mem_range.mp hi), mul_pow]
  have hc : halfNormSq w M = p ^ 2 * halfNormSq v M := by
    unfold halfNormSq
    rw [hs, mul_left_comm (Real.pi / 2) (p ^ 2)]
  simp only [he]
  rw [halfSeries_sq]
  change halfNormSq w N = _
  rw [halfNormSq_blocks w hm, ha, hc]
theorem halfNormSq_le_cost (v : ℕ → ℝ) (N : ℕ) : halfNormSq v N ≤ halfCost v N := by
  unfold halfNormSq halfCost
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_div_two_pos.le
  intro i _
  exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos i))
end SteklovOdd

namespace SteklovOdd
theorem block_budget {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (e z : ℝ) :
    blockFactor A p * (A * e) + blockRate A p / p * (p^2 * e + p * z) =
      blockRate A p * (e+z) := by
  calc
    _ = blockFactor A p * A * e + (blockRate A p / p * p) * (p * e + z) := by ring
    _ = _ := by
      rw [blockFactor, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hp.ne']
      ring
theorem excessCost_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) {t A p q : ℝ}
    (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1)
    (hhead : excessCost (halfSeries v M) t 0 q ≤ A * halfCost v M)
    (htail : halfNormSq (afterModes v M) N ≤ p * halfCost (afterModes v M) N) :
    excessCost (halfSeries v N) t 0 (blockFactor A p * q) ≤
      blockRate A p * halfCost v N := by
  have hh := excessCost_block ha hp hu (continuous_halfSeries v M)
    (continuous_halfSeries (afterModes v M) N) t q
  rw [halfSeries_block_sq v hm] at hh
  have hs : halfSeries v N = fun x => halfSeries v M x + halfSeries (afterModes v M) N x :=
    funext (halfSeries_blocks v hm)
  rw [hs, halfCost_blocks v hm, ← block_budget ha hp]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hhead (blockFactor_nonneg ha hp hu))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (halfNormSq_le_cost v M) (sq_nonneg _)) htail)
      (div_nonneg (blockRate_pos ha hp hu).le hp.le)))
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def halfMean (w f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..Real.pi, w x * f x) / (Real.pi * t)
variable {w f : ℝ → ℝ} {t : ℝ}
theorem HalfWeight.center_formula (hw : HalfWeight w t) (hf : Continuous f) (d : ℝ) :
    halfMass w (fun x => f x - d) = halfMass w f -
      2 * d * (∫ x in (0 : ℝ)..Real.pi, w x * f x) + d ^ 2 * (Real.pi * t) := by
  have he (x : ℝ) : w x * (f x - d)^2 =
      w x * (f x)^2 - 2 * d * (w x * f x) + d^2 * w x := by ring
  have hi := hw.sq_int hf
  have hj := (hw.integrable.mul_continuousOn hf.continuousOn).const_mul (2 * d)
  have hk := hw.integrable.const_mul (d^2)
  simp only [halfMass, he]
  rw [intervalIntegral.integral_add (f := fun x => w x * (f x)^2 - 2*d*(w x*f x))
    (hi.sub hj) hk, intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hw.mass]
theorem HalfWeight.center_minimal (hw : HalfWeight w t) (ht : 0 < t)
    (hf : Continuous f) (d : ℝ) :
    halfMass w (fun x => f x - halfMean w f t) ≤ halfMass w (fun x => f x - d) := by
  have hp := mul_pos Real.pi_pos ht
  have h : halfMean w f t * (Real.pi * t) = ∫ x in (0 : ℝ)..Real.pi, w x * f x :=
    div_mul_cancel₀ _ hp.ne'
  rw [hw.center_formula hf, hw.center_formula hf, ← h]
  linarith only [mul_nonneg hp.le (sq_nonneg (d - halfMean w f t))]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
private theorem center_cos_continuous (i : ℕ) :
    Continuous (fun x : ℝ => Real.cos (((i + 1 : ℕ) : ℝ) * x)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)
private theorem integral_halfSeries_of_integrable {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 Real.pi) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, g x * halfSeries v N x) =
      ∑ i ∈ Finset.range N, v i * cosMoment g i := by
  simp only [halfSeries, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
    (f := fun i x => g x * (v i * Real.cos (((i + 1 : ℕ) : ℝ) * x)))
    (fun i _ => hg.mul_continuousOn
      (continuous_const.mul (center_cos_continuous i)).continuousOn)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [cosMoment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  exact mul_left_comm _ _ _
private theorem continuous_half_linear {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 Real.pi) (N : ℕ) :
    Continuous (fun v : ℕ → ℝ => ∫ x in (0 : ℝ)..Real.pi, g x * halfSeries v N x) := by
  simp only [integral_halfSeries_of_integrable hg]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
theorem continuous_halfMean {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t) (N : ℕ) :
    Continuous (fun v : ℕ → ℝ => halfMean w (halfSeries v N) t) :=
  (continuous_half_linear hw.integrable N).div_const (Real.pi * t)
theorem continuous_halfMass {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t) (N : ℕ) :
    Continuous (fun v : ℕ → ℝ => halfMass w (halfSeries v N)) := by
  have he (v : ℕ → ℝ) : halfMass w (halfSeries v N) =
      ∑ i ∈ Finset.range N, v i * cosMoment (fun x => w x * halfSeries v N x) i := by
    have hi : IntervalIntegrable (fun x => w x * halfSeries v N x) volume 0 Real.pi :=
      hw.integrable.mul_continuousOn (continuous_halfSeries v N).continuousOn
    rw [← integral_halfSeries_of_integrable hi v N]
    simp only [halfMass, pow_two, mul_assoc]
  simp only [he]
  refine continuous_finsetSum _ ?_
  intro i _
  have hv : Continuous (fun v : ℕ → ℝ => v i) := continuous_apply i
  refine hv.mul ?_
  have hi : IntervalIntegrable (fun x => w x * Real.cos (((i + 1 : ℕ) : ℝ) * x))
      volume 0 Real.pi :=
    hw.integrable.mul_continuousOn (center_cos_continuous i).continuousOn
  have hc (v : ℕ → ℝ) : cosMoment (fun x => w x * halfSeries v N x) i =
      ∫ x in (0 : ℝ)..Real.pi, w x * Real.cos (((i + 1 : ℕ) : ℝ) * x) * halfSeries v N x := by
    unfold cosMoment
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_right_comm _ _ _
  simp only [hc]
  exact continuous_half_linear hi N
theorem continuous_halfCenter {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t) (N : ℕ) :
    Continuous (fun v : ℕ → ℝ =>
      halfMass w (fun x => halfSeries v N x - halfMean w (halfSeries v N) t)) := by
  have hm := continuous_halfMean hw N
  have he (v : ℕ → ℝ) := hw.center_formula (continuous_halfSeries v N)
    (halfMean w (halfSeries v N) t)
  simp only [he]
  exact ((continuous_halfMass hw N).sub
    ((continuous_const.mul hm).mul (continuous_half_linear hw.integrable N))).add
      ((hm.pow 2).mul continuous_const)
end SteklovOdd

namespace SteklovOdd
open Set
theorem HalfWeight.center_le_excess {w f : ℝ → ℝ} {t u : ℝ}
    (hw : HalfWeight w t) (ht : 0 < t) (hf : Continuous f)
    (hu : t ≤ u) (d : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    halfMass w (fun x => f x - halfMean w f t) ≤ excessCost f u d q := by
  refine (hw.center_minimal ht hf d).trans ((hw.excess_le hf d q).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu Real.pi_pos.le) hq) le_rfl
end SteklovOdd

namespace SteklovOdd
theorem halfSeries_scale (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    halfSeries (fun i => c * v i) N = fun x => c * halfSeries v N x := by
  funext x
  simp only [halfSeries, Finset.mul_sum, mul_assoc]
theorem halfMean_scale (w f : ℝ → ℝ) (t c : ℝ) :
    halfMean w (fun x => c * f x) t = c * halfMean w f t := by
  have he (x : ℝ) : w x * (c * f x) = c * (w x * f x) := mul_left_comm _ _ _
  simp only [halfMean, he]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]
theorem halfMass_scale (w f : ℝ → ℝ) (c : ℝ) :
    halfMass w (fun x => c * f x) = c ^ 2 * halfMass w f := by
  have he (x : ℝ) : w x * (c * f x) ^ 2 = c ^ 2 * (w x * f x ^ 2) := by ring
  simp only [halfMass, he, intervalIntegral.integral_const_mul]
theorem halfCenter_scale {w : ℝ → ℝ} {t : ℝ} (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    halfMass w (fun x => halfSeries (fun i => c * v i) N x -
      halfMean w (halfSeries (fun i => c * v i) N) t) =
      c ^ 2 * halfMass w (fun x => halfSeries v N x - halfMean w (halfSeries v N) t) := by
  simp only [halfSeries_scale, halfMean_scale, ← mul_sub]
  exact halfMass_scale w (fun x => halfSeries v N x - halfMean w (halfSeries v N) t) c
theorem halfCost_scale (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    halfCost (fun i => c * v i) N = c ^ 2 * halfCost v N := by
  unfold halfCost
  rw [mul_left_comm (c ^ 2) (Real.pi / 2), Finset.mul_sum (a := c ^ 2)]
  apply congrArg (fun z => Real.pi / 2 * z)
  refine Finset.sum_congr rfl ?_
  intro i _
  ring
end SteklovOdd

namespace SteklovOdd
open Set
def Falling (w : C(ℝ, ℝ)) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) ∧ AntitoneOn w (Icc (0 : ℝ) 1)
noncomputable def moment (u : C(ℝ, ℝ)) : C(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∫ x in (0 : ℝ)..1, u x * w x
  map_add' v w := by
    change (∫ x in (0 : ℝ)..1, u x * (v x + w x)) = _
    simp only [mul_add]
    exact intervalIntegral.integral_add
      ((u.continuous.mul v.continuous).intervalIntegrable _ _)
      ((u.continuous.mul w.continuous).intervalIntegrable _ _)
  map_smul' c w := by
    change (∫ x in (0 : ℝ)..1, u x * (c * w x)) = c * ∫ x in (0 : ℝ)..1, u x * w x
    simp only [mul_left_comm _ c, intervalIntegral.integral_const_mul]
theorem moment_apply (u w : C(ℝ, ℝ)) :
    moment u w = ∫ x in (0 : ℝ)..1, u x * w x := rfl
theorem moment_comm (u w : C(ℝ, ℝ)) : moment u w = moment w u := by
  rw [moment_apply, moment_apply]
  simp only [mul_comm]
theorem moment_smul_left (r : ℝ) (u w : C(ℝ, ℝ)) :
    moment (r • u) w = r * moment u w := by
  rw [moment_comm, map_smul, smul_eq_mul, moment_comm]
end SteklovOdd

namespace SteklovOdd
theorem cone_iteration_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : E → Prop} {B : E →ₗ[ℝ] E} {J : E →ₗ[ℝ] ℝ}
    {u v : E} {c r : ℝ} (hB : ∀ w, P w → P (B w)) (hJ : ∀ w, P w → 0 ≤ J w)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hdec : ∀ w, P w → J (B w) ≤ r * J w)
    (hu : P u) (hv : P v) (hc : 0 ≤ c)
    (hd : P ((v - c • u) - B (v - c • u))) (hJu : J u = 1) (hJv : J v ≤ 1) :
    c ≤ 1 := by
  have iterate (n : ℕ) (x y : E) (hx : P x) (hy : P y)
      (hp : P ((y - c • x) - B (y - c • x))) :
      c * J x - J y ≤ c * r ^ n * J x := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero, mul_one]
      exact sub_le_self _ (hJ y hy)
    | succ n ih =>
      have hp' : P ((B y - c • B x) - B (B y - c • B x)) := by
        simpa only [map_sub, map_smul] using hB _ hp
      have hs := hJ _ hp
      simp only [map_sub, map_smul, smul_eq_mul] at hs
      have h := ih (B x) (B y) (hB x hx) (hB y hy) hp'
      have hmul := mul_le_mul_of_nonneg_left (hdec x hx) (mul_nonneg hc (pow_nonneg hr₀ n))
      rw [pow_succ]
      linarith only [hs, h, hmul]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul c
  rw [mul_zero] at ht
  have h : c - J v ≤ 0 := by
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
    simpa only [hJu, mul_one] using iterate n u v hu hv hd
  exact (sub_nonpos.mp h).trans hJv
end SteklovOdd

namespace SteklovOdd
open Set
private noncomputable def centeredCone (A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)) (p : ℝ) :
    C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) where
  toFun w := p⁻¹ • (A w - A w 1 • (1 : C(ℝ, ℝ)))
  map_add' v w := by
    rw [map_add]
    apply ContinuousMap.ext
    intro x
    change p⁻¹ * (A v x + A w x - (A v 1 + A w 1) * 1) =
      p⁻¹ * (A v x - A v 1 * 1) + p⁻¹ * (A w x - A w 1 * 1)
    ring
  map_smul' c w := by
    rw [map_smul]
    apply ContinuousMap.ext
    intro x
    change p⁻¹ * (c * A w x - c * A w 1 * 1) = c * (p⁻¹ * (A w x - A w 1 * 1))
    ring
private theorem centeredCone_apply (A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)) (p : ℝ)
    (w : C(ℝ, ℝ)) (x : ℝ) :
    centeredCone A p w x = p⁻¹ * (A w x - A w 1) := by
  change p⁻¹ * (A w x - A w 1 * 1) = _
  rw [mul_one]
private theorem centeredCone_falling {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)} {p : ℝ}
    (hp : 0 < p) (hA : ∀ w, Falling w → Falling (A w)) (w : C(ℝ, ℝ)) (hw : Falling w) :
    Falling (centeredCone A p w) := by
  have hm := (hA w hw).2
  constructor
  · intro x hx
    rw [centeredCone_apply]
    exact mul_nonneg (inv_pos.mpr hp).le (sub_nonneg.mpr (hm hx ⟨zero_le_one, le_rfl⟩ hx.2))
  · intro x hx y hy hxy
    rw [centeredCone_apply, centeredCone_apply]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hm hx hy hxy) le_rfl) (inv_pos.mpr hp).le
private theorem cone_moment_upper {u w : C(ℝ, ℝ)} (hu : Falling u) (hw : Falling w) :
    moment u w ≤ u 0 * ∫ x in (0 : ℝ)..1, w x := by
  rw [moment_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((u.continuous.mul w.continuous).intervalIntegrable _ _)
    ((continuous_const.mul w.continuous).intervalIntegrable _ _) ?_
  intro x hx
  exact mul_le_mul_of_nonneg_right (hu.2 ⟨le_rfl, zero_le_one⟩ hx hx.1) (hw.1 x hx)
private theorem cone_moment_nonneg {u : C(ℝ, ℝ)} (hu : Falling u)
    (w : C(ℝ, ℝ)) (hw : Falling w) : 0 ≤ moment u w := by
  rw [moment_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (hu.1 x hx) (hw.1 x hx)
private theorem cone_moment_le_one {u v : C(ℝ, ℝ)}
    (hNu : moment u u = 1) (hNv : moment v v = 1) : moment u v ≤ 1 := by
  have h : 0 ≤ moment (u - v) (u - v) := by
    rw [moment_apply]
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => mul_self_nonneg _
  rw [map_sub, moment_comm (u - v) u, moment_comm (u - v) v, map_sub, map_sub,
    moment_comm v u, hNu, hNv] at h
  linarith only [h]
private theorem centeredCone_contracts {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
    {u : C(ℝ, ℝ)} {p : ℝ} (hp : 0 < p) (hu : Falling u) (hu1 : 0 < u 1)
    (hNu : moment u u = 1) (hA : ∀ w, Falling w → Falling (A w))
    (hSym : ∀ w, moment u (A w) = p * moment u w)
    (hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w → ε * (∫ x in (0 : ℝ)..1, w x) ≤ A w 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ w, Falling w → moment u (centeredCone A p w) ≤ r * moment u w := by
  obtain ⟨ε, hε, hpos⟩ := hpos
  have hu0 := hu1.trans_le (hu.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
  have hδ := div_pos hε hu0
  have hμ : 0 < moment u (1 : C(ℝ, ℝ)) := by
    have h := cone_moment_upper hu hu
    rw [hNu] at h
    have hi := pos_of_mul_pos_right (zero_lt_one.trans_le h) hu0.le
    change 0 < ∫ x in (0 : ℝ)..1, u x * 1
    simpa only [mul_one] using hi
  let r := p⁻¹ * (p - ε / u 0 * moment u 1)
  have hr : r < 1 := by
    unfold r
    apply (inv_mul_lt_iff₀ hp).mpr
    rw [mul_one]
    exact sub_lt_self _ (mul_pos hδ hμ)
  have hdec (w : C(ℝ, ℝ)) (hw : Falling w) :
      moment u (centeredCone A p w) ≤ r * moment u w := by
    have h := mul_le_mul_of_nonneg_left (cone_moment_upper hu hw) hδ.le
    rw [← mul_assoc, div_mul_cancel₀ _ hu0.ne'] at h
    have hs := mul_le_mul_of_nonneg_right (h.trans (hpos w hw)) hμ.le
    change moment u (p⁻¹ • (A w - A w 1 • (1 : C(ℝ, ℝ)))) ≤ _
    rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul, hSym]
    unfold r
    rw [mul_assoc p⁻¹]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hp).le
    linarith only [hs]
  have h₀ := (cone_moment_nonneg hu _ (centeredCone_falling hp hA u hu)).trans (hdec u hu)
  rw [hNu, mul_one] at h₀
  exact ⟨r, h₀, hr, hdec⟩
private theorem centeredCone_residual {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
    {u v : C(ℝ, ℝ)} {p q : ℝ} (hp : 0 < p) (hqp : q ≤ p)
    (hv : Falling v) (hu1 : 0 < u 1) (hAu : A u = p • u)
    (hgap : MonotoneOn (fun x => A v x - q * v x) (Icc (0 : ℝ) 1)) :
    Falling ((v - (v 1 / u 1) • u) - centeredCone A p (v - (v 1 / u 1) • u)) := by
  let c := v 1 / u 1
  let f := v - c • u
  have he (x : ℝ) : p * (f - centeredCone A p f) x =
      (p - q) * v x - (A v x - q * v x) + A f 1 := by
    have hfx : A f x = A v x - c * (p * u x) := by
      unfold f
      rw [map_sub, map_smul, hAu]; rfl
    change p * (f x - centeredCone A p f x) = _
    rw [centeredCone_apply, mul_sub, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, hfx]
    change p * (v x - c * u x) - _ = _
    ring
  have ha : AntitoneOn (f - centeredCone A p f) (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    apply le_of_mul_le_mul_left _ hp
    rw [he y, he x]
    exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left (hv.2 hx hy hxy)
      (sub_nonneg.mpr hqp)) (hgap hx hy hxy)) le_rfl
  have hz : (f - centeredCone A p f) 1 = 0 := by
    change v 1 - v 1 / u 1 * u 1 - centeredCone A p f 1 = 0
    simp only [centeredCone_apply, div_mul_cancel₀ _ hu1.ne', sub_self, mul_zero]
  exact ⟨fun x hx => hz.ge.trans (ha hx ⟨zero_le_one, le_rfl⟩ hx.2), ha⟩
theorem cone_endpoint_le {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)} {u v : C(ℝ, ℝ)} {p q : ℝ}
    (hp : 0 < p) (hqp : q ≤ p) (hu : Falling u) (hv : Falling v) (hu1 : 0 < u 1)
    (hNu : moment u u = 1) (hNv : moment v v = 1) (hAu : A u = p • u)
    (hA : ∀ w, Falling w → Falling (A w)) (hSym : ∀ w, moment u (A w) = p * moment u w)
    (hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w → ε * (∫ x in (0 : ℝ)..1, w x) ≤ A w 1)
    (hgap : MonotoneOn (fun x => A v x - q * v x) (Icc (0 : ℝ) 1)) : v 1 ≤ u 1 := by
  obtain ⟨r, hr₀, hr₁, hdec⟩ := centeredCone_contracts hp hu hu1 hNu hA hSym hpos
  have hc := div_nonneg (hv.1 1 ⟨zero_le_one, le_rfl⟩) hu1.le
  exact (div_le_one hu1).mp (cone_iteration_le_one (centeredCone_falling hp hA)
    (cone_moment_nonneg hu) hr₀ hr₁ hdec hu hv hc
    (centeredCone_residual hp hqp hv hu1 hAu hgap) hNu (cone_moment_le_one hNu hNv))
end SteklovOdd

namespace SteklovOdd
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem eigen_of_image_bound (A : E →ₗ[ℝ] E)
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (hpsd : ∀ v, 0 ≤ inner ℝ v (A v))
    {u : E} {r : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r)
    (he : inner ℝ u (A u) = r)
    (hbound : inner ℝ (A u) (A (A u)) ≤ r * ‖A u‖ ^ 2) :
    A u = r • u := by
  have hp := hpsd (A u - r • u)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, ← hsymm u (A u), real_inner_self_eq_norm_sq, he] at hp
  have hn : ‖A u‖ ^ 2 ≤ r ^ 2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hp, hbound]
  have hid : ‖A u - r • u‖ ^ 2 = ‖A u‖ ^ 2 - r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u (A u), he, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu]
    ring
  have hz : ‖A u - r • u‖ ^ 2 = 0 :=
    le_antisymm (hid.trans_le (sub_nonpos.mpr hn)) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
variable [FiniteDimensional ℝ E]
theorem cone_maximum_eigenpair (A : E →ₗ[ℝ] E) (P : E → Prop)
    (hsmul : ∀ (c : ℝ), 0 < c → ∀ v, P v → P (c • v))
    (hclosed : IsClosed {v | P v}) (hmap : ∀ v, P v → P (A v))
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (hpsd : ∀ v, 0 ≤ inner ℝ v (A v))
    (hpos : ∃ x, P x ∧ 0 < inner ℝ x (A x)) :
    ∃ (u : E) (r : ℝ), P u ∧ ‖u‖ = 1 ∧ 0 < r ∧ A u = r • u ∧
      ∀ v, P v → inner ℝ v (A v) ≤ r * ‖v‖ ^ 2 := by
  obtain ⟨x, hx, hp⟩ := hpos
  have hx₀ : x ≠ 0 := by
    intro he
    subst x
    simp at hp
  let S := Metric.sphere (0 : E) 1 ∩ {v | P v}
  have compact : IsCompact S := (isCompact_sphere (0 : E) 1).inter_right hclosed
  have unit (v : E) (hv : P v) (hv₀ : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    have hn := norm_pos_iff.mpr hv₀
    refine ⟨?_, hsmul _ (inv_pos.mpr hn) v hv⟩
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hc : Continuous (fun v => inner ℝ v (A v)) :=
    continuous_id.inner A.continuous_of_finiteDimensional
  obtain ⟨u, huS, hmax⟩ := compact.exists_isMaxOn ⟨‖x‖⁻¹ • x, unit x hx hx₀⟩ hc.continuousOn
  have hu : ‖u‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using huS.1
  have hub (v : E) (hv : P v) :
      inner ℝ v (A v) ≤ inner ℝ u (A u) * ‖v‖ ^ 2 := by
    by_cases hv₀ : v = 0
    · subst v
      simp
    have h := hmax (unit v hv hv₀)
    change inner ℝ (‖v‖⁻¹ • v) (A (‖v‖⁻¹ • v)) ≤ inner ℝ u (A u) at h
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      inv_pow, mul_comm, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv₀) 2)).mp h
  have hr : 0 < inner ℝ u (A u) :=
    pos_of_mul_pos_left (hp.trans_le (hub x hx)) (sq_nonneg _)
  exact ⟨u, inner ℝ u (A u), huS.2, hu, hr,
    eigen_of_image_bound A hsymm hpsd hu hr rfl (hub _ (hmap _ huS.2)), hub⟩
theorem maximum_eigenpair (A : E →ₗ[ℝ] E)
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (hpsd : ∀ v, 0 ≤ inner ℝ v (A v))
    (hpos : ∃ x, 0 < inner ℝ x (A x)) :
    ∃ (u : E) (r : ℝ), ‖u‖ = 1 ∧ 0 < r ∧ A u = r • u ∧
      ∀ v, inner ℝ v (A v) ≤ r * ‖v‖ ^ 2 := by
  obtain ⟨x, hx⟩ := hpos
  obtain ⟨u, r, _, hu, hr, he, hb⟩ := cone_maximum_eigenpair A (fun _ => True)
    (fun _ _ _ _ => trivial) isClosed_univ (fun _ _ => trivial)
    hsymm hpsd ⟨x, trivial, hx⟩
  exact ⟨u, r, hu, hr, he, fun v => hb v trivial⟩
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
theorem mass_defect {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {f h g : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) (hg : Continuous g)
    (he : ∀ x, f x = h x + g x) :
    2 * (∫ x in Γ, (f x) ^ 2) + (∫ x in (0 : ℝ)..2 * Real.pi, (h x) ^ 2) ≤
      2 * (∫ x in (0 : ℝ)..2 * Real.pi, (f x) ^ 2) + (∫ x in Γ, (h x) ^ 2) +
        2 * (∫ x in (0 : ℝ)..2 * Real.pi, (g x) ^ 2) := by
  let I := Set.Ico (0 : ℝ) (2 * Real.pi)
  let D (x : ℝ) := 2 * (f x) ^ 2 + 2 * (g x) ^ 2 - (h x) ^ 2
  have hn (x : ℝ) : 0 ≤ D x := by
    have e : D x = (h x + 2 * g x) ^ 2 := by
      unfold D
      rw [he x]
      ring
    rw [e]
    exact sq_nonneg _
  have cf : Continuous (fun x => 2 * (f x) ^ 2) := continuous_const.mul (hf.pow 2)
  have cg : Continuous (fun x => 2 * (g x) ^ 2) := continuous_const.mul (hg.pow 2)
  have ch : Continuous (fun x => (h x) ^ 2) := hh.pow 2
  have cs : Continuous (fun x => 2 * (f x) ^ 2 + 2 * (g x) ^ 2) := cf.add cg
  have cd : Continuous D := cs.sub ch
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u I volume :=
    hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hd (s : Set ℝ) (hs : s ⊆ I) :
      (∫ x in s, D x) =
        2 * (∫ x in s, (f x) ^ 2) + 2 * (∫ x in s, (g x) ^ 2) - (∫ x in s, (h x) ^ 2) := by
    unfold D
    rw [integral_sub ((hi cs).mono_set hs) ((hi ch).mono_set hs),
      integral_add ((hi cf).mono_set hs) ((hi cg).mono_set hs),
      integral_const_mul, integral_const_mul]
  have hw (u : ℝ → ℝ) : (∫ x in I, (u x) ^ 2) = ∫ x in (0 : ℝ)..2 * Real.pi, (u x) ^ 2 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc]
  have hb : (∫ x in Γ, D x) ≤ ∫ x in I, D x :=
    setIntegral_mono_set (hi cd) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => hΓ hx)
  rw [hd Γ hΓ, hd I (fun _ hx => hx), hw f, hw g, hw h] at hb
  have hg0 : 0 ≤ ∫ x in Γ, (g x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  linarith only [hb, hg0]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem combine_mass_defect {c B E H T : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (he : H + 3 * T ≤ E)
    (hb : 2 * B + H ≤ 2 * (H + T) + c * H + 2 * T) :
    B ≤ ((2 + c) / 3) * E := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hc.2.le) hH
  have h₂ := mul_nonneg hc.1.le hT
  have h₃ := mul_le_mul_of_nonneg_left he (add_nonneg zero_lt_two.le hc.1.le)
  linarith only [hb, h₁, h₂, h₃]
theorem cosine_mass_le_gap {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      ((2 + cosineFraction α) / 3) * dirichletEnergy (baseMode 1 a) := by
  have hf := (analyticOnNhd_trigEval (baseMode 1 a)).continuous
  have hh : Continuous (fun x => a 0 * Real.cos x) := continuous_const.mul Real.continuous_cos
  have hg := (analyticOnNhd_trigEval (baseMode 1 (a.erase 0))).continuous
  have hΓ : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have h := mass_defect hΓ hf hh hg (cosine_split a)
  rw [cosine_head_full, cosine_head_mass ha, cosine_full_split] at h
  exact combine_mass_defect (cosineFraction_bounds ha) (mul_nonneg Real.pi_pos.le (sq_nonneg _))
    (intervalIntegral.integral_nonneg_of_forall Real.two_pi_pos.le (fun _ => sq_nonneg _))
    (cosine_tail_energy a) h
theorem cosine_gap_le_oddCosInf {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 / ((2 + cosineFraction α) / 3) ≤ oddCosInf α := by
  have hp : 0 < (2 + cosineFraction α) / 3 :=
    div_pos (add_pos zero_lt_two (cosineFraction_bounds ha).1) (by linarith)
  apply le_csInf (oddCosValues_nonempty ha)
  rintro q ⟨a, hB, rfl⟩
  unfold oddCosQuot
  apply (div_le_div_iff₀ hp hB).mpr
  rw [one_mul, mul_comm (dirichletEnergy _)]
  exact cosine_mass_le_gap ha a
theorem oddCosRecip_sandwich {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    cosineFraction α ≤ oddCosRecip α ∧ oddCosRecip α ≤ (2 + cosineFraction α) / 3 := by
  refine ⟨oddCosRecip_cosine_bound ha, ?_⟩
  have hp : 0 < (2 + cosineFraction α) / 3 :=
    div_pos (add_pos zero_lt_two (cosineFraction_bounds ha).1) (by linarith)
  have h := inv_anti₀ (one_div_pos.mpr hp) (cosine_gap_le_oddCosInf ha)
  rw [one_div, inv_inv] at h
  rw [oddCosRecip_interior ha]
  exact h
theorem oddCosRecip_lt_one {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip α < 1 := by
  have h := (cosineFraction_bounds ha).2
  exact (oddCosRecip_sandwich ha).2.trans_lt (by linarith only [h])
end SteklovOdd

namespace SteklovOdd
def MatrixWitness (N : ℕ) (x y z ε : ℝ) : Prop :=
  ∀ v w : Fin N → ℝ, ∃ u : Fin N → ℝ,
    matrixRatio x v + matrixRatio z w < 2 * matrixRatio y u + ε
private theorem matrixRange_nonempty (N : ℕ) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    (Set.range (matrixRatio (N := N) α)).Nonempty := by
  rw [← bandValues_eq_matrixRange N ha]
  exact bandValues_nonempty N α
theorem matrixRatio_le_matrixProfile {N : ℕ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (v : Fin N → ℝ) : matrixRatio α v ≤ matrixProfile N α := by
  have hb := bandValues_bdd N α
  rw [bandValues_eq_matrixRange N ha] at hb
  exact le_csSup hb ⟨v, rfl⟩
theorem MatrixWitness.le {N : ℕ} {x y z ε : ℝ} (h : MatrixWitness N x y z ε)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    matrixProfile N x + matrixProfile N z ≤ 2 * matrixProfile N y + ε := by
  have left (v : Fin N → ℝ) :
      matrixProfile N z ≤ 2 * matrixProfile N y + ε - matrixRatio x v := by
    refine csSup_le (matrixRange_nonempty N hz) ?_
    rintro q ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := h v w
    linarith only [hu, matrixRatio_le_matrixProfile hy u]
  apply le_sub_iff_add_le.mp
  refine csSup_le (matrixRange_nonempty N hx) ?_
  rintro q ⟨v, rfl⟩
  linarith only [left v]
end SteklovOdd

namespace SteklovOdd
open Filter Set
theorem matrixProfile_le_recip (N : ℕ) {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) :
    matrixProfile N α ≤ oddCosRecip α := by
  rw [← bandProfile_eq_matrixProfile N ha]
  exact bandProfile_le_oddCosRecip N ha
end SteklovOdd

namespace SteklovOdd
noncomputable def pairMass (t a b : ℝ) : ℝ :=
  (Real.pi * t + Real.sin (Real.pi * t)) * a ^ 2 +
    2 * (Real.sin (Real.pi * t) + Real.sin (2 * (Real.pi * t)) / 2) * a * b +
    (Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3) * b ^ 2
theorem pairMass_alt (t a b : ℝ) :
    pairMass t a b =
      (Real.pi * t + Real.sin (Real.pi * t)) * a ^ 2 +
        2 * (Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t))) * a * b +
        (Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3) * b ^ 2 := by
  rw [pairMass, Real.sin_two_mul]
  ring
theorem twoMode_mass (t : ℝ) (v : Fin 2 → ℝ) :
    matrixMass t v = pairMass t (v 0) (v 1) := by
  have h₀ : windowMoment t 0 = Real.pi * t := by rw [windowMoment, if_pos rfl]
  have h₁ : windowMoment t 2 = Real.sin (Real.pi * t) := by
    rw [windowMoment, if_neg two_ne_zero,
      show 2 * (Real.pi * t / 2) = Real.pi * t by ring]
    ring
  have hn : windowMoment t (-2) = Real.sin (Real.pi * t) := by
    rw [windowMoment, if_neg (neg_ne_zero.mpr two_ne_zero),
      show -2 * (Real.pi * t / 2) = -(Real.pi * t) by ring, Real.sin_neg]
    ring
  have h₂ : windowMoment t 4 = Real.sin (2 * (Real.pi * t)) / 2 := by
    rw [windowMoment, if_neg (by norm_num : (4 : ℝ) ≠ 0),
      show 4 * (Real.pi * t / 2) = 2 * (Real.pi * t) by ring]
    ring
  have h₃ : windowMoment t 6 = Real.sin (3 * (Real.pi * t)) / 3 := by
    rw [windowMoment, if_neg (by norm_num : (6 : ℝ) ≠ 0),
      show 6 * (Real.pi * t / 2) = 3 * (Real.pi * t) by ring]
    ring
  simp only [matrixMass, Fin.sum_univ_two, Fin.val_zero, show (1 : Fin 2).val = 1 by rfl]
  norm_num [bandEntry]
  rw [h₀, h₁, hn, h₂, h₃, pairMass]
  ring
theorem twoMode_energy (v : Fin 2 → ℝ) :
    matrixEnergy v = Real.pi * ((v 0) ^ 2 + 3 * (v 1) ^ 2) := by
  simp only [matrixEnergy, Fin.sum_univ_two, Fin.val_zero, show (1 : Fin 2).val = 1 by rfl,
    Nat.cast_zero, Nat.cast_one]
  ring
theorem twoMode_lower {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (a b : ℝ) :
    pairMass t a b / (Real.pi * (a ^ 2 + 3 * b ^ 2)) ≤ oddCosRecip t := by
  let v : Fin 2 → ℝ := ![a, b]
  have h := (matrixRatio_le_matrixProfile ht v).trans (matrixProfile_le_recip 2 ht)
  rw [matrixRatio, twoMode_mass, twoMode_energy] at h
  exact h
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem pairMass_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (a b : ℝ) :
    0 ≤ pairMass t a b := by
  let v : Fin 2 → ℝ := ![a, b]
  obtain ⟨p, hp, hv⟩ := exists_band_extension v
  have h := mass_nonneg (symArcs t 2) (baseMode 1 p)
  rw [band_mass_eq_matrixMass ht hp, hv, twoMode_mass] at h
  exact h
theorem first_scaled (t : ℝ) :
    cosineFraction t * Real.pi = Real.pi * t + Real.sin (Real.pi * t) := by
  rw [cosineFraction, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne', mul_comm t]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def oddWave (v : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, v i * Real.cos (((2 * i + 1 : ℕ) : ℝ) * x)
noncomputable def oddCost (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.pi / 2 * ∑ i ∈ Finset.range N, ((2 * i + 1 : ℕ) : ℝ) * (v i) ^ 2
theorem continuous_oddWave (v : ℕ → ℝ) (N : ℕ) : Continuous (oddWave v N) := by
  unfold oddWave
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
theorem oddWave_antisymm (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    oddWave v N (Real.pi - x) = -oddWave v N x := by
  unfold oddWave
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have ho : Odd (2 * i + 1) := ⟨i, rfl⟩
  rw [mul_sub, Real.cos_nat_mul_pi_sub, ho.neg_pow, one_pow, neg_one_mul, mul_neg]
private theorem oddWave_quarter_mass (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in symArcs t 2, (oddWave v N x) ^ 2) =
      4 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), (oddWave v N x) ^ 2) := by
  let f (x : ℝ) := (oddWave v N x) ^ 2
  have hc : Continuous f := (continuous_oddWave v N).pow 2
  have he (x : ℝ) : oddWave v N (-x) = oddWave v N x := by
    simp only [oddWave, mul_neg, Real.cos_neg]
  have hp : Function.Periodic f Real.pi := by
    intro x
    have h := oddWave_antisymm v N (-x)
    rw [sub_neg_eq_add, add_comm, he] at h
    simp only [f, h, neg_sq]
  have hm : (∫ x in -(Real.pi * t / 2)..0, f x) = ∫ x in (0 : ℝ)..(Real.pi * t / 2), f x := by
    have h := intervalIntegral.integral_comp_neg f (a := 0) (b := Real.pi * t / 2)
    simpa only [f, he, neg_zero] using h.symm
  change (∫ x in symArcs t 2, f x) = 4 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), f x)
  rw [two_arc_window_integral ht hc hp, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), hm]
  ring
theorem oddWave_tail (v : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), (oddWave v N x) ^ 2) ≤
      oddCosRecip t * oddCost v N := by
  obtain ⟨a, hs, ha⟩ := exists_band_extension (fun i : Fin N => v i.val)
  have he (x : ℝ) : trigEval (baseMode 1 a) x = oddWave v N x := by
    rw [eval_baseMode, oddWave]
    refine (Finsupp.sum_of_support_subset a hs
      (fun j u => u * Real.cos ((modeFreq 1 j : ℝ) * x)) (fun _ _ => zero_mul _)).trans ?_
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h : a i = v i := congrFun ha ⟨i, Finset.mem_range.mp hi⟩
    simp only [h, modeFreq, Nat.mul_one]
  have hcost : dirichletEnergy (baseMode 1 a) = 2 * oddCost v N := by
    rw [band_energy_eq_matrixEnergy hs, ha, matrixEnergy, oddCost, Finset.sum_range]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h := mass_le_oddCosRecip ht a
  rw [hcost, bdryL2] at h
  simp only [he] at h
  rw [oddWave_quarter_mass v N ht] at h
  linarith only [h]
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def pairWave (a b x : ℝ) : ℝ :=
  a * Real.cos x + b * Real.cos (2 * x)
noncomputable def pairShift (b t : ℝ) : ℝ :=
  b * Real.cos (Real.pi * t)
noncomputable def pairLevel (a t : ℝ) : ℝ :=
  (a * Real.cos (Real.pi * t / 2)) ^ 2
private theorem pair_factor_nonneg {a b z c : ℝ} (hab : 4 * |b| ≤ |a|)
    (hz : |z| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ (a + 2 * b * z) ^ 2 - (2 * b * c) ^ 2 := by
  have h (u : ℝ) (hu : |u| ≤ 1) : |2 * b * u| ≤ 2 * |b| := by
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_of_le_one_right (mul_nonneg zero_le_two (abs_nonneg _)) hu
  have ha : |a| ≤ |a + 2 * b * z| + |2 * b * z| := by
    have he := abs_add_le (a + 2 * b * z) (-(2 * b * z))
    rwa [show a + 2 * b * z + -(2 * b * z) = a by ring, abs_neg] at he
  have hu : |2 * b * c| ≤ |a + 2 * b * z| := by linarith only [ha, hab, h z hz, h c hc]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs, sq_abs] at hs
  exact sub_nonneg.mpr hs
private theorem pair_tail_sign {a b : ℝ} (hab : 4 * |b| ≤ |a|) (t x : ℝ) :
    (Real.cos (Real.pi * t / 2) ^ 2 ≤ Real.cos x ^ 2 →
      0 ≤ (pairWave a b x - pairShift b t) ^ 2 - pairLevel a t) ∧
    (Real.cos x ^ 2 ≤ Real.cos (Real.pi * t / 2) ^ 2 →
      (pairWave a b x - pairShift b t) ^ 2 - pairLevel a t ≤ 0) := by
  have he : (pairWave a b x - pairShift b t) ^ 2 - pairLevel a t =
      (Real.cos x ^ 2 - Real.cos (Real.pi * t / 2) ^ 2) *
        ((a + 2 * b * Real.cos x) ^ 2 - (2 * b * Real.cos (Real.pi * t / 2)) ^ 2) := by
    have hd := Real.cos_two_mul (Real.pi * t / 2)
    rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at hd
    rw [pairWave, pairShift, pairLevel, hd, Real.cos_two_mul]
    ring
  have hp := pair_factor_nonneg hab (Real.abs_cos_le_one x)
    (Real.abs_cos_le_one (Real.pi * t / 2))
  rw [he]
  exact ⟨fun h => mul_nonneg (sub_nonneg.mpr h) hp,
    fun h => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp⟩
private theorem pair_cos_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi / 2)
    (hxy : x ≤ y) : Real.cos y ^ 2 ≤ Real.cos x ^ 2 := by
  have hn := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hx.trans hxy), hy⟩
  exact pow_le_pow_left₀ hn (Real.cos_le_cos_of_nonneg_of_le_pi hx
    (by linarith only [hy, Real.pi_pos]) hxy) 2
theorem pairWave_excess {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hab : 4 * |b| ≤ |a|) :
    excessCost (pairWave a b) t (pairShift b t) (pairLevel a t) =
      2 * ∫ x in (0 : ℝ)..(Real.pi * t / 2),
        ((a * Real.cos x) ^ 2 + (b * (Real.cos (2 * x) - Real.cos (Real.pi * t))) ^ 2) := by
  let r := Real.pi * t / 2
  let q := pairLevel a t
  let g (x : ℝ) := max ((pairWave a b x - pairShift b t) ^ 2 - q) 0
  let F (x : ℝ) := g x + g (Real.pi - x)
  let P (x : ℝ) := (a * Real.cos x) ^ 2 + (b * (Real.cos (2 * x) - Real.cos (Real.pi * t))) ^ 2
  have hr : 0 ≤ r := (half_pos (mul_pos Real.pi_pos ht.1)).le
  have hu : r ≤ Real.pi / 2 := by
    unfold r
    linarith only [mul_lt_mul_of_pos_left ht.2 Real.pi_pos]
  have hc : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hw : Continuous (pairWave a b) :=
    (continuous_const.mul Real.continuous_cos).add (continuous_const.mul hc)
  have hg : Continuous g := (((hw.sub continuous_const).pow 2).sub continuous_const).max
    continuous_const
  have hgr : Continuous (fun x => g (Real.pi - x)) :=
    hg.comp (continuous_const.sub continuous_id)
  have hF : Continuous F := hg.add hgr
  have hP : Continuous P := ((continuous_const.mul Real.continuous_cos).pow 2).add
    ((continuous_const.mul (hc.sub continuous_const)).pow 2)
  have hfold : (∫ x in (0 : ℝ)..Real.pi, g x) = ∫ x in (0 : ℝ)..Real.pi / 2, F x := by
    unfold F
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hgr.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left g, sub_zero,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hzero : (∫ x in r..Real.pi / 2, F x) = 0 := by
    calc
      _ = ∫ _x in r..Real.pi / 2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hu] at hx
        have h := pair_cos_sq_le hr hx.2 hx.1
        have h' := (pair_tail_sign hab t (Real.pi - x)).2
        rw [Real.cos_pi_sub, neg_sq] at h'
        unfold F g q
        rw [max_eq_right ((pair_tail_sign hab t x).2 h), max_eq_right (h' h), add_zero]
      _ = 0 := by simp
  have htail : (∫ x in (0 : ℝ)..r, F x) =
      2 * ((∫ x in (0 : ℝ)..r, P x) - r * q) := by
    calc
      _ = ∫ x in (0 : ℝ)..r, 2 * (P x - q) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hr] at hx
        have h := pair_cos_sq_le hx.1 hu hx.2
        have h' := (pair_tail_sign hab t (Real.pi - x)).1
        rw [Real.cos_pi_sub, neg_sq] at h'
        unfold F g q
        rw [max_eq_left ((pair_tail_sign hab t x).1 h), max_eq_left (h' h)]
        have he : Real.cos (2 * (Real.pi - x)) = Real.cos (2 * x) := by
          rw [Real.cos_two_mul, Real.cos_pi_sub, neg_sq, Real.cos_two_mul]
        unfold pairWave pairShift P
        rw [Real.cos_pi_sub, he]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (hP.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change q * (Real.pi * t) + (∫ x in (0 : ℝ)..Real.pi, g x) = 2 * ∫ x in (0 : ℝ)..r, P x
  rw [hfold, ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable _ r) (hF.intervalIntegrable r _), hzero, add_zero, htail,
    show Real.pi * t = 2 * r by unfold r; ring]
  ring
end SteklovOdd

namespace SteklovOdd
theorem pairWave_bound {t a b : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : t ≤ 1 / 2)
    (hab : 4 * |b| ≤ |a|) :
    excessCost (pairWave a b) t (pairShift b t) (pairLevel a t) ≤
      oddCosRecip t * (Real.pi / 2 * (a ^ 2 + 2 * b ^ 2)) := by
  have h₁ : 2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), (a * Real.cos x) ^ 2) ≤
      oddCosRecip t * (Real.pi / 2 * a ^ 2) := by
    simpa [oddWave, oddCost] using oddWave_tail (fun _ => a) 1 ht
  have hp := mul_pos Real.pi_pos ht.1
  have hu : Real.pi * t ≤ Real.pi / 2 := by
    linarith only [mul_le_mul_of_nonneg_left ht' Real.pi_pos.le]
  have hcos : 0 ≤ Real.cos (Real.pi * t) := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hp.le, hu⟩
  have hc : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hf : Continuous (fun x => (a * Real.cos x) ^ 2) :=
    (continuous_const.mul Real.continuous_cos).pow 2
  have hg : Continuous (fun x => (b * (Real.cos (2 * x) - Real.cos (Real.pi * t))) ^ 2) :=
    (continuous_const.mul (hc.sub continuous_const)).pow 2
  have h₂ : 2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2),
      (b * (Real.cos (2 * x) - Real.cos (Real.pi * t))) ^ 2) ≤
      oddCosRecip t * (Real.pi * b ^ 2) := by
    calc
      _ ≤ 2 * (∫ _x in (0 : ℝ)..(Real.pi * t / 2), b ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ zero_le_two
        refine intervalIntegral.integral_mono_on (half_pos hp).le
          (hg.intervalIntegrable _ _) intervalIntegrable_const ?_
        intro x hx
        have hl : 0 ≤ Real.cos (2 * x) - Real.cos (Real.pi * t) :=
          sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg zero_le_two hx.1)
            (by linarith only [hu, Real.pi_pos]) (by linarith only [hx.2]))
        have hh : Real.cos (2 * x) - Real.cos (Real.pi * t) ≤ 1 :=
          (sub_le_self _ hcos).trans (Real.cos_le_one _)
        simp only [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hl hh)
      _ = t * (Real.pi * b ^ 2) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (lt_oddCosRecip ht).le
        (mul_nonneg Real.pi_pos.le (sq_nonneg _))
  rw [pairWave_excess ht hab, intervalIntegral.integral_add
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def tailMass (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(Real.pi * t / 2), f x ^ 2) +
    (∫ x in (Real.pi - Real.pi * t / 2)..Real.pi, f x ^ 2)
private theorem excess_integral_on_tail {f : ℝ → ℝ} {a b q : ℝ}
    (hf : Continuous f) (hab : a ≤ b) (hq : ∀ x ∈ Icc a b, q ≤ f x ^ 2) :
    (∫ x in a..b, max (f x ^ 2 - q) 0) = (∫ x in a..b, f x ^ 2) - (b - a) * q := by
  calc
    _ = ∫ x in a..b, f x ^ 2 - q := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact max_eq_left (sub_nonneg.mpr (hq x hx))
    _ = _ := by
      rw [intervalIntegral.integral_sub (f := fun x => f x ^ 2) (g := fun _ => q)
        ((hf.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
theorem excessCost_eq_tailMass_of_threshold {f : ℝ → ℝ} {t q : ℝ}
    (hf : Continuous f) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hl : ∀ x ∈ Icc (0 : ℝ) (Real.pi * t / 2), q ≤ f x ^ 2)
    (hm : ∀ x ∈ Icc (Real.pi * t / 2) (Real.pi - Real.pi * t / 2), f x ^ 2 ≤ q)
    (hr : ∀ x ∈ Icc (Real.pi - Real.pi * t / 2) Real.pi, q ≤ f x ^ 2) :
    excessCost f t 0 q = tailMass t f := by
  have ha := (half_pos (mul_pos Real.pi_pos ht.1)).le
  have hb := sub_le_self Real.pi ha
  have hab : Real.pi * t / 2 ≤ Real.pi - Real.pi * t / 2 := by
    linarith only [mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le]
  have hc : Continuous (fun x => max (f x ^ 2 - q) 0) :=
    ((hf.pow 2).sub continuous_const).max continuous_const
  have hz : (∫ x in (Real.pi * t / 2)..(Real.pi - Real.pi * t / 2),
      max (f x ^ 2 - q) 0) = 0 := by
    calc
      _ = ∫ _ in (Real.pi * t / 2)..(Real.pi - Real.pi * t / 2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        exact max_eq_right (sub_nonpos.mpr (hm x hx))
      _ = 0 := by simp
  simp only [excessCost, sub_zero, tailMass]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (Real.pi * t / 2)) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (Real.pi * t / 2) (Real.pi - Real.pi * t / 2))
      (hc.intervalIntegrable _ _),
    hz, excess_integral_on_tail hf ha hl, excess_integral_on_tail hf hb hr]
  ring
theorem excessCost_eq_tailMass {f : ℝ → ℝ} {t : ℝ}
    (hf : Continuous f) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hanti : AntitoneOn f (Icc (0 : ℝ) Real.pi))
    (hbal : f (Real.pi * t / 2) = -f (Real.pi - Real.pi * t / 2)) :
    excessCost f t 0 ((f (Real.pi * t / 2)) ^ 2) = tailMass t f := by
  let a := Real.pi * t / 2
  let b := Real.pi - a
  change f a = -f b at hbal
  have ha : 0 ≤ a := (half_pos (mul_pos Real.pi_pos ht.1)).le
  have hb : b ≤ Real.pi := sub_le_self _ ha
  have hab : a ≤ b := by
    unfold b a
    linarith only [mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le]
  have ha' : a ∈ Icc (0 : ℝ) Real.pi := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Icc (0 : ℝ) Real.pi := ⟨ha.trans hab, hb⟩
  have hfa : 0 ≤ f a := by linarith only [hanti ha' hb' hab, hbal]
  refine excessCost_eq_tailMass_of_threshold (q := f a ^ 2) hf ht ?_ ?_ ?_
  · intro x hx
    exact pow_le_pow_left₀ hfa (hanti ⟨hx.1, hx.2.trans ha'.2⟩ ha' hx.2) 2
  · intro x hx
    have hx' : x ∈ Icc (0 : ℝ) Real.pi := ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hu := hanti ha' hx' hx.1
    have hl : -f a ≤ f x := by linarith only [hbal, hanti hx' hb' hx.2]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  · intro x hx
    have h : f a ≤ -f x := by
      rw [hbal]
      exact neg_le_neg (hanti hb' ⟨hb'.1.trans hx.1, hx.2⟩ hx.1)
    simpa only [neg_sq] using pow_le_pow_left₀ hfa h 2
theorem tailMass_fold {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    tailMass t f = ∫ x in (0 : ℝ)..(Real.pi * t / 2), f x ^ 2 + f (Real.pi - x) ^ 2 := by
  have hc : Continuous (fun x => f (Real.pi - x) ^ 2) :=
    (hf.comp (continuous_const.sub continuous_id)).pow 2
  rw [tailMass, intervalIntegral.integral_add (f := fun x => f x ^ 2)
      (g := fun x => f (Real.pi - x) ^ 2) ((hf.pow 2).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun x => f x ^ 2), sub_zero]
theorem tailMass_of_antisymm {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ)
    (h : ∀ x : ℝ, f (Real.pi - x) = -f x) :
    tailMass t f = 2 * ∫ x in (0 : ℝ)..(Real.pi * t / 2), f x ^ 2 := by
  rw [tailMass_fold hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [h, neg_sq, two_mul]
end SteklovOdd

namespace SteklovOdd
noncomputable def oddPart (v : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if 2 * i < N then v (2 * i) else 0
noncomputable def evenPart (v : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if 2 * i + 1 < N then v (2 * i + 1) else 0
private theorem double_range_split (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range (2 * N), g i) =
      (∑ i ∈ Finset.range N, g (2 * i)) + ∑ i ∈ Finset.range N, g (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * N.succ = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ g (2 * N + 1), Finset.sum_range_succ g (2 * N), ih,
      Finset.sum_range_succ (fun i => g (2 * i)) N,
      Finset.sum_range_succ (fun i => g (2 * i + 1)) N]
    ring
private theorem prefix_split (v : ℕ → ℝ) (N : ℕ) (g : ℕ → ℝ → ℝ)
    (hz : ∀ i, g i 0 = 0) :
    (∑ i ∈ Finset.range N, g i (v i)) =
      (∑ i ∈ Finset.range N, g (2 * i) (oddPart v N i)) +
        ∑ i ∈ Finset.range N, g (2 * i + 1) (evenPart v N i) := by
  let u (i : ℕ) := if i < N then v i else 0
  calc
    _ = ∑ i ∈ Finset.range N, g i (u i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [show u i = v i from if_pos (Finset.mem_range.mp hi)]
    _ = ∑ i ∈ Finset.range (2 * N), g i (u i) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro i _ hi
      have h : ¬ i < N := fun hlt => hi (Finset.mem_range.mpr hlt)
      rw [show u i = 0 from if_neg h, hz]
    _ = _ := double_range_split (fun i => g i (u i)) N
private theorem even_frequency_cast (i : ℕ) :
    ((2 * i + 1 + 1 : ℕ) : ℝ) = 2 * ((i + 1 : ℕ) : ℝ) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring
theorem halfSeries_split (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    halfSeries v N x = oddWave (oddPart v N) N x + halfSeries (evenPart v N) N (2 * x) := by
  refine (prefix_split v N (fun i c => c * Real.cos (((i + 1 : ℕ) : ℝ) * x))
    (fun _ => zero_mul _)).trans ?_
  unfold oddWave halfSeries
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro i _
  rw [even_frequency_cast, mul_comm 2 (((i + 1 : ℕ) : ℝ)), mul_assoc]
theorem halfCost_split (v : ℕ → ℝ) (N : ℕ) :
    halfCost v N = oddCost (oddPart v N) N + 2 * halfCost (evenPart v N) N := by
  have hs : (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (v i) ^ 2) =
      (∑ i ∈ Finset.range N, ((2 * i + 1 : ℕ) : ℝ) * (oddPart v N i) ^ 2) +
        ∑ i ∈ Finset.range N, ((2 * i + 1 + 1 : ℕ) : ℝ) * (evenPart v N i) ^ 2 :=
    prefix_split v N (fun i c => ((i + 1 : ℕ) : ℝ) * c ^ 2) (fun _ => by simp)
  have he : (∑ i ∈ Finset.range N, ((2 * i + 1 + 1 : ℕ) : ℝ) * (evenPart v N i) ^ 2) =
      2 * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (evenPart v N i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [even_frequency_cast, mul_assoc]
  unfold halfCost oddCost
  rw [hs, he]
  ring
theorem halfSeries_even_reflect (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    halfSeries v N (2 * (Real.pi - x)) = halfSeries v N (2 * x) := by
  unfold halfSeries
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_sub 2, mul_sub, Real.cos_nat_mul_two_pi_sub]
end SteklovOdd

namespace SteklovOdd
theorem pairSeries_excess (v : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht' : t ≤ 1 / 2) (hab : 4 * |v 1| ≤ |v 0|) :
    ∃ d q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v 2) t d q ≤ oddCosRecip t * halfCost v 2 := by
  have hw : halfSeries v 2 = pairWave (v 0) (v 1) := by
    funext x
    rw [halfSeries, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [pairWave]
  have hc : halfCost v 2 = Real.pi / 2 * ((v 0) ^ 2 + 2 * (v 1) ^ 2) := by
    rw [halfCost, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num
  refine ⟨pairShift (v 1) t, pairLevel (v 0) t, by unfold pairLevel; exact sq_nonneg _, ?_⟩
  rw [hw, hc]
  exact pairWave_bound ht ht' hab
def OrderedOdd (v : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ i, evenPart v N i = 0) ∧
    AntitoneOn (oddWave (oddPart v N) N) (Set.Icc (0 : ℝ) Real.pi)
theorem orderedOdd_excess (v : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ho : OrderedOdd v N) :
    ∃ d q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N := by
  have he (x : ℝ) : halfSeries (evenPart v N) N x = 0 := by simp [halfSeries, ho.1]
  have hw : halfSeries v N = oddWave (oddPart v N) N := by
    funext x
    rw [halfSeries_split, he, add_zero]
  have hc : halfCost v N = oddCost (oddPart v N) N := by
    rw [halfCost_split]
    simp [halfCost, ho.1]
  have hf := continuous_oddWave (oddPart v N) N
  have hbal : oddWave (oddPart v N) N (Real.pi * t / 2) =
      -oddWave (oddPart v N) N (Real.pi - Real.pi * t / 2) := by
    rw [oddWave_antisymm, neg_neg]
  refine ⟨0, (oddWave (oddPart v N) N (Real.pi * t / 2)) ^ 2, sq_nonneg _, ?_⟩
  rw [hw, hc, excessCost_eq_tailMass hf ht ho.2 hbal,
    tailMass_of_antisymm hf t (oddWave_antisymm (oddPart v N) N)]
  exact oddWave_tail (oddPart v N) N ht
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def intervalWeight (a b : ℝ) : ℝ → ℝ :=
  (Ioc a b).indicator (fun _ => 1)
noncomputable def tailWeight (t x : ℝ) : ℝ :=
  intervalWeight 0 (Real.pi * t / 2) x +
    intervalWeight (Real.pi - Real.pi * t / 2) Real.pi x
private theorem intervalWeight_mul_integral {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..Real.pi, intervalWeight a b x * g x) = ∫ x in a..b, g x := by
  have hs : Ioc a b ⊆ Ioc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  have he : (fun x => intervalWeight a b x * g x) = (Ioc a b).indicator g := by
    funext x
    by_cases h : x ∈ Ioc a b
    · simp only [intervalWeight, indicator_of_mem h, one_mul]
    · simp only [intervalWeight, indicator_of_notMem h, zero_mul]
  rw [he, intervalIntegral.integral_of_le Real.pi_pos.le, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hs, intervalIntegral.integral_of_le hab.le]
private theorem intervalWeight_integral {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    (∫ x in (0 : ℝ)..Real.pi, intervalWeight a b x) = b - a := by
  simpa only [mul_one, intervalIntegral.integral_const, smul_eq_mul] using
    intervalWeight_mul_integral ha hab hb (fun _ => 1)
theorem intervalWeight_valid {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    HalfWeight (intervalWeight a b) ((b - a) / Real.pi) := by
  constructor
  · have h : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 Real.pi :=
      intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le Real.pi_pos.le] at h ⊢
    exact h.indicator measurableSet_Ioc
  · intro x _
    by_cases hx : x ∈ Ioc a b
    · rw [intervalWeight, indicator_of_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [intervalWeight, indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [intervalWeight_integral ha hab hb, mul_div_cancel₀ _ Real.pi_pos.ne']
theorem intervalWeight_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (f : ℝ → ℝ) :
    halfMass (intervalWeight a b) f = ∫ x in a..b, f x ^ 2 :=
  intervalWeight_mul_integral ha hab hb (fun x => f x ^ 2)
private theorem tail_locations {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < Real.pi * t / 2 ∧ Real.pi * t / 2 ≤ Real.pi - Real.pi * t / 2 ∧
      Real.pi - Real.pi * t / 2 < Real.pi := by
  have hp := half_pos (mul_pos Real.pi_pos ht.1)
  exact ⟨hp, by linarith only [mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le],
    sub_lt_self _ hp⟩
theorem tailWeight_valid {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HalfWeight (tailWeight t) t := by
  obtain ⟨hl, hm, hr⟩ := tail_locations ht
  have h₁ := intervalWeight_valid le_rfl hl (hm.trans hr.le)
  have h₂ := intervalWeight_valid (hl.le.trans hm) hr le_rfl
  refine ⟨h₁.integrable.add h₂.integrable, ?_, ?_⟩
  · intro x hx
    rcases le_or_gt x (Real.pi * t / 2) with h | h
    · have hnot : x ∉ Ioc (Real.pi - Real.pi * t / 2) Real.pi :=
        fun h' => (not_lt_of_ge (h.trans hm)) h'.1
      have hz : intervalWeight (Real.pi - Real.pi * t / 2) Real.pi x = 0 := by
        simp only [intervalWeight, indicator_of_notMem hnot]
      rw [tailWeight, hz, add_zero]
      exact h₁.bounds x hx
    · have hnot : x ∉ Ioc (0 : ℝ) (Real.pi * t / 2) := fun h' => (not_le_of_gt h) h'.2
      have hz : intervalWeight 0 (Real.pi * t / 2) x = 0 := by
        simp only [intervalWeight, indicator_of_notMem hnot]
      rw [tailWeight, hz, zero_add]
      exact h₂.bounds x hx
  · unfold tailWeight
    rw [intervalIntegral.integral_add h₁.integrable h₂.integrable,
      intervalWeight_integral le_rfl hl (hm.trans hr.le),
      intervalWeight_integral (hl.le.trans hm) hr le_rfl]
    ring
theorem tailWeight_mass {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    halfMass (tailWeight t) f = tailMass t f := by
  obtain ⟨hl, hm, hr⟩ := tail_locations ht
  have h₁ := intervalWeight_valid le_rfl hl (hm.trans hr.le)
  have h₂ := intervalWeight_valid (hl.le.trans hm) hr le_rfl
  simp only [halfMass, tailWeight, add_mul]
  rw [intervalIntegral.integral_add (h₁.sq_int hf) (h₂.sq_int hf), tailMass]
  exact congrArg₂ (· + ·) (intervalWeight_mass le_rfl hl (hm.trans hr.le) f)
    (intervalWeight_mass (hl.le.trans hm) hr le_rfl f)
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def polarTrace (p : TrigPoly) (r x : ℝ) : ℝ :=
  ∑ n ∈ angularSupport p, r ^ n * radialCoeff p x n
noncomputable def polarRadial (p : TrigPoly) (r x : ℝ) : ℝ :=
  radialComponent (angularSupport p) (radialCoeff p x) r
noncomputable def polarTangent (p : TrigPoly) (r x : ℝ) : ℝ :=
  radialComponent (angularSupport p) (tangentialCoeff p x) r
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
theorem continuous_polarTrace (p : TrigPoly) :
    Continuous (fun z : ℝ × ℝ => polarTrace p z.1 z.2) := by
  unfold polarTrace
  refine continuous_finsetSum _ ?_
  intro n _
  exact (continuous_fst.pow n).mul ((continuous_radialCoeff_angle p n).comp continuous_snd)
theorem continuous_polarRadial (p : TrigPoly) :
    Continuous (fun z : ℝ × ℝ => polarRadial p z.1 z.2) := by
  unfold polarRadial radialComponent radialMonomial
  refine continuous_finsetSum _ ?_
  intro n _
  exact (continuous_const.mul (continuous_fst.pow (n - 1))).mul
    ((continuous_radialCoeff_angle p n).comp continuous_snd)
theorem continuous_polarTangent (p : TrigPoly) :
    Continuous (fun z : ℝ × ℝ => polarTangent p z.1 z.2) := by
  unfold polarTangent radialComponent radialMonomial
  refine continuous_finsetSum _ ?_
  intro n _
  exact (continuous_const.mul (continuous_fst.pow (n - 1))).mul
    ((continuous_tangentialCoeff_angle p n).comp continuous_snd)
private theorem hasDerivAt_radialCoeff_angle (p : TrigPoly) (a l x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => radialCoeff p (a + l * y) n)
      ((n : ℝ) * l * tangentialCoeff p (a + l * x) n) x := by
  have hd : HasDerivAt (fun y => (n : ℝ) * (a + l * y)) ((n : ℝ) * l) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul l).const_add a).const_mul (n : ℝ)
  have he : (n : ℝ) * l * tangentialCoeff p (a + l * x) n =
      p.1 n * (-Real.sin (n * (a + l * x)) * (n * l)) +
      sineCoeff p n * (Real.cos (n * (a + l * x)) * (n * l)) := by
    unfold tangentialCoeff
    ring
  rw [he]
  exact (hd.cos.const_mul (p.1 n)).add (hd.sin.const_mul (sineCoeff p n))
theorem hasDerivAt_polarTrace_angle (p : TrigPoly) (a l r x : ℝ) :
    HasDerivAt (fun y => polarTrace p r (a + l * y))
      (r * l * polarTangent p r (a + l * x)) x := by
  have he (n : ℕ) : r * l * (radialMonomial n r * tangentialCoeff p (a + l * x) n) =
      r ^ n * ((n : ℝ) * l * tangentialCoeff p (a + l * x) n) := by
    cases n with
    | zero => simp [radialMonomial]
    | succ n =>
      rw [radialMonomial, Nat.succ_sub_one, pow_succ]
      ring
  unfold polarTrace polarTangent radialComponent
  rw [Finset.mul_sum]
  simp only [he]
  exact HasDerivAt.fun_sum (u := angularSupport p)
    (A := fun n y => r ^ n * radialCoeff p (a + l * y) n)
    (fun n _ => (hasDerivAt_radialCoeff_angle p a l x n).const_mul (r ^ n))
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem cosMoment_radial_sum (p : TrigPoly) (a l : ℝ) (i : ℕ) (w : ℕ → ℝ) :
    cosMoment (fun x => ∑ n ∈ angularSupport p, w n * radialCoeff p (a + l * x) n) i =
      ∑ n ∈ angularSupport p, w n * cosMoment (fun x => radialCoeff p (a + l * x) n) i := by
  let k := ((i + 1 : ℕ) : ℝ)
  have ha : Continuous (fun x : ℝ => a + l * x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hk : Continuous (fun x : ℝ => Real.cos (k * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc (n : ℕ) : Continuous (fun x : ℝ =>
      w n * (radialCoeff p (a + l * x) n * Real.cos (k * x))) :=
    continuous_const.mul (((continuous_radialCoeff_angle p n).comp ha).mul hk)
  simp only [cosMoment, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum (s := angularSupport p)
    (f := fun n x => w n * (radialCoeff p (a + l * x) n * Real.cos (k * x)))
    (fun n _ => (hc n).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, k]
theorem cosMoment_polar_deriv (p : TrigPoly) (a l r : ℝ) (i : ℕ) :
    HasDerivAt (fun s => cosMoment (fun x => polarTrace p s (a + l * x)) i)
      (cosMoment (fun x => polarRadial p r (a + l * x)) i) r := by
  let b (n : ℕ) := cosMoment (fun x => radialCoeff p (a + l * x) n) i
  have ht : (fun s => cosMoment (fun x => polarTrace p s (a + l * x)) i) =
      fun s => ∑ n ∈ angularSupport p, s ^ n * b n := by
    funext s
    exact cosMoment_radial_sum p a l i (fun n => s ^ n)
  have hr : cosMoment (fun x => polarRadial p r (a + l * x)) i =
      ∑ n ∈ angularSupport p, radialMonomial n r * b n :=
    cosMoment_radial_sum p a l i (fun n => radialMonomial n r)
  rw [ht, hr]
  exact HasDerivAt.fun_sum (u := angularSupport p) (A := fun n s => s ^ n * b n)
    (A' := fun n => radialMonomial n r * b n)
    (fun n _ => (hasDerivAt_pow n r).mul_const (b n))
private theorem sinMoment_of_deriv {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (i : ℕ) :
    sinMoment g i = -((i + 1 : ℕ) : ℝ) * cosMoment f i := by
  let k := ((i + 1 : ℕ) : ℝ)
  have hs (x : ℝ) : HasDerivAt (fun y => Real.sin (k * y)) (k * Real.cos (k * x)) x := by
    rw [mul_comm k (Real.cos _)]
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).sin
  have hc : Continuous (fun x : ℝ => k * Real.cos (k * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := Real.pi) (u := fun x => Real.sin (k * x)) (v := f)
    (u' := fun x => k * Real.cos (k * x)) (v' := g)
    (fun x _ => hs x) (fun x _ => hd x)
    (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hπ : Real.sin (k * Real.pi) = 0 := Real.sin_nat_mul_pi (i + 1)
  have hl (x : ℝ) : Real.sin (k * x) * g x = g x * Real.sin (k * x) := mul_comm _ _
  have hr (x : ℝ) : k * Real.cos (k * x) * f x = k * (f x * Real.cos (k * x)) := by ring
  simp only [hl, hr, hπ, mul_zero, Real.sin_zero, zero_mul, sub_zero, zero_sub,
    intervalIntegral.integral_const_mul] at h
  rw [neg_mul]
  exact h
theorem cosMoment_polar_tangent (p : TrigPoly) (a l r : ℝ) (i : ℕ) :
    r * l * sinMoment (fun x => polarTangent p r (a + l * x)) i =
      -((i + 1 : ℕ) : ℝ) * cosMoment (fun x => polarTrace p r (a + l * x)) i := by
  have ht : Continuous (fun x : ℝ => polarTangent p r (a + l * x)) := by
    have hc : Continuous (fun x : ℝ => (r, a + l * x)) :=
      continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
    simpa only [Function.comp_def] using (continuous_polarTangent p).comp hc
  have hg : Continuous (fun x : ℝ => r * l * polarTangent p r (a + l * x)) :=
    continuous_const.mul ht
  rw [← sinMoment_of_deriv (f := fun x => polarTrace p r (a + l * x))
    (g := fun x => r * l * polarTangent p r (a + l * x))
    (hasDerivAt_polarTrace_angle p a l r) hg i]
  simp only [sinMoment, mul_assoc, intervalIntegral.integral_const_mul]
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
theorem continuous_half_integral {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun r => ∫ x in (0 : ℝ)..Real.pi, f r x) := by
  have hc := continuous_parametric_integral_of_continuous (μ := volume)
    (s := Icc (0 : ℝ) Real.pi) (f := f) hf isCompact_Icc
  simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
    using hc
theorem half_integral_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ r in (0 : ℝ)..1, ∫ x in (0 : ℝ)..Real.pi, f r x) =
      ∫ x in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..1, f r x := by
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le zero_le_one, uIoc_of_le Real.pi_pos.le]
  have hi := hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi))) (μ := volume)
  exact hi.mono_set fun _ h => ⟨Ioc_subset_Icc_self h.1, Ioc_subset_Icc_self h.2⟩
theorem half_angular_substitution (f : ℝ → ℝ) (a l : ℝ) :
    l * (∫ x in (0 : ℝ)..Real.pi, f (a + l * x)) = ∫ y in a..a + l * Real.pi, f y := by
  simpa only [smul_eq_mul, mul_zero, add_zero] using
    (intervalIntegral.smul_integral_comp_add_mul f l a (a := 0) (b := Real.pi))
theorem half_square_pair {r l n u v w : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l)
    (he : r * l * w = -n * u) :
    n * (2 * u * v) ≤ l * r * (v ^ 2 + w ^ 2) := by
  have hs := mul_nonneg (mul_nonneg hr hl) (sq_nonneg (v + w))
  linarith only [hs, congrArg (fun z => z * v) he]
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def halfFlux (p : TrigPoly) (a l : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (2 / Real.pi) * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) *
    (2 * cosMoment (fun x => polarTrace p r (a + l*x)) i *
      cosMoment (fun x => polarRadial p r (a + l*x)) i)
theorem halfFlux_bound (p : TrigPoly) (a : ℝ) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (N : ℕ) : halfFlux p a l N r ≤ l * r * (∫ x in (0 : ℝ)..Real.pi,
      (polarRadial p r (a + l*x))^2 + (polarTangent p r (a + l*x))^2) := by
  let f := fun x => polarRadial p r (a + l*x)
  let g := fun x => polarTangent p r (a + l*x)
  have hc : Continuous (fun x : ℝ => (r, a + l*x)) :=
    continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
  have hf : Continuous f := by simpa only [f, Function.comp_def] using (continuous_polarRadial p).comp hc
  have hg : Continuous g := by simpa only [g, Function.comp_def] using (continuous_polarTangent p).comp hc
  have hb := mul_le_mul_of_nonneg_left
    (add_le_add (cosMoment_bessel hf N) (sinMoment_bessel hg N)) (mul_nonneg hl hr)
  rw [← intervalIntegral.integral_add (f := fun x => (f x)^2) (g := fun x => (g x)^2) ((hf.pow 2).intervalIntegrable _ _)
    ((hg.pow 2).intervalIntegrable _ _), ← mul_add, ← Finset.sum_add_distrib,
    mul_left_comm (l * r) (2 / Real.pi), Finset.mul_sum] at hb
  refine le_trans ?_ hb
  apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_lt_two.le Real.pi_pos.le)
  refine Finset.sum_le_sum ?_
  intro i _
  exact half_square_pair hr hl (cosMoment_polar_tangent p a l r i)
private theorem halfMoment_cont {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (i : ℕ) : Continuous (fun r => cosMoment (u r) i) := by
  unfold cosMoment
  apply continuous_half_integral
  exact hu.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
theorem continuous_halfFlux (p : TrigPoly) (a l : ℝ) (N : ℕ) :
    Continuous (halfFlux p a l N) := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, a + l * z.2)) :=
    continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd))
  have hu : Continuous (Function.uncurry (fun r x => polarTrace p r (a + l*x))) :=
    by unfold Function.uncurry; simpa only [Function.comp_def] using (continuous_polarTrace p).comp hc
  have hv : Continuous (Function.uncurry (fun r x => polarRadial p r (a + l*x))) :=
    by unfold Function.uncurry; simpa only [Function.comp_def] using (continuous_polarRadial p).comp hc
  unfold halfFlux
  apply continuous_const.mul
  refine continuous_finsetSum _ ?_
  intro i _
  exact continuous_const.mul ((continuous_const.mul (halfMoment_cont hu i)).mul
    (halfMoment_cont hv i))
theorem halfFlux_integral (p : TrigPoly) (a l : ℝ) (N : ℕ) :
    (∫ r in (0 : ℝ)..1, halfFlux p a l N r) =
      (2 / Real.pi) * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) *
        (cosMoment (fun x => trigEval p (a + l*x)) i)^2 := by
  let C := fun (i : ℕ) (r : ℝ) => cosMoment (fun x => polarTrace p r (a + l*x)) i
  let D := fun (i : ℕ) (r : ℝ) => cosMoment (fun x => polarRadial p r (a + l*x)) i
  let n := fun i : ℕ => ((i + 1 : ℕ) : ℝ)
  let H := fun r => (2 / Real.pi) * ∑ i ∈ Finset.range N, n i * (C i r)^2
  have hd (r : ℝ) : HasDerivAt H (halfFlux p a l N r) r := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum (u := Finset.range N)
      (A := fun i s => n i * (C i s)^2) (A' := fun i => n i * (2 * C i r * D i r)) ?_)
    intro i _
    have hv : HasDerivAt (C i) (D i r) r := cosMoment_polar_deriv p a l r i
    simpa using (hv.pow 2).const_mul (n i)
  have hzero (i : ℕ) : C i 0 = 0 := by
    have h := cosMoment_polar_tangent p a l 0 i
    rw [zero_mul, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  have he : H 0 = 0 := by simp [H, hzero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (fun r _ => hd r)
    ((continuous_halfFlux p a l N).intervalIntegrable _ _), he, sub_zero]
  simp only [H, C, n, polarTrace_one]
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def rayCost (p : TrigPoly) (a l r : ℝ) : ℝ :=
  l * r * (∫ x in (0 : ℝ)..Real.pi,
    polarRadial p r (a + l * x) ^ 2 + polarTangent p r (a + l * x) ^ 2)
private noncomputable def rayDensity (p : TrigPoly) (a l r x : ℝ) : ℝ :=
  r * (polarRadial p r (a + l * x) ^ 2 + polarTangent p r (a + l * x) ^ 2)
private theorem continuous_rayDensity (p : TrigPoly) (a l : ℝ) :
    Continuous (Function.uncurry (rayDensity p a l)) := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, a + l * z.2)) :=
    continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd))
  exact continuous_fst.mul ((((continuous_polarRadial p).comp hc).pow 2).add
    (((continuous_polarTangent p).comp hc).pow 2))
private theorem rayCost_eq (p : TrigPoly) (a l : ℝ) :
    rayCost p a l = fun r => l * ∫ x in (0 : ℝ)..Real.pi, rayDensity p a l r x := by
  funext r
  unfold rayCost rayDensity
  rw [intervalIntegral.integral_const_mul, mul_assoc]
theorem continuous_rayCost (p : TrigPoly) (a l : ℝ) : Continuous (rayCost p a l) := by
  rw [rayCost_eq]
  exact continuous_const.mul (continuous_half_integral (continuous_rayDensity p a l))
theorem rayCost_total (p : TrigPoly) (a l : ℝ) :
    (∫ r in (0 : ℝ)..1, rayCost p a l r) =
      ∫ y in a..a + l * Real.pi, angularEnergy p y := by
  have he (x : ℝ) :
      (∫ r in (0 : ℝ)..1, rayDensity p a l r x) = angularEnergy p (a + l * x) :=
    (angularEnergy_radial p (a + l * x)).symm
  rw [rayCost_eq, intervalIntegral.integral_const_mul,
    half_integral_swap (continuous_rayDensity p a l)]
  simp only [he]
  exact half_angular_substitution (angularEnergy p) a l
end SteklovOdd

namespace SteklovOdd
private theorem halfSeries_of_polynomial (p : Polynomial ℝ) :
    ∃ (c : ℝ) (v : ℕ → ℝ) (N : ℕ), ∀ x : ℝ,
      p.eval (Real.cos x) = c + halfSeries v N x := by
  let S := Polynomial.Chebyshev.chebyshevTsequence ℝ
  have hu (i : ℕ) : IsUnit (S i).leadingCoeff :=
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i))
  let B := S.basis hu
  have hb (i : ℕ) : B i = Polynomial.Chebyshev.T ℝ (i : ℤ) := S.basis_eq_self hu i
  let a := B.repr p
  let N := a.support.sup id
  have hs : a.support ⊆ Finset.range (N + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hp : (∑ i ∈ Finset.range (N + 1), a i • B i) = p :=
    (Finsupp.sum_of_support_subset a hs (fun i r => r • B i)
      (fun _ _ => zero_smul _ _)).symm.trans (B.linearCombination_repr p)
  refine ⟨a 0, fun i => a (i + 1), N, ?_⟩
  intro x
  calc
    p.eval (Real.cos x) =
        (∑ i ∈ Finset.range (N + 1), a i • B i).eval (Real.cos x) :=
      congrArg (fun q : Polynomial ℝ => q.eval (Real.cos x)) hp.symm
    _ = ∑ i ∈ Finset.range (N + 1), a i * Real.cos ((i : ℝ) * x) := by
      rw [Polynomial.eval_finsetSum]
      simp only [hb, Polynomial.eval_smul, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast,
        smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [halfSeries, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
theorem halfSeries_dense {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ (c : ℝ) (v : ℕ → ℝ) (N : ℕ), ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
      |f x - (c + halfSeries v N x)| < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun z => f (Real.arccos z)) (hf.comp Real.continuous_arccos).continuousOn ε he
  obtain ⟨c, v, N, h⟩ := halfSeries_of_polynomial p
  refine ⟨c, v, N, ?_⟩
  intro x hx
  have hpx := hp (Real.cos x) ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  rw [Real.arccos_cos hx.1 hx.2, h x, abs_sub_comm] at hpx
  exact hpx
end SteklovOdd

namespace SteklovOdd
noncomputable def halfCoeff (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (2 / Real.pi) * cosMoment f i
noncomputable def halfAverage (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..Real.pi, f x) / Real.pi
private theorem half_sq_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..Real.pi, (f x - g x) ^ 2) =
      (∫ x in (0 : ℝ)..Real.pi, f x ^ 2) + (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) -
        2 * (∫ x in (0 : ℝ)..Real.pi, f x * g x) := by
  have he (x : ℝ) : (f x - g x) ^ 2 = f x ^ 2 + g x ^ 2 - 2 * (f x * g x) := by ring
  have hp : Continuous (fun x => 2 * (f x * g x)) := continuous_const.mul (hf.mul hg)
  simp only [he]
  rw [intervalIntegral.integral_sub (f := fun x => f x ^ 2 + g x ^ 2) (((hf.pow 2).add (hg.pow 2)).intervalIntegrable _ _)
      (hp.intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun x => f x ^ 2) (g := fun x => g x ^ 2) ((hf.pow 2).intervalIntegrable _ _)
      ((hg.pow 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
private theorem half_error_formula {f : ℝ → ℝ} (hf : Continuous f)
    (c : ℝ) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (f x - (c + halfSeries v N x)) ^ 2) =
      (∫ x in (0 : ℝ)..Real.pi, f x ^ 2) +
        (Real.pi * c ^ 2 - 2 * (c * ∫ x in (0 : ℝ)..Real.pi, f x)) +
        ∑ i ∈ Finset.range N, (Real.pi / 2 * (v i) ^ 2 - 2 * (v i * cosMoment f i)) := by
  have hv := continuous_halfSeries v N
  have hc : Continuous (fun _ : ℝ => c) := continuous_const
  have hpair : (∫ x in (0 : ℝ)..Real.pi, (f x - c) * halfSeries v N x) =
      ∑ i ∈ Finset.range N, v i * cosMoment f i := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun x => f x * halfSeries v N x) (g := fun x => c * halfSeries v N x) ((hf.mul hv).intervalIntegrable _ _)
        ((hc.mul hv).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, halfSeries_mean, mul_zero, sub_zero,
      integral_mul_halfSeries hf]
  have he (x : ℝ) : f x - (c + halfSeries v N x) = f x - c - halfSeries v N x := by ring
  simp only [he]
  rw [half_sq_sub (f := fun x => f x - c) (hf.sub hc) hv, half_sq_sub hf hc, hpair, halfSeries_sq,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring
theorem halfAverage_mul (f : ℝ → ℝ) :
    Real.pi * halfAverage f = ∫ x in (0 : ℝ)..Real.pi, f x := by
  rw [halfAverage, mul_comm, div_mul_cancel₀ _ Real.pi_pos.ne']
theorem halfCoeff_mul (f : ℝ → ℝ) (i : ℕ) :
    Real.pi / 2 * halfCoeff f i = cosMoment f i := by
  rw [halfCoeff, ← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ two_ne_zero,
    div_self Real.pi_pos.ne', one_mul]
private theorem half_quadratic_min {p a b : ℝ} (hp : 0 ≤ p) (h : p * a = b) (x : ℝ) :
    p * a ^ 2 - 2 * (a * b) ≤ p * x ^ 2 - 2 * (x * b) := by
  rw [← h, ← sub_nonneg, show p * x ^ 2 - 2 * (x * (p * a)) -
    (p * a ^ 2 - 2 * (a * (p * a))) = p * (x - a) ^ 2 by ring]
  exact mul_nonneg hp (sq_nonneg _)
theorem halfProjection_le {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (f x - (halfAverage f + halfSeries (halfCoeff f) N x)) ^ 2) ≤
      ∫ x in (0 : ℝ)..Real.pi, (f x - (c + halfSeries v N x)) ^ 2 := by
  rw [half_error_formula hf, half_error_formula hf]
  refine add_le_add (add_le_add le_rfl (half_quadratic_min Real.pi_pos.le
    (halfAverage_mul f) c)) (Finset.sum_le_sum ?_)
  intro i _
  exact half_quadratic_min Real.pi_div_two_pos.le (halfCoeff_mul f i) (v i)
theorem halfProjection_close {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, (∫ x in (0 : ℝ)..Real.pi,
      (f x - (halfAverage f + halfSeries (halfCoeff f) N x)) ^ 2) ≤ δ := by
  have hp := div_pos hδ Real.pi_pos
  obtain ⟨c, v, N, he⟩ := halfSeries_dense hf (Real.sqrt_pos.mpr hp)
  refine ⟨N, (halfProjection_le hf c v N).trans ?_⟩
  have hc : Continuous (fun x => (f x - (c + halfSeries v N x)) ^ 2) :=
    (hf.sub (continuous_const.add (continuous_halfSeries v N))).pow 2
  calc
    _ ≤ (∫ _x in (0 : ℝ)..Real.pi, δ / Real.pi) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) ?_
      intro x hx
      have h := pow_le_pow_left₀ (abs_nonneg _) (he x hx).le 2
      rwa [sq_abs, Real.sq_sqrt hp.le] at h
    _ = δ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm,
        div_mul_cancel₀ _ Real.pi_pos.ne']
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem halfCost_coeff (f : ℝ → ℝ) (N : ℕ) :
    halfCost (halfCoeff f) N =
      (2 / Real.pi) * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (cosMoment f i)^2 := by
  rw [halfCost, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [halfCoeff]
  field_simp [Real.pi_ne_zero]
theorem halfTrace_energy (p : TrigPoly) (a : ℝ) {l : ℝ} (hl : 0 ≤ l) (N : ℕ) :
    halfCost (halfCoeff (fun x => trigEval p (a + l * x))) N ≤
      ∫ y in a..a + l * Real.pi, angularEnergy p y := by
  rw [halfCost_coeff, ← halfFlux_integral p a l N, ← rayCost_total]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_halfFlux p a l N).intervalIntegrable _ _)
    ((continuous_rayCost p a l).intervalIntegrable _ _) ?_
  exact fun _ hr => halfFlux_bound p a hl hr.1 N
theorem halfTrace_sector (p : TrigPoly) {a b : ℝ} (hab : a < b) (N : ℕ) :
    halfCost (halfCoeff (fun x => trigEval p (a + (b-a)/Real.pi * x))) N ≤
      ∫ y in a..b, angularEnergy p y := by
  have h := halfTrace_energy p a (div_pos (sub_pos.mpr hab) Real.pi_pos).le N
  rwa [div_mul_cancel₀ _ Real.pi_pos.ne', add_comm a (b-a), sub_add_cancel] at h
end SteklovOdd

namespace SteklovOdd
open Set Filter OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem halfTransfer {f w : ℝ → ℝ} {t M : ℝ} (hw : HalfWeight w t)
    (hf : Continuous f) (hz : (∫ x in (0 : ℝ)..Real.pi, w x * f x) = 0)
    (h : ∀ N : ℕ, ∃ d : ℝ, halfMass w (fun x => halfSeries (halfCoeff f) N x - d) ≤ M) :
    halfMass w f ≤ M := by
  have hs (s : ℝ) (hs : 0 < s) : halfMass w f ≤ (1+s)*M := by
    apply le_of_not_gt
    intro hlt
    have hp := sub_pos.mpr (mul_lt_mul_of_pos_left hlt hs)
    have hden := add_pos zero_lt_one hs
    obtain ⟨N, hN⟩ := halfProjection_close hf (div_pos (half_pos hp) hden)
    obtain ⟨d, hd⟩ := h N
    have he := hw.centered_estimate hf (continuous_halfSeries (halfCoeff f) N)
      hz (halfAverage f) d hs
    have hn := (le_div_iff₀ hden).mp hN
    have hd' := mul_le_mul_of_nonneg_left hd (mul_pos hden hs).le
    linarith only [hn, hd', he, hp]
  have hc : Continuous (fun s : ℝ => (1+s)*M) :=
    (continuous_const.add continuous_id).mul continuous_const
  have hl := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have he : halfMass w f ≤ (1 + (0 : ℝ)) * M :=
    ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun s hpos => hs s hpos)
  simpa only [add_zero, one_mul] using he
theorem halfTrace_bound {w : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hw : HalfWeight w t) (hest : HalfEstimate w t) (p : TrigPoly)
    {a b : ℝ} (hab : a < b)
    (hz : (∫ x in (0 : ℝ)..Real.pi, w x * trigEval p (a + (b-a)/Real.pi * x)) = 0) :
    halfMass w (fun x => trigEval p (a + (b-a)/Real.pi * x)) ≤
      oddCosRecip t * ∫ y in a..b, angularEnergy p y := by
  have hf : Continuous (fun x => trigEval p (a + (b-a)/Real.pi * x)) :=
    (analyticOnNhd_trigEval p).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))
  have hp : 0 ≤ oddCosRecip t := by
    rcases ht.2.lt_or_eq with h | h
    · exact (oddCosRecip_bounds ⟨ht.1, h⟩).1.le
    · rw [h, oddCosRecip_one]
      exact zero_le_one
  apply halfTransfer hw hf hz
  intro N
  obtain ⟨d, hd⟩ := hest (halfCoeff (fun x => trigEval p (a + (b-a)/Real.pi * x))) N
  exact ⟨d, hd.trans (mul_le_mul_of_nonneg_left (halfTrace_sector p hab N) hp)⟩
end SteklovOdd

namespace SteklovOdd
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def seriesPoly (v : ℕ → ℝ) (N : ℕ) (c : ℝ) : TrigPoly :=
  (Finsupp.onFinset (Finset.range (N+1))
    (fun n => if n = 0 then c else if n ≤ N then v (n-1) else 0)
    (by
      intro i hi
      apply Finset.mem_range.mpr
      by_contra hn
      exact hi (by simp only [if_neg (show i ≠ 0 by omega), if_neg (show ¬i ≤ N by omega)])), 0)
private theorem seriesPoly_sum (v : ℕ → ℝ) (N : ℕ) (c : ℝ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ i, g i 0 = 0) :
    (seriesPoly v N c).1.sum g = g 0 c + ∑ i ∈ Finset.range N, g (i+1) (v i) := by
  have hs : (seriesPoly v N c).1.support ⊆ Finset.range (N+1) := by
    intro i hi
    by_contra hn
    rw [Finset.mem_range] at hn
    apply Finsupp.mem_support_iff.mp hi
    simp [seriesPoly, show i ≠ 0 by omega, show ¬i ≤ N by omega]
  rw [Finsupp.sum_of_support_subset _ hs g (fun i _ => hg i), Finset.sum_range_succ', add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
  · simp [seriesPoly]
  · intro i hi
    have h : i < N := Finset.mem_range.mp hi
    simp [seriesPoly, Nat.succ_le_of_lt h]
theorem seriesPoly_eval (v : ℕ → ℝ) (N : ℕ) (c x : ℝ) :
    trigEval (seriesPoly v N c) x = c + halfSeries v N x := by
  rw [trigEval, seriesPoly_sum v N c (fun n a => a * Real.cos ((n : ℝ) * x)) (by simp)]
  simp [seriesPoly, halfSeries]
theorem seriesPoly_energy (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    dirichletEnergy (seriesPoly v N c) = 2 * halfCost v N := by
  rw [dirichletEnergy, seriesPoly_sum v N c (fun n a => (n : ℝ) * a ^ 2) (by simp)]
  simp [seriesPoly, halfCost]
  ring
theorem seriesPoly_half (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    (∫ x in (0 : ℝ)..Real.pi, angularEnergy (seriesPoly v N c) x) = halfCost v N := by
  let p := seriesPoly v N c
  have he (x : ℝ) : angularEnergy p (-x) = angularEnergy p x := by
    have hs (n : ℕ) : sineCoeff p n = 0 := by simp [p, sineCoeff, seriesPoly]
    simp only [angularEnergy, angularEntry, hs, mul_zero, zero_mul, sub_self, add_zero,
      mul_neg, Real.cos_neg]
  have hr (x : ℝ) : angularEnergy p (2 * Real.pi - x) = angularEnergy p x := by
    rw [sub_eq_neg_add, angularEnergy_periodic p (-x), he]
  have h : (∫ x in (0 : ℝ)..Real.pi, angularEnergy p x) =
      ∫ x in Real.pi..2 * Real.pi, angularEnergy p x := by
    calc
      _ = ∫ x in (0 : ℝ)..Real.pi, angularEnergy p (2 * Real.pi - x) := by simp only [hr]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left, sub_zero,
          show 2 * Real.pi - Real.pi = Real.pi by ring]
  have hc := continuous_angularEnergy p
  have ht := angularEnergy_total p
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ Real.pi) (hc.intervalIntegrable _ _), ← h,
    show dirichletEnergy p = 2 * halfCost v N from seriesPoly_energy v N c] at ht
  change (∫ x in (0 : ℝ)..Real.pi, angularEnergy p x) = halfCost v N
  linarith only [ht]
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem halfCost_nonneg (v : ℕ → ℝ) (N : ℕ) : 0 ≤ halfCost v N :=
  mul_nonneg (half_pos Real.pi_pos).le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
noncomputable def intervalShift (v : ℕ → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  halfAverage (fun x => halfSeries v N (a + (b-a)/Real.pi * x))
theorem halfSeries_interval (v : ℕ → ℝ) (N : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    (∫ x in a..b, (halfSeries v N x - intervalShift v N a b) ^ 2) ≤
      (b-a)/Real.pi * halfCost v N := by
  let l := (b-a)/Real.pi
  let f (x : ℝ) := halfSeries v N (a + l * x)
  let d := intervalShift v N a b
  let p := seriesPoly v N (-d)
  let w : ℝ → ℝ := fun _ => 1
  have hw : HalfWeight w 1 :=
    ⟨intervalIntegrable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩, by simp [w]⟩
  have ht : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hf : Continuous f :=
    (continuous_halfSeries v N).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hz : (∫ x in (0 : ℝ)..Real.pi, w x * trigEval p (a + l * x)) = 0 := by
    simp only [w, p, seriesPoly_eval, one_mul]
    change (∫ x in (0 : ℝ)..Real.pi, -d + f x) = 0
    rw [intervalIntegral.integral_add (f := fun _ => -d) (g := f)
      intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg,
      show Real.pi * d = _ from halfAverage_mul f, neg_add_cancel]
  have hi := halfTrace_bound ht hw (halfEstimate_full hw) p hab hz
  have hsub : (∫ x in a..b, angularEnergy p x) ≤ halfCost v N := by
    refine le_trans (intervalIntegral.integral_mono_interval ha hab.le hb
      (f := angularEnergy p) (Filter.Eventually.of_forall (angularEnergy_nonneg p))
      ((continuous_angularEnergy p).intervalIntegrable _ _)) ?_
    exact (seriesPoly_half v N (-d)).le
  rw [oddCosRecip_one, one_mul] at hi
  have hh := hi.trans hsub
  simp only [halfMass, w, one_mul, p, seriesPoly_eval, neg_add_eq_sub] at hh
  have he : a + l * Real.pi = b := by
    rw [show l * Real.pi = b-a from div_mul_cancel₀ _ Real.pi_pos.ne']
    ring
  have h := half_angular_substitution (fun x => (halfSeries v N x - d)^2) a l
  rw [he] at h
  exact h.symm.le.trans (mul_le_mul_of_nonneg_left hh
    (div_pos (sub_pos.mpr hab) Real.pi_pos).le)
end SteklovOdd

namespace SteklovOdd
theorem halfSeries_tail_identity (v : ℕ → ℝ) (N : ℕ) (t d : ℝ) :
    tailMass t (fun x => halfSeries v N x - d) =
      2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), oddWave (oddPart v N) N x ^ 2) +
      (∫ x in (0 : ℝ)..(Real.pi * t), (halfSeries (evenPart v N) N x - d) ^ 2) := by
  let o := oddWave (oddPart v N) N
  let e (x : ℝ) := (halfSeries (evenPart v N) N x - d) ^ 2
  have ho : Continuous (fun x => 2 * (o x)^2) :=
    continuous_const.mul ((continuous_oddWave _ _).pow 2)
  have he : Continuous (fun x : ℝ => 2 * e (2*x)) :=
    continuous_const.mul ((((continuous_halfSeries _ _).sub continuous_const).pow 2).comp
      (continuous_const.mul continuous_id))
  rw [tailMass_fold (f := fun x => halfSeries v N x - d) ((continuous_halfSeries v N).sub continuous_const)]
  calc
    _ = ∫ x in (0 : ℝ)..(Real.pi * t / 2), 2 * (o x)^2 + 2 * e (2*x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [halfSeries_split v N, oddWave_antisymm, halfSeries_even_reflect, o, e]
      ring
    _ = _ := by
      have hh := intervalIntegral.smul_integral_comp_mul_left e (2 : ℝ)
        (a := 0) (b := Real.pi*t/2)
      rw [smul_eq_mul, mul_zero, show 2 * (Real.pi*t/2) = Real.pi*t by ring] at hh
      rw [intervalIntegral.integral_add (ho.intervalIntegrable _ _) (he.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hh]
end SteklovOdd

namespace SteklovOdd
noncomputable def tailShift (v : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  intervalShift (evenPart v N) N 0 (Real.pi * t)
theorem halfSeries_tail_deficit (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    tailMass t (fun x => halfSeries v N x - tailShift v N t) +
      (2 * oddCosRecip t - t) * halfCost (evenPart v N) N ≤ oddCosRecip t * halfCost v N := by
  have hp := mul_pos Real.pi_pos ht.1
  have hb : Real.pi * t ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le ht.2.le
  have he := halfSeries_interval (evenPart v N) N le_rfl hp hb
  rw [sub_zero, mul_comm Real.pi t, mul_div_cancel_right₀ _ Real.pi_pos.ne',
    mul_comm t Real.pi] at he
  rw [halfSeries_tail_identity, halfCost_split v N, tailShift]
  linarith only [he, oddWave_tail (oddPart v N) N ht]
theorem halfSeries_tail (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    tailMass t (fun x => halfSeries v N x - tailShift v N t) ≤ oddCosRecip t * halfCost v N := by
  have hp : 0 < 2 * oddCosRecip t - t := by linarith only [lt_oddCosRecip ht, ht.1]
  exact (le_add_of_nonneg_right (mul_nonneg hp.le
    (halfCost_nonneg (evenPart v N) N))).trans (halfSeries_tail_deficit v N ht)
end SteklovOdd

namespace SteklovOdd
open Set
theorem halfEstimate_tails {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HalfEstimate (tailWeight t) t := by
  intro v N
  refine ⟨tailShift v N t, ?_⟩
  rw [tailWeight_mass ht (f := fun x => halfSeries v N x - tailShift v N t)
    ((continuous_halfSeries v N).sub continuous_const)]
  exact halfSeries_tail v N ht
end SteklovOdd

namespace SteklovOdd
open Set
noncomputable def tailMean (v : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  halfMean (tailWeight t) (halfSeries v N) t
noncomputable def cutoffCenter (v : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (halfSeries v N (Real.pi*t/2) + halfSeries v N (Real.pi - Real.pi*t/2)) / 2
def TailBalance (v : ℕ → ℝ) (N : ℕ) (t : ℝ) : Prop :=
  (cutoffCenter v N t - tailMean v N t)^2 * (Real.pi*t) ≤
    (2 * oddCosRecip t - t) * halfCost (evenPart v N) N
theorem halfSeries_tail_shift (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (d : ℝ) :
    tailMass t (fun x => halfSeries v N x - d) =
      tailMass t (fun x => halfSeries v N x - tailMean v N t) +
        (d - tailMean v N t)^2 * (Real.pi*t) := by
  have hw := tailWeight_valid ht
  have hf := continuous_halfSeries v N
  have h : tailMean v N t * (Real.pi * t) =
      ∫ x in (0 : ℝ)..Real.pi, tailWeight t x * halfSeries v N x :=
    div_mul_cancel₀ _ (mul_pos Real.pi_pos ht.1).ne'
  rw [← tailWeight_mass ht (f := fun x => halfSeries v N x - d) (hf.sub continuous_const),
    ← tailWeight_mass ht (f := fun x => halfSeries v N x - tailMean v N t)
      (hf.sub continuous_const), hw.center_formula hf, hw.center_formula hf, ← h]
  ring
theorem balanced_tail_bound (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hb : TailBalance v N t) :
    tailMass t (fun x => halfSeries v N x - cutoffCenter v N t) ≤ oddCosRecip t * halfCost v N := by
  have hs := halfSeries_tail_deficit v N ht
  rw [halfSeries_tail_shift v N ht] at hs ⊢
  apply le_trans _ hs
  exact add_le_add (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (mul_pos Real.pi_pos ht.1).le)) hb
theorem balanced_excess (v : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hanti : AntitoneOn (halfSeries v N) (Icc (0 : ℝ) Real.pi))
    (hb : TailBalance v N t) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N := by
  let f (x : ℝ) := halfSeries v N x - cutoffCenter v N t
  have hf : Continuous f := (continuous_halfSeries v N).sub continuous_const
  have hu : AntitoneOn f (Icc (0 : ℝ) Real.pi) := fun _ hx _ hy h =>
    sub_le_sub (hanti hx hy h) le_rfl
  have he : f (Real.pi*t/2) = -f (Real.pi - Real.pi*t/2) := by
    unfold f cutoffCenter
    ring
  refine ⟨cutoffCenter v N t, (f (Real.pi*t/2))^2, sq_nonneg _, ?_⟩
  have h := (excessCost_eq_tailMass hf ht hu he).le.trans (balanced_tail_bound v N ht hb)
  simpa only [excessCost, f, sub_zero] using h
end SteklovOdd

namespace SteklovOdd
open Set
def UnresolvedTrace (t : ℝ) (v : ℕ → ℝ) (N : ℕ) : Prop :=
  oddCosRecip t * halfCost v N < halfNormSq v N ∧
  oddCosRecip t * halfCost v N < halfEnvelope v N ^ 2 * (Real.pi * t) ∧
  ¬ OrderedOdd v N ∧
  ¬ (N = 2 ∧ t ≤ 1 / 2 ∧ 4 * |v 1| ≤ |v 0|) ∧
  ¬ (AntitoneOn (halfSeries v N) (Icc (0 : ℝ) Real.pi) ∧ TailBalance v N t)
theorem excess_of_screened {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (h : ¬ UnresolvedTrace t v N) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N := by
  rcases le_or_gt (halfNormSq v N) (oddCosRecip t * halfCost v N) with h₀ | h₀
  · exact ⟨0, 0, le_rfl, (excess_zero v N t).le.trans h₀⟩
  rcases le_or_gt (halfEnvelope v N ^ 2 * (Real.pi * t))
      (oddCosRecip t * halfCost v N) with h₁ | h₁
  · exact ⟨0, _, sq_nonneg _, (excess_envelope v N t).le.trans h₁⟩
  by_cases ho : OrderedOdd v N
  · exact orderedOdd_excess v N ht ho
  by_cases hp : N = 2 ∧ t ≤ 1 / 2 ∧ 4 * |v 1| ≤ |v 0|
  · rw [hp.1]
    exact pairSeries_excess v ht hp.2.1 hp.2.2
  by_cases hb : AntitoneOn (halfSeries v N) (Icc (0 : ℝ) Real.pi) ∧ TailBalance v N t
  · exact balanced_excess v N ht hb.1 hb.2
  exact False.elim (h ⟨h₀, h₁, ho, hp, hb⟩)
end SteklovOdd

namespace SteklovOdd
open Filter
noncomputable def finiteRatVec (N : ℕ) (u : Fin N → ℚ) (i : ℕ) : ℝ :=
  if h : i < N then (u ⟨i, h⟩ : ℝ) else 0
theorem finiteRatVec_limit (N : ℕ) (v : ℕ → ℝ) :
    ∃ a : ℕ → Fin N → ℚ, (∀ n i, a n i ≠ 0) ∧ Tendsto (fun n => finiteRatVec N (a n)) atTop
      (nhds (fun i => if i < N then v i else 0)) := by
  have hden (n : ℕ) : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos
  have happrox (n : ℕ) (i : Fin N) :
      ∃ q : ℚ, q ≠ 0 ∧ v i.val < (q : ℝ) ∧ (q : ℝ) < v i.val + 1 / ((n : ℝ) + 1) := by
    obtain ⟨q, hq, hu⟩ := exists_rat_btwn
      (lt_add_of_pos_right (v i.val) (div_pos one_pos (hden n)))
    by_cases hz : q = 0
    · obtain ⟨r, hr, hq'⟩ := exists_rat_btwn hq
      have hn : r ≠ 0 := by
        intro he
        rw [he, hz] at hq'
        exact (lt_irrefl _) hq'
      exact ⟨r, hn, hr, hq'.trans hu⟩
    exact ⟨q, hz, hq, hu⟩
  let a (n : ℕ) (i : Fin N) := Classical.choose (happrox n i)
  have ha (n : ℕ) (i : Fin N) :
      v i.val < (a n i : ℝ) ∧ (a n i : ℝ) < v i.val + 1 / ((n : ℝ) + 1) :=
    (Classical.choose_spec (happrox n i)).2
  refine ⟨a, fun n i => (Classical.choose_spec (happrox n i)).1, tendsto_pi_nhds.mpr ?_⟩
  intro i
  by_cases hi : i < N
  · simp only [finiteRatVec, dif_pos hi, if_pos hi]
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb
      exact Eventually.of_forall fun n => hb.trans (ha n ⟨i, hi⟩).1
    · intro b hb
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (b - v i))
      filter_upwards [eventually_gt_atTop M] with n hn
      have hmn : 1 / (b - v i) < (n : ℝ) + 1 :=
        (hM.trans (Nat.cast_lt.mpr hn)).trans (lt_add_of_pos_right _ one_pos)
      have hd : 1 / ((n : ℝ) + 1) < b - v i := by
        rw [div_lt_iff₀ (hden n), mul_comm]
        exact (div_lt_iff₀ (sub_pos.mpr hb)).mp hmn
      refine (ha n ⟨i, hi⟩).2.trans ?_
      change v i + 1 / ((n : ℝ) + 1) < b
      linarith only [hd]
  · simp only [finiteRatVec, dif_neg hi, if_neg hi]
    exact tendsto_const_nhds
theorem halfSeries_truncate (N : ℕ) (v : ℕ → ℝ) :
    halfSeries (fun i => if i < N then v i else 0) N = halfSeries v N := by
  funext x
  unfold halfSeries
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [if_pos (Finset.mem_range.mp hi)]
theorem halfCost_truncate (N : ℕ) (v : ℕ → ℝ) :
    halfCost (fun i => if i < N then v i else 0) N = halfCost v N := by
  unfold halfCost
  refine congrArg (fun z : ℝ => Real.pi / 2 * z) (Finset.sum_congr rfl ?_)
  intro i hi
  simp only [if_pos (Finset.mem_range.mp hi)]
end SteklovOdd

namespace SteklovOdd
open Set
def CountableExcessBound : Prop :=
  ∀ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ N : ℕ, 2 ≤ N → ∀ u : Fin N → ℚ,
    finiteRatVec N u 0 = 1 → UnresolvedTrace r (finiteRatVec N u) N →
    ∀ ε : ℚ, 0 < ε → ∃ d q : ℚ, 0 ≤ q ∧
      excessCost (halfSeries (finiteRatVec N u) N) r d q ≤
        oddCosRecip r * halfCost (finiteRatVec N u) N + ε
noncomputable def centerMass (w : ℝ → ℝ) (t : ℝ) (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  halfMass w (fun x => halfSeries v N x - halfMean w (halfSeries v N) t)
variable {w : ℝ → ℝ} {t : ℝ} {r : ℚ} {N : ℕ}
theorem CountableExcessBound.unit (h : CountableExcessBound)
    (ht : 0 < t) (hw : HalfWeight w t) (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) (htr : t ≤ r)
    (hn : 2 ≤ N) (u : Fin N → ℚ) (hu : finiteRatVec N u 0 = 1) :
    centerMass w t N (finiteRatVec N u) ≤ oddCosRecip r * halfCost (finiteRatVec N u) N := by
  let v := finiteRatVec N u
  have hf := continuous_halfSeries v N
  by_cases hs : UnresolvedTrace r v N
  · apply le_of_not_gt
    intro hg
    obtain ⟨ε, hε, hε'⟩ := exists_rat_btwn (sub_pos.mpr hg)
    obtain ⟨d, q, hq, he⟩ := h r hr N hn u hu hs ε (Rat.cast_pos.mp hε)
    have hl : centerMass w t N (finiteRatVec N u) ≤
        oddCosRecip r * halfCost (finiteRatVec N u) N + ε :=
      (hw.center_le_excess ht hf htr d (Rat.cast_nonneg.mpr hq)).trans he
    linarith only [hl, hε']
  obtain ⟨d, q, hq, he⟩ := excess_of_screened hr v N hs
  exact (hw.center_le_excess ht hf htr d hq).trans he
theorem CountableExcessBound.rational (h : CountableExcessBound)
    (ht : 0 < t) (hw : HalfWeight w t) (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) (htr : t ≤ r)
    (hn : 2 ≤ N) (u : Fin N → ℚ) (hu : ∀ i, u i ≠ 0) :
    centerMass w t N (finiteRatVec N u) ≤ oddCosRecip r * halfCost (finiteRatVec N u) N := by
  let j : Fin N := ⟨0, by omega⟩
  let a := u j
  let z : Fin N → ℚ := fun i => u i / a
  have ha : a ≠ 0 := hu j
  have hz : finiteRatVec N z 0 = 1 := by
    rw [finiteRatVec, dif_pos (show 0 < N by omega)]
    change ((a / a : ℚ) : ℝ) = 1
    rw [div_self ha, Rat.cast_one]
  have hv : finiteRatVec N u = fun i => (a : ℝ) * finiteRatVec N z i := by
    funext i
    by_cases hi : i < N
    · simp only [finiteRatVec, dif_pos hi, z, Rat.cast_div]
      rw [mul_div_cancel₀ _ (Rat.cast_ne_zero.mpr ha)]
    simp only [finiteRatVec, dif_neg hi, mul_zero]
  have hb := h.unit ht hw hr htr hn z hz
  rw [hv, centerMass, halfCenter_scale, halfCost_scale, mul_left_comm (oddCosRecip r)]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def sectorWeight (Γ : Set ℝ) (a b x : ℝ) : ℝ :=
  diskDensity Γ (a + (b - a) / Real.pi * x)
theorem mirror_twice {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ x in -Real.pi..Real.pi, f (mirrorArg a b x)) =
      2 * ∫ x in (0 : ℝ)..Real.pi, f (a + (b - a) / Real.pi * x) := by
  have hc := div_pos (sub_pos.mpr hab) Real.pi_pos
  rw [integral_mirrorArg hab f hf, intervalIntegral.integral_comp_add_mul f hc.ne' a,
    mul_zero, add_zero, div_mul_cancel₀ _ Real.pi_pos.ne', add_comm a (b - a),
    sub_add_cancel, inv_div, smul_eq_mul, ← mul_assoc, ← mul_div_assoc]
theorem sectorWeight_half {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b t : ℝ} (hab : a < b)
    (hw : (∫ x in -Real.pi..Real.pi, diskDensity Γ (mirrorArg a b x)) =
      2 * Real.pi * t) : HalfWeight (sectorWeight Γ a b) t := by
  constructor
  · have hi := ((diskDensity_integrable hm a b).comp_add_left a).comp_mul_left
      (c := (b - a) / Real.pi)
    have he : (b - a) / ((b - a) / Real.pi) = Real.pi := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne']
    rw [sub_self, zero_div, he] at hi
    exact hi
  · exact fun _ _ => diskDensity_range _ _
  · rw [mirror_twice hab _ (diskDensity_integrable hm)] at hw
    unfold sectorWeight
    linarith only [hw]
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem mirror_of_halfEstimate {Γ : Set ℝ} (hm : MeasurableSet Γ) (p : TrigPoly)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hw : (∫ y in -Real.pi..Real.pi, diskDensity Γ (mirrorArg a b y)) =
      2 * Real.pi * t)
    (hz : (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * trigEval p (mirrorArg a b y)) = 0)
    (hest : HalfEstimate (sectorWeight Γ a b) t) :
    (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * (trigEval p (mirrorArg a b y)) ^ 2) ≤
      oddCosRecip t * (2 * ∫ x in a..b, angularEnergy p x) := by
  have hc := (analyticOnNhd_trigEval p).continuous
  have hz' := mirror_twice hab (fun x => diskDensity Γ x * trigEval p x)
    (diskDensity_mul_integrable hm hc)
  have he := mirror_twice hab (fun x => diskDensity Γ x * (trigEval p x)^2)
    (diskDensity_mul_integrable hm (hc.pow 2))
  have hz₀ := (mul_eq_zero.mp (hz'.symm.trans hz)).resolve_left two_ne_zero
  have h := halfTrace_bound ht (sectorWeight_half hm hab hw) hest p hab hz₀
  refine he.le.trans ?_
  rw [mul_left_comm (oddCosRecip t)]
  exact mul_le_mul_of_nonneg_left h zero_lt_two.le
theorem mirrorInequality_of_halfEstimate {Γ : Set ℝ} (hm : MeasurableSet Γ)
    (h : ∀ a b t : ℝ, a < b → b < a + 2 * Real.pi → t ∈ Ioo (0 : ℝ) 1 →
      HalfWeight (sectorWeight Γ a b) t → HalfEstimate (sectorWeight Γ a b) t) :
    MirrorInequality Γ := by
  intro p a b t hab hlen ht hw hz
  have hwt := sectorWeight_half hm hab hw
  apply mirror_of_halfEstimate hm p hab ht hw hz
  rcases ht.2.lt_or_eq with hlt | ht1
  · exact h a b t hab hlen ⟨ht.1, hlt⟩ hwt
  · subst t
    exact halfEstimate_full hwt
end SteklovOdd

namespace SteklovOdd
open Set Filter
theorem continuous_halfCost (N : ℕ) : Continuous (fun v : ℕ → ℝ => halfCost v N) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).pow 2))
theorem CountableExcessBound.real (h : CountableExcessBound)
    {w : ℝ → ℝ} {t : ℝ} {r : ℚ} {N : ℕ}
    (ht : 0 < t) (hw : HalfWeight w t) (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) (htr : t ≤ r)
    (hn : 2 ≤ N) (v : ℕ → ℝ) :
    centerMass w t N v ≤ oddCosRecip r * halfCost v N := by
  obtain ⟨a, ha, hl⟩ := finiteRatVec_limit N v
  let z := fun i => if i < N then v i else 0
  have hc : Continuous (centerMass w t N) := continuous_halfCenter hw N
  have hd : Continuous (fun y : ℕ → ℝ => oddCosRecip r * halfCost y N) :=
    continuous_const.mul (continuous_halfCost N)
  have he : centerMass w t N z ≤ oddCosRecip r * halfCost z N := by
    apply le_of_tendsto_of_tendsto ((hc.tendsto z).comp hl) ((hd.tendsto z).comp hl)
    exact Eventually.of_forall fun n => h.rational ht hw hr htr hn (a n) (ha n)
  simpa only [centerMass, z, halfSeries_truncate, halfCost_truncate] using he
end SteklovOdd

namespace SteklovOdd
noncomputable def excessSlope (v : ℕ → ℝ) (N : ℕ) (d : ℝ) : ℝ :=
  2 * (halfEnvelope v N + |d|) *
    (∑ i ∈ Finset.range N, |v i| * ((i + 1 : ℕ) : ℝ))
theorem excessSlope_nonneg (v : ℕ → ℝ) (N : ℕ) (d : ℝ) : 0 ≤ excessSlope v N d := by
  unfold excessSlope halfEnvelope
  exact mul_nonneg (mul_nonneg zero_le_two
    (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
private theorem halfSeries_change (v : ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    |halfSeries v N x - halfSeries v N y| ≤
      (∑ i ∈ Finset.range N, |v i| * ((i + 1 : ℕ) : ℝ)) * |x - y| := by
  unfold halfSeries
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  let n : ℝ := ((i + 1 : ℕ) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rw [← mul_sub, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (Real.abs_cos_sub_cos_le (n * x) (n * y)).trans_eq
    (by rw [← mul_sub, abs_mul, abs_of_nonneg hn])
private theorem halfSeries_sq_change (v : ℕ → ℝ) (N : ℕ) (d x y : ℝ) :
    |(halfSeries v N x - d) ^ 2 - (halfSeries v N y - d) ^ 2| ≤
      excessSlope v N d * |x - y| := by
  have hc (z : ℝ) : |halfSeries v N z - d| ≤ halfEnvelope v N + |d| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (halfSeries_bound v N z) (abs_neg d).le)
  have hs : |(halfSeries v N x - d) + (halfSeries v N y - d)| ≤
      2 * (halfEnvelope v N + |d|) := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hc x) (hc y))
  have he : (halfSeries v N x - d) ^ 2 - (halfSeries v N y - d) ^ 2 =
      ((halfSeries v N x - d) + (halfSeries v N y - d)) *
        (halfSeries v N x - halfSeries v N y) := by ring
  rw [he, abs_mul, excessSlope, mul_assoc]
  exact mul_le_mul hs (halfSeries_change v N x y) (abs_nonneg _) ((abs_nonneg _).trans hs)
theorem excessSlope_bound (v : ℕ → ℝ) (N : ℕ) (d q x y : ℝ) :
    max ((halfSeries v N x - d) ^ 2 - q) 0 ≤
      max ((halfSeries v N y - d) ^ 2 - q) 0 + excessSlope v N d * |x - y| := by
  apply max_le
  · have h := (le_abs_self _).trans (halfSeries_sq_change v N d x y)
    linarith only [h, le_max_left ((halfSeries v N y - d) ^ 2 - q) 0]
  · exact add_nonneg (le_max_right _ _) (mul_nonneg (excessSlope_nonneg v N d) (abs_nonneg _))
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def upperSum (f : ℝ → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  let h := Real.pi / (n : ℝ)
  ∑ i ∈ Finset.range n, h * (f ((i : ℝ) * h) + L * h)
theorem upperSum_bounds {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f) (hl : 0 ≤ L)
    (hs : ∀ x y, f x ≤ f y + L * |x-y|) {n : ℕ} (hn : 0 < n) :
    (∫ x in (0 : ℝ)..Real.pi, f x) ≤ upperSum f L n ∧
      upperSum f L n ≤ (∫ x in (0 : ℝ)..Real.pi, f x) + 2 * Real.pi * L * (Real.pi / n) := by
  let h := Real.pi / (n : ℝ)
  let a := fun i : ℕ => (i : ℝ) * h
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 ≤ h := (div_pos Real.pi_pos hp).le
  have ha (i : ℕ) : a (i+1) = a i + h := by simp [a, add_mul]
  have hw (i : ℕ) : a i ≤ a (i+1) := by rw [ha]; exact le_add_of_nonneg_right hh
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ x in (0 : ℝ)..Real.pi, g x) =
        ∑ i ∈ Finset.range n, ∫ x in a i..a (i+1), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := a)
      (fun i _ => hg.intervalIntegrable _ _)]
    simp only [a, h, Nat.cast_zero, zero_mul, mul_div_cancel₀ _ hp.ne']
  have hc (i : ℕ) :
      h * (f (a i) + L*h) = ∫ _ in a i..a (i+1), f (a i) + L*h := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ha, add_sub_cancel_left]
  have hx (i : ℕ) {x : ℝ} (hxi : x ∈ Icc (a i) (a (i+1))) : L * |x-a i| ≤ L*h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxi.1)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hxi.2, ha i]) hl
  constructor
  · rw [hi f hf]
    refine Finset.sum_le_sum ?_
    intro i _
    change (∫ x in a i..a (i+1), f x) ≤ h * (f (a i) + L*h)
    rw [hc]
    refine intervalIntegral.integral_mono_on (hw i) (hf.intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro x hxi
    exact (hs x (a i)).trans (add_le_add le_rfl (hx i hxi))
  · have hg : Continuous (fun x => f x + 2 * L * h) := hf.add continuous_const
    have he : (∫ x in (0 : ℝ)..Real.pi, f x + 2 * L * h) =
        (∫ x in (0 : ℝ)..Real.pi, f x) + 2 * Real.pi * L * (Real.pi / n) := by
      rw [intervalIntegral.integral_add (f := f) (g := fun _ => 2 * L * h)
        (hf.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      unfold h
      ring
    rw [← he, hi _ hg]
    refine Finset.sum_le_sum ?_
    intro i _
    change h * (f (a i) + L*h) ≤ ∫ x in a i..a (i+1), f x + 2 * L * h
    rw [hc]
    refine intervalIntegral.integral_mono_on (hw i) intervalIntegrable_const
      (hg.intervalIntegrable _ _) ?_
    intro x hxi
    have hu := hs (a i) x
    rw [abs_sub_comm] at hu
    change f (a i) + L*h ≤ f x + 2 * L * h
    linarith only [hu, hx i hxi]
end SteklovOdd

namespace SteklovOdd
noncomputable def sampledExcess (v : ℕ → ℝ) (N : ℕ) (t d q : ℝ) (n : ℕ) : ℝ :=
  q * (Real.pi * t) + upperSum (fun x => max ((halfSeries v N x - d)^2 - q) 0)
    (excessSlope v N d) n
theorem sampledExcess_bounds (v : ℕ → ℝ) (N : ℕ) (t d q : ℝ) {n : ℕ} (hn : 0 < n) :
    excessCost (halfSeries v N) t d q ≤ sampledExcess v N t d q n ∧
      sampledExcess v N t d q n ≤ excessCost (halfSeries v N) t d q +
        2 * Real.pi * excessSlope v N d * (Real.pi / n) := by
  have hf : Continuous (fun x => max ((halfSeries v N x - d)^2 - q) 0) :=
    ((((continuous_halfSeries v N).sub continuous_const).pow 2).sub continuous_const).max
      continuous_const
  obtain ⟨hl, hu⟩ := upperSum_bounds hf (excessSlope_nonneg v N d)
    (excessSlope_bound v N d q) hn
  unfold sampledExcess excessCost
  rw [add_assoc (q * (Real.pi * t)) _ (2 * Real.pi * excessSlope v N d * (Real.pi / n))]
  exact ⟨add_le_add le_rfl hl, add_le_add le_rfl hu⟩
theorem exists_sampledExcess (v : ℕ → ℝ) (N : ℕ) (t d q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ sampledExcess v N t d q n < excessCost (halfSeries v N) t d q + δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2 * Real.pi * excessSlope v N d * Real.pi / δ))
  obtain ⟨hp, he⟩ := max_lt_iff.mp hn
  have h : 0 < n := Nat.cast_pos.mp hp
  refine ⟨n, h, (sampledExcess_bounds v N t d q h).2.trans_lt (add_lt_add_of_le_of_lt le_rfl ?_)⟩
  rw [← mul_div_assoc, div_lt_iff₀ hp, mul_comm δ]
  exact (div_lt_iff₀ hδ).mp he
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
theorem continuous_excessCost {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    Continuous (fun z : ℝ × ℝ => excessCost f t z.1 z.2) := by
  let g (z : ℝ × ℝ) (x : ℝ) := max ((f x - z.1) ^ 2 - z.2) 0
  have hg : Continuous (Function.uncurry g) := by
    change Continuous (fun y : (ℝ × ℝ) × ℝ => max ((f y.2 - y.1.1) ^ 2 - y.1.2) 0)
    exact ((((hf.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).pow 2).sub
      (continuous_snd.comp continuous_fst)).max continuous_const
  have hi : Continuous (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..Real.pi, g z x) := by
    have hc := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Icc (0 : ℝ) Real.pi) (f := g) hg isCompact_Icc
    simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
      using hc
  have hlin : Continuous (fun z : ℝ × ℝ => z.2 * (Real.pi * t)) :=
    continuous_snd.mul continuous_const
  exact hlin.add hi
theorem excess_approx (v : ℕ → ℝ) (N : ℕ) {r d q : ℝ} (hq : 0 ≤ q)
    (he : excessCost (halfSeries v N) r d q ≤ oddCosRecip r * halfCost v N)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ d' q' : ℚ, 0 ≤ q' ∧ excessCost (halfSeries v N) r d' q' ≤
      oddCosRecip r * halfCost v N + ε := by
  have hc : ContinuousAt (fun z : ℝ × ℝ => excessCost (halfSeries v N) r z.1 z.2) (d, q) :=
    (continuous_excessCost (continuous_halfSeries v N) r).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (ε : ℝ) (Rat.cast_pos.mpr hε)
  obtain ⟨d', hd₁, hd₂⟩ := exists_rat_btwn (lt_add_of_pos_right d hδ)
  obtain ⟨q', hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right q hδ)
  have hx : dist ((d' : ℝ), (q' : ℝ)) (d, q) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · change dist (d' : ℝ) d < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hd₁.le)]
      linarith only [hd₂]
    · change dist (q' : ℝ) q < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq₁.le)]
      linarith only [hq₂]
  have hh := hd hx
  rw [Real.dist_eq] at hh
  change |excessCost (halfSeries v N) r d' q' - excessCost (halfSeries v N) r d q| < (ε : ℝ) at hh
  refine ⟨d', q', Rat.cast_nonneg.mp (hq.trans hq₁.le), ?_⟩
  linarith only [he, (abs_lt.mp hh).2]
end SteklovOdd

namespace SteklovOdd
open Filter
private theorem rational_ratio_of_vector {M : ℕ} {t b : ℝ} (v : Fin M → ℝ)
    (hv : b < matrixRatio t v) :
    ∃ u : Fin M → ℚ, b < matrixRatio t (fun i => (u i : ℝ)) := by
  by_cases he : matrixEnergy v = 0
  · rw [matrixRatio, he, div_zero] at hv
    refine ⟨fun _ => 0, ?_⟩
    simpa [matrixRatio, matrixEnergy] using hv
  let w (i : ℕ) := if hi : i < M then v ⟨i, hi⟩ else 0
  obtain ⟨a, _, ha⟩ := finiteRatVec_limit M w
  have hl : Tendsto (fun n (i : Fin M) => (a n i : ℝ)) atTop (nhds v) := by
    refine tendsto_pi_nhds.mpr ?_
    intro i
    simpa only [finiteRatVec, w, dif_pos i.isLt, if_pos i.isLt] using
      (tendsto_pi_nhds.mp ha i.val)
  have hc : Continuous (fun z : Fin M → ℝ => matrixMass t z) := by
    unfold matrixMass
    refine continuous_finsetSum _ ?_
    intro i _
    refine continuous_finsetSum _ ?_
    intro j _
    exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  have hd : Continuous (fun z : Fin M → ℝ => matrixEnergy z) := by
    unfold matrixEnergy
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).pow 2))
  have hr : Tendsto (fun n => matrixRatio t (fun i => (a n i : ℝ))) atTop
      (nhds (matrixRatio t v)) :=
    ((hc.tendsto v).comp hl).div ((hd.tendsto v).comp hl) he
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hr).1 b hv).exists
  exact ⟨a n, hn⟩
theorem exists_rational_ratio {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {b : ℝ}
    (hb : b < oddCosRecip t) :
    ∃ (M : ℕ) (u : Fin M → ℚ), b < matrixRatio t (fun i => (u i : ℝ)) := by
  obtain ⟨M, hM⟩ := ((tendsto_order.mp (tendsto_bandProfile ht)).1 b hb).exists
  change b < bandProfile M t at hM
  rw [bandProfile_eq_matrixProfile M ht, matrixProfile] at hM
  have hne : (Set.range (matrixRatio (N := M) t)).Nonempty :=
    ⟨matrixRatio t (fun _ : Fin M => 0), fun _ => 0, rfl⟩
  obtain ⟨q, ⟨v, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hM
  exact ⟨M, rational_ratio_of_vector v hv⟩
end SteklovOdd

namespace SteklovOdd
open Set
def FiniteExcessBound : Prop :=
  ∀ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ N : ℕ, 2 ≤ N → ∀ u : Fin N → ℚ,
    finiteRatVec N u 0 = 1 → ∀ ε : ℚ, 0 < ε →
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess (finiteRatVec N u) N r d q n <
        matrixRatio r (fun i => (b i : ℝ)) * halfCost (finiteRatVec N u) N + ε
theorem exists_matrix_budget {t E δ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (he : 0 ≤ E)
    (hd : 0 < δ) :
    ∃ (M : ℕ) (b : Fin M → ℚ), 0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      oddCosRecip t * E < matrixRatio t (fun i => (b i : ℝ)) * E + δ := by
  have hp := add_pos_of_nonneg_of_pos he one_pos
  obtain ⟨M, b, hb⟩ := exists_rational_ratio ht
    (max_lt (oddCosRecip_bounds ht).1 (sub_lt_self _ (div_pos hd hp)))
  let z := fun i => (b i : ℝ)
  obtain ⟨hz, hq⟩ := max_lt_iff.mp hb
  have hE : 0 ≤ matrixEnergy z :=
    mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one)
        (sq_nonneg _))
  refine ⟨M, b, hE.lt_of_ne ?_, ?_⟩
  · intro hn
    change 0 < matrixRatio t z at hz
    rw [matrixRatio, ← hn, div_zero] at hz
    exact (lt_irrefl _) hz
  · have hs : oddCosRecip t - matrixRatio t z < δ / (E+1) := by
      exact sub_lt_comm.mp hq
    have hu := (lt_div_iff₀ hp).mp hs
    have hl := (matrixRatio_le_matrixProfile ht z).trans (matrixProfile_le_recip M ht)
    change oddCosRecip t * E < matrixRatio t z * E + δ
    linarith only [hu, hl]
theorem exists_finite_excess {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (h : ∀ η : ℚ, 0 < η → ∃ d q : ℚ, 0 ≤ q ∧
      excessCost (halfSeries v N) r d q ≤ oddCosRecip r * halfCost v N + η)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess v N r d q n <
        matrixRatio r (fun i => (b i : ℝ)) * halfCost v N + ε := by
  have hp : 0 < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hd : 0 < (ε : ℝ)/3 := by linarith only [hp]
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hd
  obtain ⟨d, q, hq, he⟩ := h η (Rat.cast_pos.mp hη)
  obtain ⟨n, hpos, hs⟩ := exists_sampledExcess v N r d q hd
  obtain ⟨M, b, hb, hm⟩ := exists_matrix_budget hr (halfCost_nonneg v N) hd
  refine ⟨d, q, n, M, b, hq, hpos, hb, ?_⟩
  linarith only [he, hs, hm, hη']
end SteklovOdd

namespace SteklovOdd
open MeasureTheory
private theorem split_square_le (x y : ℝ) {s : ℝ} (hs : 0 < s) :
    (x + y) ^ 2 ≤ (1 + s) * x ^ 2 + (1 + 1 / s) * y ^ 2 := by
  have he : s * (1 + 1 / s) = s + 1 := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add s, ← mul_assoc s (1 + 1 / s), he]
  linarith only [sq_nonneg (s * x - y)]
private theorem split_excess_pointwise (x y d e q r : ℝ) {s : ℝ} (hs : 0 < s) :
    max ((x + y - (d + e)) ^ 2 - ((1 + s) * q + (1 + 1 / s) * r)) 0 ≤
      (1 + s) * max ((x - d) ^ 2 - q) 0 + (1 + 1 / s) * max ((y - e) ^ 2 - r) 0 := by
  have ha := (add_pos one_pos hs).le
  have hb := (add_pos one_pos (one_div_pos.mpr hs)).le
  apply max_le
  · rw [show x + y - (d + e) = (x - d) + (y - e) by ring]
    refine (sub_le_sub (split_square_le (x - d) (y - e) hs) le_rfl).trans ?_
    calc
      _ = (1 + s) * ((x - d) ^ 2 - q) + (1 + 1 / s) * ((y - e) ^ 2 - r) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ 0) hb)
  · exact add_nonneg (mul_nonneg ha (le_max_right _ 0)) (mul_nonneg hb (le_max_right _ 0))
theorem excessCost_add_le_pair {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t d e q r : ℝ) {s : ℝ} (hs : 0 < s) :
    excessCost (fun x => f x + g x) t (d + e) ((1 + s) * q + (1 + 1 / s) * r) ≤
      (1 + s) * excessCost f t d q + (1 + 1 / s) * excessCost g t e r := by
  let F (x : ℝ) := max ((f x - d) ^ 2 - q) 0
  let G (x : ℝ) := max ((g x - e) ^ 2 - r) 0
  let H (x : ℝ) := max ((f x + g x - (d + e)) ^ 2 - ((1 + s) * q + (1 + 1 / s) * r)) 0
  have hF : Continuous F :=
    (((hf.sub continuous_const).pow 2).sub continuous_const).max continuous_const
  have hG : Continuous G :=
    (((hg.sub continuous_const).pow 2).sub continuous_const).max continuous_const
  have hH : Continuous H :=
    ((((hf.add hg).sub continuous_const).pow 2).sub continuous_const).max continuous_const
  have hi := (hF.intervalIntegrable 0 Real.pi (μ := volume)).const_mul (1 + s)
  have hj := (hG.intervalIntegrable 0 Real.pi (μ := volume)).const_mul (1 + 1 / s)
  have he : (∫ x in (0 : ℝ)..Real.pi, H x) ≤
      (1 + s) * (∫ x in (0 : ℝ)..Real.pi, F x) +
      (1 + 1 / s) * (∫ x in (0 : ℝ)..Real.pi, G x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi hj]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (hH.intervalIntegrable _ _) (hi.add hj) ?_
    intro x _
    exact split_excess_pointwise (f x) (g x) d e q r hs
  unfold H F G at he
  unfold excessCost
  linarith only [he]
theorem excessCost_add_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t d q : ℝ) {s : ℝ} (hs : 0 < s) :
    excessCost (fun x => f x + g x) t d ((1 + s) * q) ≤
      (1 + s) * excessCost f t d q + (1 + 1 / s) * (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) := by
  have he : excessCost g t 0 0 = ∫ x in (0 : ℝ)..Real.pi, g x ^ 2 := by
    simp only [excessCost, sub_zero, max_eq_left (sq_nonneg _), zero_mul, zero_add]
  simpa only [he, mul_zero, add_zero] using excessCost_add_le_pair hf hg t d 0 q 0 hs
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def foldEval (k : ℝ → ℝ) (w : C(ℝ, ℝ)) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (k |x - y| + k |x + y|) * w y
theorem foldEval_unfold {k : ℝ → ℝ} (hk : Continuous k) (w : C(ℝ, ℝ)) (x : ℝ) :
    foldEval k w x = ∫ y in (-1 : ℝ)..1, k |x - y| * w |y| := by
  let f (y : ℝ) := k |x - y| * w |y|
  have hf : Continuous f :=
    (hk.comp (continuous_const.sub continuous_id).abs).mul (w.continuous.comp continuous_abs)
  have he : (∫ y in (0 : ℝ)..1, f (-y)) = ∫ y in (-1 : ℝ)..0, f y := by
    rw [intervalIntegral.integral_comp_neg f, neg_zero]
  have hc : Continuous (fun y => f (-y)) := hf.comp continuous_neg
  change _ = ∫ y in (-1 : ℝ)..1, f y
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ 0) (hf.intervalIntegrable 0 _), ← he,
    ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  simp only [f, sub_neg_eq_add, abs_neg, abs_of_nonneg hy.1, add_mul, add_comm]
private theorem reflection_integral {f : ℝ → ℝ} (hf : Continuous f)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (hl : ∀ y ∈ Icc (-1 : ℝ) (2 * m - 1), 0 ≤ f y)
    (hr : ∀ y ∈ Icc (2 * m - 1) m, 0 ≤ f y + f (2 * m - y)) :
    0 ≤ ∫ y in (-1 : ℝ)..1, f y := by
  have hc : Continuous (fun y => f (2 * m - y)) := hf.comp (continuous_const.sub continuous_id)
  have hp := intervalIntegral.integral_nonneg (μ := volume) (by linarith only [hm.2] : 2 * m - 1 ≤ m)
    (f := fun y => f y + f (2 * m - y)) hr
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left f, show 2 * m - m = m by ring,
    show 2 * m - (2 * m - 1) = 1 by ring,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at hp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ (2 * m - 1)) (hf.intervalIntegrable _ _)]
  exact add_nonneg (intervalIntegral.integral_nonneg (by linarith only [hm.1]) hl) hp
private theorem abs_unit_sub {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) : |x - y| ∈ Icc (0 : ℝ) 2 := by
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩
theorem foldEval_antitone {k : ℝ → ℝ} (hk : Continuous k)
    (hd : AntitoneOn k (Icc (0 : ℝ) 2)) {w : C(ℝ, ℝ)} (hw : Falling w) :
    AntitoneOn (foldEval k w) (Icc (0 : ℝ) 1) := by
  intro x hx z hz hxz
  let m := (x + z) / 2
  have hm : m ∈ Icc (0 : ℝ) 1 :=
    ⟨by unfold m; linarith [hx.1, hz.1], by unfold m; linarith [hx.2, hz.2]⟩
  let g (t y : ℝ) := k |t - y| * w |y|
  have hg (t : ℝ) : Continuous (g t) :=
    (hk.comp (continuous_const.sub continuous_id).abs).mul (w.continuous.comp continuous_abs)
  have hc : Continuous (fun y => g x y - g z y) := (hg x).sub (hg z)
  have hleft (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) m) : k |z - y| ≤ k |x - y| := by
    have hy' : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1, hy.2.trans hm.2⟩
    apply hd (abs_unit_sub hx hy') (abs_unit_sub hz hy')
    have h : 2 * y ≤ x + z := by have := hy.2; unfold m at this; linarith only [this]
    rw [abs_of_nonneg (by linarith only [hxz, h] : 0 ≤ z - y), abs_le]
    constructor <;> linarith only [hxz, h]
  rw [foldEval_unfold hk, foldEval_unfold hk, ← sub_nonneg]
  change 0 ≤ (∫ y in (-1 : ℝ)..1, g x y) - ∫ y in (-1 : ℝ)..1, g z y
  rw [← intervalIntegral.integral_sub ((hg x).intervalIntegrable _ _) ((hg z).intervalIntegrable _ _)]
  apply reflection_integral hc hm
  · intro y hy
    have h : y ≤ m := by linarith only [hm.2, hy.2]
    have ha : |y| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr ⟨hy.1, h.trans hm.2⟩⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hleft y ⟨hy.1, h⟩) (hw.1 _ ha))
  · intro y hy
    have hl : -1 ≤ y := by linarith only [hm.1, hy.1]
    have ha : |y| ≤ 2 * m - y := abs_le.mpr
      ⟨by linarith only [hm.1], by linarith only [hy.2]⟩
    have hb : 2 * m - y ∈ Icc (0 : ℝ) 1 :=
      ⟨(abs_nonneg _).trans ha, by linarith only [hy.1]⟩
    have hw' := hw.2 ⟨abs_nonneg _, ha.trans hb.2⟩ hb ha
    have hp := mul_nonneg (sub_nonneg.mpr (hleft y ⟨hl, hy.2⟩)) (sub_nonneg.mpr hw')
    unfold g
    rw [show x - (2 * m - y) = -(z - y) by unfold m; ring,
        show z - (2 * m - y) = -(x - y) by unfold m; ring,
        abs_neg, abs_neg, abs_of_nonneg hb.1]
    linarith only [hp]
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def featureV (X : C(ℝ, E)) : E →ₗ[ℝ] C(ℝ, ℝ) where
  toFun c := ⟨fun x => inner ℝ c (X x), continuous_const.inner X.continuous⟩
  map_add' c d := by
    apply ContinuousMap.ext
    intro x
    exact inner_add_left c d (X x)
  map_smul' r c := by
    apply ContinuousMap.ext
    intro x
    exact real_inner_smul_left c (X x) r
theorem featureV_apply (X : C(ℝ, E)) (c : E) (x : ℝ) :
    featureV X c x = inner ℝ c (X x) := rfl
theorem isClosed_falling_featureV (X : C(ℝ, E)) :
    IsClosed {c : E | Falling (featureV X c)} := by
  let I := Icc (0 : ℝ) 1
  let P := ⋂ x ∈ I, {c : E | 0 ≤ inner ℝ c (X x)}
  let Q := ⋂ x ∈ I, ⋂ y ∈ I, ⋂ _ : x ≤ y, {c : E | inner ℝ c (X y) ≤ inner ℝ c (X x)}
  have he : {c : E | Falling (featureV X c)} = P ∩ Q := by
    ext c
    simp only [P, Q, I, mem_inter_iff, mem_iInter, mem_ofPred_eq, Falling,
      AntitoneOn, featureV_apply]
  have hc (x : ℝ) : Continuous (fun c : E => inner ℝ c (X x)) :=
    continuous_id.inner continuous_const
  have hp : IsClosed P :=
    isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le continuous_const (hc x)
  have hq : IsClosed Q :=
    isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le (hc y) (hc x)
  rw [he]
  exact hp.inter hq
variable [FiniteDimensional ℝ E]
private theorem inner_feature_integral (X : C(ℝ, E)) (c : E) (w : C(ℝ, ℝ)) :
    inner ℝ c (∫ y in (0 : ℝ)..1, w y • X y) = moment (featureV X c) w := by
  let L : E →L[ℝ] ℝ := ⟨innerₗ E c, continuous_const.inner continuous_id⟩
  have hi : IntegrableOn (fun y => w y • X y) (Ioc (0 : ℝ) 1) volume :=
    (w.continuous.smul X.continuous).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := L.integral_comp_comm hi
  change (∫ y in Ioc (0 : ℝ) 1, inner ℝ c (w y • X y)) =
    inner ℝ c (∫ y in Ioc (0 : ℝ) 1, w y • X y) at h
  rw [moment_apply, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← h]
  simp only [featureV_apply, real_inner_smul_right, mul_comm]
noncomputable def featureT (X : C(ℝ, E)) : C(ℝ, ℝ) →ₗ[ℝ] E where
  toFun w := ∫ y in (0 : ℝ)..1, w y • X y
  map_add' u w := by
    apply ext_inner_left ℝ
    intro c
    rw [inner_add_right, inner_feature_integral, inner_feature_integral,
      inner_feature_integral, map_add]
  map_smul' r w := by
    apply ext_inner_left ℝ
    intro c
    rw [real_inner_smul_right, inner_feature_integral, inner_feature_integral,
      map_smul, smul_eq_mul, RingHom.id_apply]
theorem inner_featureT (X : C(ℝ, E)) (c : E) (w : C(ℝ, ℝ)) :
    inner ℝ c (featureT X w) = moment (featureV X c) w :=
  inner_feature_integral X c w
noncomputable def featureA (X : C(ℝ, E)) : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) :=
  (featureV X).comp (featureT X)
noncomputable def featureH (X : C(ℝ, E)) : E →ₗ[ℝ] E :=
  (featureT X).comp (featureV X)
theorem featureA_apply (X : C(ℝ, E)) (w : C(ℝ, ℝ)) :
    featureA X w = featureV X (featureT X w) := rfl
theorem inner_featureH (X : C(ℝ, E)) (c d : E) :
    inner ℝ c (featureH X d) = moment (featureV X c) (featureV X d) :=
  inner_featureT X c (featureV X d)
theorem featureA_symm (X : C(ℝ, E)) (u w : C(ℝ, ℝ)) :
    moment (featureA X u) w = moment u (featureA X w) := by
  rw [moment_comm u, featureA_apply, featureA_apply, ← inner_featureT,
    ← inner_featureT, real_inner_comm]
theorem featureH_symm (X : C(ℝ, E)) (c d : E) :
    inner ℝ (featureH X c) d = inner ℝ c (featureH X d) := by
  rw [real_inner_comm d, inner_featureH, inner_featureH, moment_comm]
theorem featureH_psd (X : C(ℝ, E)) (c : E) : 0 ≤ inner ℝ c (featureH X c) := by
  rw [inner_featureH, moment_apply]
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => mul_self_nonneg _
theorem featureA_fold (X : C(ℝ, E)) (k : ℝ → ℝ)
    (hk : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      inner ℝ (X x) (X y) = k |x - y| + k |x + y|)
    (w : C(ℝ, ℝ)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    featureA X w x = foldEval k w x := by
  rw [featureA_apply, featureV_apply, real_inner_comm, inner_featureT, moment_apply, foldEval]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  exact congrArg (· * w y) (hk x hx y hy)
end SteklovOdd

namespace SteklovOdd
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private theorem feature_positive_trial (X : C(ℝ, E))
    (hA : ∀ w, Falling w → Falling (featureA X w))
    (hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w →
      ε * (∫ x in (0 : ℝ)..1, w x) ≤ featureA X w 1) :
    ∃ c, Falling (featureV X c) ∧ 0 < inner ℝ c (featureH X c) := by
  obtain ⟨ε, hε, hpos⟩ := hpos
  have h₁ : Falling (1 : C(ℝ, ℝ)) :=
    ⟨fun _ _ => zero_le_one, fun _ _ _ _ _ => le_rfl⟩
  let c := featureT X 1
  let v := featureV X c
  have hv : Falling v := hA 1 h₁
  have h₀ : ε ≤ v 1 := by
    have h := hpos 1 h₁
    change ε * (∫ _x in (0 : ℝ)..1, (1 : ℝ)) ≤ v 1 at h
    simpa using h
  refine ⟨c, hv, ?_⟩
  rw [inner_featureH, moment_apply]
  have hsq : (∫ _x in (0 : ℝ)..1, ε * ε) ≤ ∫ x in (0 : ℝ)..1, v x * v x := by
    refine intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
      ((v.continuous.mul v.continuous).intervalIntegrable _ _) ?_
    intro x hx
    have he := h₀.trans (hv.2 hx ⟨zero_le_one, le_rfl⟩ hx.2)
    exact mul_le_mul he he hε.le (hv.1 x hx)
  have hp : ε * ε ≤ ∫ x in (0 : ℝ)..1, v x * v x := by simpa using hsq
  exact (mul_pos hε hε).trans_le hp
theorem feature_maximum (X : C(ℝ, E))
    (hA : ∀ w, Falling w → Falling (featureA X w))
    (hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w →
      ε * (∫ x in (0 : ℝ)..1, w x) ≤ featureA X w 1) :
    ∃ (c : E) (p : ℝ), ‖c‖ = 1 ∧ 0 < p ∧ featureH X c = p • c ∧
      Falling (featureV X c) ∧ moment (featureV X c) (featureV X c) = p := by
  have hsmul (r : ℝ) (hr : 0 < r) (c : E) (hc : Falling (featureV X c)) :
      Falling (featureV X (r • c)) := by
    rw [map_smul]
    constructor
    · intro x hx
      exact mul_nonneg hr.le (hc.1 x hx)
    · intro x hx y hy hxy
      exact mul_le_mul_of_nonneg_left (hc.2 hx hy hxy) hr.le
  have hmap (c : E) (hc : Falling (featureV X c)) :
      Falling (featureV X (featureH X c)) := hA _ hc
  obtain ⟨c, p, hc, hnorm, hp, he, _⟩ := cone_maximum_eigenpair (featureH X)
    (fun c => Falling (featureV X c)) hsmul (isClosed_falling_featureV X) hmap
    (featureH_symm X) (featureH_psd X) (feature_positive_trial X hA hpos)
  refine ⟨c, p, hnorm, hp, he, hc, ?_⟩
  rw [← inner_featureH, he, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hnorm, one_pow, mul_one]
end SteklovOdd

namespace SteklovOdd
open Set
structure GoodFold (k : ℝ → ℝ) : Prop where
  cont : Continuous k
  anti : AntitoneOn k (Icc (0 : ℝ) 2)
  lower : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    ε ≤ k |x - y| + k |x + y|
def RepresentsFold (A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)) (k : ℝ → ℝ) : Prop :=
  ∀ (w : C(ℝ, ℝ)) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → A w x = foldEval k w x
variable {k l : ℝ → ℝ} {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
theorem foldIntegrand_continuous (hk : Continuous k) (w : C(ℝ, ℝ)) (x : ℝ) :
    Continuous (fun y => (k |x - y| + k |x + y|) * w y) :=
  ((hk.comp (continuous_const.sub continuous_id).abs).add
    (hk.comp (continuous_const.add continuous_id).abs)).mul w.continuous
theorem GoodFold.map (hk : GoodFold k) (ha : RepresentsFold A k)
    (w : C(ℝ, ℝ)) (hw : Falling w) : Falling (A w) := by
  constructor
  · intro x hx
    rw [ha w x hx]
    obtain ⟨ε, hε, h⟩ := hk.lower
    exact intervalIntegral.integral_nonneg zero_le_one fun y hy =>
      mul_nonneg (hε.le.trans (h x hx y hy)) (hw.1 _ hy)
  · intro x hx y hy hxy
    rw [ha w x hx, ha w y hy]
    exact foldEval_antitone hk.cont hk.anti hw hx hy hxy
theorem GoodFold.row (hk : GoodFold k) (ha : RepresentsFold A k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w → ε * (∫ x in (0 : ℝ)..1, w x) ≤ A w 1 := by
  obtain ⟨ε, hε, h⟩ := hk.lower
  refine ⟨ε, hε, ?_⟩
  intro w hw
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [ha w 1 h1, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul w.continuous).intervalIntegrable _ _)
    ((foldIntegrand_continuous hk.cont w 1).intervalIntegrable _ _)
    fun y hy => mul_le_mul_of_nonneg_right (h 1 h1 y hy) (hw.1 _ hy)
theorem foldEval_mono (hk : Continuous k) (hl : Continuous l)
    (hkl : ∀ s ∈ Icc (0 : ℝ) 2, l s ≤ k s) {w : C(ℝ, ℝ)} (hw : Falling w)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : foldEval l w x ≤ foldEval k w x := by
  refine intervalIntegral.integral_mono_on zero_le_one
    ((foldIntegrand_continuous hl w x).intervalIntegrable _ _)
    ((foldIntegrand_continuous hk w x).intervalIntegrable _ _) ?_
  intro y hy
  have h₁ : |x - y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have h₂ : |x + y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (hkl _ ⟨abs_nonneg _, h₁⟩)
    (hkl _ ⟨abs_nonneg _, h₂⟩)) (hw.1 y hy)
theorem foldEval_sub (hk : Continuous k) (hl : Continuous l) (w : C(ℝ, ℝ)) (x : ℝ) :
    foldEval (fun s => l s - k s) w x = foldEval l w x - foldEval k w x := by
  unfold foldEval
  rw [← intervalIntegral.integral_sub
    ((foldIntegrand_continuous hl w x).intervalIntegrable _ _)
    ((foldIntegrand_continuous hk w x).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  ring
end SteklovOdd

namespace SteklovOdd
open Set
private theorem falling_eigen_endpoint {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
    {k : ℝ → ℝ} (hk : GoodFold k) (ha : RepresentsFold A k)
    {g : C(ℝ, ℝ)} {p : ℝ} (hp : 0 < p) (hg : A g = p • g)
    (hu : Falling g) (hn : moment g g = p) : 0 < g 1 := by
  have hb : moment g g ≤ g 0 * ∫ x in (0 : ℝ)..1, g x := by
    rw [moment_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((g.continuous.mul g.continuous).intervalIntegrable _ _)
      ((continuous_const.mul g.continuous).intervalIntegrable _ _) ?_
    intro x hx
    exact mul_le_mul_of_nonneg_right (hu.2 ⟨le_rfl, zero_le_one⟩ hx hx.1) (hu.1 x hx)
  rw [hn] at hb
  have hi := pos_of_mul_pos_right (hp.trans_le hb) (hu.1 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨ε, hε, hrow⟩ := hk.row ha
  have h := (mul_pos hε hi).trans_le (hrow g hu)
  rw [hg] at h
  change 0 < p * g 1 at h
  exact pos_of_mul_pos_right h hp.le
private theorem fold_ratio_compare {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}
    {k : ℝ → ℝ} (hk : GoodFold k) (ha : RepresentsFold A k)
    {g h : C(ℝ, ℝ)} {p q : ℝ} (hg : A g = p • g) (hh : A h = q • h)
    (hgpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < g t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hpos : 0 < h x) : q ≤ p := by
  have hc : ContinuousOn (fun t => h t / g t) (Icc (0 : ℝ) 1) :=
    h.continuous.continuousOn.div g.continuous.continuousOn fun t ht => (hgpos t ht).ne'
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hc
  have htpos : 0 < h t / g t := (div_pos hpos (hgpos x hx)).trans_le (hmax hx)
  have ht' : 0 < h t := by
    simpa only [zero_mul] using (lt_div_iff₀ (hgpos t ht)).mp htpos
  obtain ⟨ε, hε, hlow⟩ := hk.lower
  have hcmp : A h t ≤ A ((h t / g t) • g) t := by
    rw [ha h t ht, ha _ t ht]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((foldIntegrand_continuous hk.cont h t).intervalIntegrable _ _)
      ((foldIntegrand_continuous hk.cont ((h t / g t) • g) t).intervalIntegrable _ _) ?_
    intro y hy
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hgpos y hy)).mp (hmax hy))
      (hε.le.trans (hlow t ht y hy))
  rw [hh, map_smul, hg] at hcmp
  change q * h t ≤ h t / g t * (p * g t) at hcmp
  rw [mul_left_comm, div_mul_cancel₀ _ (hgpos t ht).ne'] at hcmp
  exact le_of_mul_le_mul_right hcmp ht'
private theorem nonzero_of_moment_pos {h : C(ℝ, ℝ)} (hp : 0 < moment h h) :
    ∃ x ∈ Icc (0 : ℝ) 1, h x ≠ 0 := by
  by_contra hzero
  have he : moment h h = 0 := by
    rw [moment_apply]
    calc
      _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le zero_le_one] at hx
        have hx₀ : h x = 0 := by
          by_contra hn
          exact hzero ⟨x, hx, hn⟩
        exact mul_eq_zero_of_left hx₀ _
      _ = 0 := by simp
  exact hp.ne' he
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private theorem feature_profile_eigen (X : C(ℝ, E)) {c : E} {p : ℝ}
    (he : featureH X c = p • c) : featureA X (featureV X c) = p • featureV X c := by
  change featureV X (featureH X c) = _
  rw [he, map_smul]
theorem feature_dominance (X : C(ℝ, E)) {k : ℝ → ℝ}
    (hk : GoodFold k) (ha : RepresentsFold (featureA X) k) {c : E} {p : ℝ}
    (hp : 0 < p) (he : featureH X c = p • c) (hu : Falling (featureV X c))
    (hn : moment (featureV X c) (featureV X c) = p) :
    0 < featureV X c 1 ∧ ∀ d : E, inner ℝ d (featureH X d) ≤ p * ‖d‖ ^ 2 := by
  have hg := feature_profile_eigen X he
  have hg₁ := falling_eigen_endpoint hk ha hp hg hu hn
  have hgpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < featureV X c t :=
    hg₁.trans_le (hu.2 ht ⟨zero_le_one, le_rfl⟩ ht.2)
  have hc : 0 < inner ℝ c (featureH X c) := by rw [inner_featureH, hn]; exact hp
  obtain ⟨d, q, hd, hq, hed, hb⟩ := maximum_eigenpair (featureH X)
    (featureH_symm X) (featureH_psd X) ⟨c, hc⟩
  have hdpos : 0 < moment (featureV X d) (featureV X d) := by
    rw [← inner_featureH, hed, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hd, one_pow, mul_one]
    exact hq
  obtain ⟨x, hx, hne⟩ := nonzero_of_moment_pos hdpos
  have hh := feature_profile_eigen X hed
  have hqp : q ≤ p := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg' : featureA X (-featureV X d) = q • (-featureV X d) := by
        rw [map_neg, hh, smul_neg]
      exact fold_ratio_compare hk ha hg hneg' hgpos hx (neg_pos.mpr hneg)
    · exact fold_ratio_compare hk ha hg hh hgpos hx hpos
  exact ⟨hg₁, fun v => (hb v).trans (mul_le_mul_of_nonneg_right hqp (sq_nonneg _))⟩
end SteklovOdd

namespace SteklovOdd
open Set
structure FoldEigen (k : ℝ → ℝ) where
  A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)
  u : C(ℝ, ℝ)
  p : ℝ
  hp : 0 < p
  hu : Falling u
  hu1 : 0 < u 1
  norm : moment u u = 1
  eig : A u = p • u
  repr : RepresentsFold A k
  sym : ∀ w, moment u (A w) = p * moment u w
variable {k l : ℝ → ℝ}
theorem FoldEigen.cross_pos (U : FoldEigen k) (V : FoldEigen l) : 0 < moment U.u V.u := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h : (∫ _ in (0 : ℝ)..1, U.u 1 * V.u 1) ≤ moment U.u V.u := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuous_const.intervalIntegrable _ _)
      ((U.u.continuous.mul V.u.continuous).intervalIntegrable _ _) ?_
    intro x hx
    exact mul_le_mul (U.hu.2 hx h1 hx.2) (V.hu.2 hx h1 hx.2) V.hu1.le (U.hu.1 x hx)
  exact lt_of_lt_of_le (show 0 < (∫ _ in (0 : ℝ)..1, U.u 1 * V.u 1) by
    simpa using mul_pos U.hu1 V.hu1) h
theorem FoldEigen.ordered (U : FoldEigen k) (V : FoldEigen l)
    (hk : GoodFold k) (hl : GoodFold l) (hkl : ∀ s ∈ Icc (0 : ℝ) 2, l s ≤ k s) :
    V.p ≤ U.p := by
  have h : moment U.u (V.A V.u) ≤ moment U.u (U.A V.u) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((U.u.continuous.mul (V.A V.u).continuous).intervalIntegrable _ _)
      ((U.u.continuous.mul (U.A V.u).continuous).intervalIntegrable _ _) ?_
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (U.hu.1 _ hx)
    rw [V.repr _ x hx, U.repr _ x hx]
    exact foldEval_mono hk.cont hl.cont hkl V.hu x hx
  rw [V.eig, map_smul, smul_eq_mul, U.sym] at h
  exact le_of_mul_le_mul_right h (U.cross_pos V)
theorem FoldEigen.endpoint (U : FoldEigen k) (V : FoldEigen l)
    (hk : GoodFold k) (hl : GoodFold l) (hkl : ∀ s ∈ Icc (0 : ℝ) 2, l s ≤ k s)
    (hgap : AntitoneOn (fun s => l s - k s) (Icc (0 : ℝ) 2)) : V.u 1 ≤ U.u 1 := by
  apply cone_endpoint_le U.hp (U.ordered V hk hl hkl) U.hu V.hu U.hu1 U.norm V.norm
    U.eig (hk.map U.repr) U.sym (hk.row U.repr)
  intro x hx y hy hxy
  have h := foldEval_antitone (k := fun s => l s - k s) (hl.cont.sub hk.cont) hgap V.hu hx hy hxy
  rw [foldEval_sub hk.cont hl.cont, foldEval_sub hk.cont hl.cont,
    ← U.repr V.u y hy, ← U.repr V.u x hx, ← V.repr V.u y hy, ← V.repr V.u x hx, V.eig] at h
  change V.p * V.u y - U.A V.u y ≤ V.p * V.u x - U.A V.u x at h
  linarith only [h]
noncomputable def FoldEigen.rate (U : FoldEigen k) : ℝ := U.p * (U.u 1) ^ 2 / 2
theorem FoldEigen.rate_le (U : FoldEigen k) (V : FoldEigen l)
    (hk : GoodFold k) (hl : GoodFold l) (hkl : ∀ s ∈ Icc (0 : ℝ) 2, l s ≤ k s)
    (hgap : AntitoneOn (fun s => l s - k s) (Icc (0 : ℝ) 2)) : V.rate ≤ U.rate :=
  div_le_div_of_nonneg_right (mul_le_mul (U.ordered V hk hl hkl)
    (pow_le_pow_left₀ V.hu1.le (U.endpoint V hk hl hkl hgap) 2)
    (sq_nonneg _) U.hp.le) (by norm_num)
end SteklovOdd

namespace SteklovOdd
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem feature_normalize (X : C(ℝ, E)) {k : ℝ → ℝ} (ha : RepresentsFold (featureA X) k)
    {c : E} {p : ℝ} (hp : 0 < p) (he : featureH X c = p • c)
    (hu : Falling (featureV X c)) (hn : moment (featureV X c) (featureV X c) = p)
    (hu1 : 0 < featureV X c 1) :
    ∃ U : FoldEigen k, U.p = p ∧ U.rate = (featureV X c 1) ^ 2 / 2 := by
  let r := (Real.sqrt p)⁻¹
  let u := r • featureV X c
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hrp : r ^ 2 * p = 1 := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hu' : Falling u := by
    constructor
    · exact fun x hx => mul_nonneg hr.le (hu.1 x hx)
    · exact fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (hu.2 hx hy hxy) hr.le
  have hnorm : moment u u = 1 := by
    unfold u
    rw [moment_smul_left, map_smul, smul_eq_mul, hn, ← mul_assoc, ← sq, hrp]
  have heig : featureA X u = p • u := by
    unfold u
    rw [map_smul]
    change r • featureV X (featureH X c) = _
    rw [he, map_smul, smul_comm]
  have hsym (w : C(ℝ, ℝ)) : moment u (featureA X w) = p * moment u w := by
    rw [← featureA_symm, heig, moment_smul_left]
  refine ⟨⟨featureA X, u, p, hp, hu', mul_pos hr hu1, hnorm, heig, ha, hsym⟩, rfl, ?_⟩
  change p * (r * featureV X c 1) ^ 2 / 2 = _
  rw [mul_pow, ← mul_assoc, mul_comm p, hrp, one_mul]
end SteklovOdd

namespace SteklovOdd
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def dilateFeature (X : C(ℝ, E)) (t : ℝ) : C(ℝ, E) :=
  ⟨fun x => X (Real.pi * t / 2 * x), X.continuous.comp (continuous_const.mul continuous_id)⟩
noncomputable def featureTrial (X : C(ℝ, E)) (c : E) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..(Real.pi * t / 2), (inner ℝ c (X s)) ^ 2) / Real.pi
noncomputable def featureProfile (X : C(ℝ, E)) (t : ℝ) : ℝ :=
  sSup {z | ∃ c : E, ‖c‖ = 1 ∧ z = featureTrial X c t}
theorem featureTrial_mono (X : C(ℝ, E)) (c : E) : Monotone (featureTrial X c) := by
  intro t u htu
  have hc : Continuous (fun s => (inner ℝ c (X s)) ^ 2) :=
    (continuous_const.inner X.continuous).pow 2
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htu Real.pi_pos.le)
    (by norm_num : (0 : ℝ) ≤ 2)
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (Real.pi * t / 2)) (hc.intervalIntegrable _ (Real.pi * u / 2))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun _ _ => sq_nonneg _)
theorem featureTrial_deriv (X : C(ℝ, E)) (c : E) (t : ℝ) :
    HasDerivAt (featureTrial X c) ((featureV (dilateFeature X t) c 1) ^ 2 / 2) t := by
  let f := fun s => (inner ℝ c (X s)) ^ 2
  have hc : Continuous f := (continuous_const.inner X.continuous).pow 2
  have hf := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (Real.pi * t / 2)) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hg : HasDerivAt (fun x => Real.pi * x / 2) (Real.pi / 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul Real.pi).div_const 2
  have he : (featureV (dilateFeature X t) c 1) ^ 2 / 2 =
      f (Real.pi * t / 2) * (Real.pi / 2) / Real.pi := by
    change (inner ℝ c (X (Real.pi * t / 2 * 1))) ^ 2 / 2 = _
    rw [mul_one]
    unfold f
    field_simp [Real.pi_ne_zero]
  rw [he]
  exact (hf.comp t hg).div_const _
theorem featureTrial_eq [FiniteDimensional ℝ E] (X : C(ℝ, E)) (c : E)
    {t : ℝ} (ht : 0 < t) :
    featureTrial X c t = t / 2 * inner ℝ c (featureH (dilateFeature X t) c) := by
  let f := fun s => (inner ℝ c (X s)) ^ 2
  have h : Real.pi * t / 2 ≠ 0 := (half_pos (mul_pos Real.pi_pos ht)).ne'
  rw [inner_featureH, moment_apply]
  simp only [← sq]
  change (∫ s in (0 : ℝ)..(Real.pi * t / 2), f s) / Real.pi =
    t / 2 * ∫ s in (0 : ℝ)..1, f (Real.pi * t / 2 * s)
  rw [intervalIntegral.integral_comp_mul_left f h, mul_zero, mul_one, smul_eq_mul]
  field_simp [Real.pi_ne_zero, ht.ne']
end SteklovOdd

namespace SteklovOdd
open Set Filter
private theorem lower_tangent_secant {b : ℝ} {F d : ℝ → ℝ}
    (hc : ContinuousOn F (Ioo 0 b)) (hanti : AntitoneOn d (Ioo 0 b))
    (ht : ∀ t ∈ Ioo (0 : ℝ) b, ∃ f : ℝ → ℝ,
      HasDerivAt f (d t) t ∧ f t = F t ∧ ∀ x ∈ Ioo (0 : ℝ) b, f x ≤ F x)
    {l r : ℝ} (hl : l ∈ Ioo 0 b) (hr : r ∈ Ioo 0 b) (hlr : l < r) :
    d r ≤ (F r - F l) / (r - l) ∧ (F r - F l) / (r - l) ≤ d l := by
  have hsub : Icc l r ⊆ Ioo (0 : ℝ) b := fun _ hx =>
    ⟨hl.1.trans_le hx.1, hx.2.trans_lt hr.2⟩
  have peak (s : ℝ) : ∃ t ∈ Icc l r,
      (∀ x ∈ Icc l r, F x - s * x ≤ F t - s * t) ∧
      (l < t → s ≤ d t) ∧ (t < r → d t ≤ s) := by
    have hg : ContinuousOn (fun x => F x - s * x) (Icc l r) :=
      (hc.mono hsub).sub (continuous_const.mul continuous_id).continuousOn
    obtain ⟨t, hti, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨l, le_rfl, hlr.le⟩ hg
    obtain ⟨f, hd, he, hf⟩ := ht t (hsub hti)
    have hfx (x : ℝ) (hx : x ∈ Icc l r) : f x - s * x ≤ f t - s * t := by
      rw [he]
      exact (sub_le_sub (hf x (hsub hx)) (le_refl (s * x))).trans (hmax hx)
    obtain ⟨hdL, hdR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
    refine ⟨t, hti, isMaxOn_iff.mp hmax, ?_, ?_⟩
    · intro hlt
      apply ge_of_tendsto hdL
      filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
      rw [slope_comm, slope_def_field, le_div_iff₀ (sub_pos.mpr hx.2)]
      linarith only [hfx x ⟨hx.1.le, hx.2.le.trans hti.2⟩]
    · intro htr
      apply le_of_tendsto hdR
      filter_upwards [Ioo_mem_nhdsGT htr] with x hx
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hx.1)]
      linarith only [hfx x ⟨hti.1.trans hx.1.le, hx.2.le⟩]
  constructor
  · apply le_of_not_gt
    intro h
    obtain ⟨s, hs, hsd⟩ := exists_between h
    obtain ⟨t, hti, hmax, _, hright⟩ := peak s
    have htr : t < r := by
      refine lt_of_le_of_ne hti.2 ?_
      intro he
      subst t
      linarith only [hmax l ⟨le_rfl, hlr.le⟩, (div_lt_iff₀ (sub_pos.mpr hlr)).mp hs]
    exact (not_lt_of_ge ((hanti (hsub hti) hr hti.2).trans (hright htr))) hsd
  · apply le_of_not_gt
    intro h
    obtain ⟨s, hds, hs⟩ := exists_between h
    obtain ⟨t, hti, hmax, hleft, _⟩ := peak s
    have hlt : l < t := by
      refine lt_of_le_of_ne hti.1 ?_
      intro he
      subst t
      linarith only [hmax r ⟨hlr.le, le_rfl⟩, (lt_div_iff₀ (sub_pos.mpr hlr)).mp hs]
    exact (not_lt_of_ge ((hleft hlt).trans (hanti hl (hsub hti) hti.1))) hds
theorem concaveOn_of_lower_tangents {b : ℝ} {F d : ℝ → ℝ}
    (hc : ContinuousOn F (Ioo 0 b)) (hanti : AntitoneOn d (Ioo 0 b))
    (ht : ∀ t ∈ Ioo (0 : ℝ) b, ∃ f : ℝ → ℝ,
      HasDerivAt f (d t) t ∧ f t = F t ∧ ∀ x ∈ Ioo (0 : ℝ) b, f x ≤ F x) :
    ConcaveOn ℝ (Ioo 0 b) F := by
  apply concaveOn_of_slope_anti_adjacent (convex_Ioo 0 b)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Ioo (0 : ℝ) b := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  exact (lower_tangent_secant hc hanti ht hy hz hyz).2.trans
    (lower_tangent_secant hc hanti ht hx hy hxy).1
end SteklovOdd

namespace SteklovOdd
open Set
structure FoldContact (k : ℝ → ℝ) (F : ℝ → ℝ) (t : ℝ) extends FoldEigen k where
  value : F t = t / 2 * p
  lower : ∃ f : ℝ → ℝ, HasDerivAt f toFoldEigen.rate t ∧ f t = F t ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, f x ≤ F x
private theorem scale_continuity {F : ℝ → ℝ} (hm : MonotoneOn F (Ioo (0 : ℝ) 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ F t = t * d ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, x ≤ t → x * d ≤ F x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, t ≤ x → F x ≤ x * d)) :
    ContinuousOn F (Ioo 0 1) := by
  intro t ht
  obtain ⟨d, hd, he, hl, hr⟩ := h t ht
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  refine ⟨ε / d, div_pos hε hd, ?_⟩
  intro x hx hdist
  rw [lt_div_iff₀ hd, Real.dist_eq] at hdist
  rw [Real.dist_eq]
  rcases le_total x t with hxt | htx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm hx ht hxt))]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxt)] at hdist
    linarith only [he, hl x hx hxt, hdist]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm ht hx htx))]
    rw [abs_of_nonneg (sub_nonneg.mpr htx)] at hdist
    linarith only [he, hr x hx htx, hdist]
theorem concaveOn_of_fold_contacts {K : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {b : ℝ} (hb : b ≤ 1)
    (hk : ∀ t ∈ Ioo (0 : ℝ) 1, GoodFold (K t))
    (hkl : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, t ≤ u →
      ∀ s ∈ Icc (0 : ℝ) 2, K u s ≤ K t s)
    (hgap : ∀ t ∈ Ioo (0 : ℝ) b, ∀ u ∈ Ioo (0 : ℝ) b, t ≤ u →
      AntitoneOn (fun s => K u s - K t s) (Icc (0 : ℝ) 2))
    (hm : MonotoneOn F (Ioo (0 : ℝ) 1))
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, Nonempty (FoldContact (K t) F t)) :
    ConcaveOn ℝ (Ioo 0 b) F := by
  classical
  let C := fun t ht => Classical.choice (hc t ht)
  have sub : Ioo (0 : ℝ) b ⊆ Ioo (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.trans_le hb⟩
  have hcont : ContinuousOn F (Ioo 0 1) := by
    apply scale_continuity hm
    intro t ht
    refine ⟨(C t ht).p / 2, half_pos (C t ht).hp, by rw [(C t ht).value]; ring, ?_, ?_⟩
    · intro x hx hxt
      have hh := (C x hx).ordered (C t ht).toFoldEigen (hk x hx) (hk t ht) (hkl x hx t ht hxt)
      rw [(C x hx).value]
      linarith only [mul_le_mul_of_nonneg_left hh hx.1.le]
    · intro x hx htx
      have hh := (C t ht).ordered (C x hx).toFoldEigen (hk t ht) (hk x hx) (hkl t ht x hx htx)
      rw [(C x hx).value]
      linarith only [mul_le_mul_of_nonneg_left hh hx.1.le]
  let d := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then (C t ht).rate else 0
  apply concaveOn_of_lower_tangents (d := d) (hcont.mono sub)
  · intro t ht u hu htu
    simp only [d, dif_pos (sub ht), dif_pos (sub hu)]
    exact (C t (sub ht)).rate_le (C u (sub hu)).toFoldEigen (hk t (sub ht)) (hk u (sub hu))
      (hkl t (sub ht) u (sub hu) htu) (hgap t ht u hu htu)
  · intro t ht
    obtain ⟨f, hd, he, hle⟩ := (C t (sub ht)).lower
    simp only [d, dif_pos (sub ht)]
    exact ⟨f, hd, he, fun x hx => hle x (sub hx)⟩
end SteklovOdd

namespace SteklovOdd
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
structure FeatureModel (X : C(ℝ, E)) (K : ℝ → ℝ → ℝ) : Prop where
  good : ∀ t ∈ Ioo (0 : ℝ) 1, GoodFold (K t)
  repr : ∀ t ∈ Ioo (0 : ℝ) 1, RepresentsFold (featureA (dilateFeature X t)) (K t)
variable {X : C(ℝ, E)} {K : ℝ → ℝ → ℝ}
theorem FeatureModel.maximizer (M : FeatureModel X K) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ c : E, ‖c‖ = 1 ∧ featureTrial X c t = featureProfile X t ∧
      (∀ d : E, featureTrial X d t ≤ featureProfile X t * ‖d‖ ^ 2) ∧
      ∃ U : FoldEigen (K t), featureProfile X t = t / 2 * U.p ∧
        U.rate = (featureV (dilateFeature X t) c 1) ^ 2 / 2 := by
  let Y := dilateFeature X t
  have hk := M.good t ht
  have ha := M.repr t ht
  obtain ⟨c, p, hc, hp, he, hu, hn⟩ := feature_maximum Y (hk.map ha) (hk.row ha)
  obtain ⟨hu1, hbound⟩ := feature_dominance Y hk ha hp he hu hn
  obtain ⟨U, hU, hrate⟩ := feature_normalize Y ha hp he hu hn hu1
  have htrial : featureTrial X c t = t / 2 * p := by
    rw [featureTrial_eq X c ht.1, inner_featureH, hn]
  have hle (d : E) : featureTrial X d t ≤ t / 2 * p * ‖d‖ ^ 2 := by
    rw [featureTrial_eq X d ht.1, mul_assoc (t / 2) p]
    exact mul_le_mul_of_nonneg_left (hbound d) (half_pos ht.1).le
  have hs : featureProfile X t = t / 2 * p := by
    refine IsGreatest.csSup_eq ?_
    constructor
    · exact ⟨c, hc, htrial.symm⟩
    · rintro z ⟨d, hd, rfl⟩
      simpa only [hd, one_pow, mul_one] using hle d
  exact ⟨c, hc, htrial.trans hs.symm, by rw [hs]; exact hle, U, by rw [hs, hU], hrate⟩
theorem FeatureModel.trial_le (M : FeatureModel X K) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (d : E) : featureTrial X d t ≤ featureProfile X t * ‖d‖ ^ 2 := by
  obtain ⟨_, _, _, h, _⟩ := M.maximizer ht
  exact h d
theorem FeatureModel.unit_le (M : FeatureModel X K) {t : ℝ} (ht : t ∈ Ioo 0 1)
    {d : E} (hd : ‖d‖ = 1) : featureTrial X d t ≤ featureProfile X t := by
  simpa only [hd, one_pow, mul_one] using M.trial_le ht d
theorem FeatureModel.monotone (M : FeatureModel X K) :
    MonotoneOn (featureProfile X) (Ioo (0 : ℝ) 1) := by
  intro t ht u hu htu
  obtain ⟨c, hc, he, _⟩ := M.maximizer ht
  rw [← he]
  exact (featureTrial_mono X c htu).trans (M.unit_le hu hc)
theorem FeatureModel.contact (M : FeatureModel X K) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    Nonempty (FoldContact (K t) (featureProfile X) t) := by
  obtain ⟨c, hc, he, _, U, hU, hr⟩ := M.maximizer ht
  refine ⟨⟨U, hU, featureTrial X c, ?_, he, fun x hx => M.unit_le hx hc⟩⟩
  rw [hr]
  exact featureTrial_deriv X c t
end SteklovOdd

namespace SteklovOdd
theorem pair_anchor_third :
    2 / 3 ≤ oddCosRecip (1 / 3) ∧
      1 + 3 * Real.pi / 8 ≤ Real.pi * oddCosRecip (1 / 3) := by
  have ht : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 5 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 5 ^ 2 + 3 * 1 ^ 2)),
    pairMass, show 3 * (Real.pi * (1 / 3)) = Real.pi by ring, Real.sin_pi,
    show 2 * (Real.pi * (1 / 3)) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hs : 173 / 100 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  constructor
  · apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith only [h, hp, hs]
  · linarith only [h, hp, hs]
private theorem pair_sin_two_fifths : 95 / 100 ≤ Real.sin (2 * Real.pi / 5) := by
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hsq := pow_le_pow_left₀
    (show 0 ≤ Real.pi / 10 by linarith only [Real.pi_pos])
    (show Real.pi / 10 ≤ 315 / 1000 by linarith only [hp]) 2
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 10)
  rw [show 2 * Real.pi / 5 = Real.pi / 2 - Real.pi / 10 by ring, Real.sin_pi_div_two_sub]
  linarith only [hsq, hc]
theorem pair_anchor_three_fifths :
    Real.pi * (3 / 5) + 1 ≤ Real.pi * oddCosRecip (3 / 5) ∧
      11 / 12 ≤ oddCosRecip (3 / 5) := by
  have ht : (3 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := twoMode_lower ht 10 1
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 10 ^ 2 + 3 * 1 ^ 2)),
    pairMass,
    show 2 * (Real.pi * (3 / 5)) = Real.pi / 5 + Real.pi by ring, Real.sin_add_pi,
    show 3 * (Real.pi * (3 / 5)) = (Real.pi - Real.pi / 5) + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_sub,
    show Real.pi * (3 / 5) = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub] at h
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hs := Real.sin_le (x := Real.pi / 5) (by linarith only [Real.pi_pos])
  have hl : Real.pi * (3 / 5) + 1 ≤ Real.pi * oddCosRecip (3 / 5) := by
    linarith only [h, hp, hs, pair_sin_two_fifths]
  refine ⟨hl, ?_⟩
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [hl, hp]
end SteklovOdd

namespace SteklovOdd
noncomputable def scaleKernel (N : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, Real.cos s ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
theorem scaleKernel_succ (N : ℕ) :
    scaleKernel (N + 1) = fun s =>
      scaleKernel N s + Real.cos s ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) := by
  funext s
  exact Finset.sum_range_succ _ N
theorem scaleKernel_antitoneOn (N : ℕ) :
    AntitoneOn (scaleKernel N) (Set.Icc 0 Real.pi) := by
  intro x hx y hy hxy
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy
  refine Finset.sum_le_sum ?_
  intro j _
  have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
  exact div_le_div_of_nonneg_right (ho.pow_le_pow.mpr hc) (Nat.cast_nonneg _)
private theorem hasDerivAt_scaleTerm (N : ℕ) (s : ℝ) :
    HasDerivAt (fun x => Real.cos x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ))
      (-Real.sin s * Real.cos s ^ (2 * N)) s := by
  have hn : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have he : -Real.sin s * Real.cos s ^ (2 * N) =
      (((2 * N + 1 : ℕ) : ℝ) * Real.cos s ^ (2 * N + 1 - 1) * -Real.sin s) /
        ((2 * N + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hn, Nat.add_sub_cancel]
    ring
  rw [he]
  exact ((Real.hasDerivAt_cos s).pow (2 * N + 1)).div_const _
theorem hasDerivAt_scaleKernel (N : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (scaleKernel N) (-(1 - Real.cos s ^ (2 * N)) / Real.sin s) s := by
  induction N with
  | zero =>
    rw [show scaleKernel 0 = fun _ => 0 by funext x; simp [scaleKernel]]
    simpa using (hasDerivAt_const (x := s) (c := (0 : ℝ)))
  | succ N ih =>
    have hn := (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
    have he : -(1 - Real.cos s ^ (2 * (N + 1))) / Real.sin s =
        -(1 - Real.cos s ^ (2 * N)) / Real.sin s + -Real.sin s * Real.cos s ^ (2 * N) := by
      rw [div_eq_iff hn, add_mul, div_mul_cancel₀ _ hn, Nat.mul_succ, pow_add]
      have hsq : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by
        rw [← Real.sin_sq_add_cos_sq s, add_sub_cancel_left]
      rw [hsq]
      ring
    rw [scaleKernel_succ, he]
    exact ih.add (hasDerivAt_scaleTerm N s)
end SteklovOdd

namespace SteklovOdd
open Filter
noncomputable def scaleCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | N + 1, 0 => (1 / 4) * (2 + scaleCoeff N 0 + scaleCoeff N 1)
  | N + 1, i + 1 => (1 / 4) * (scaleCoeff N i + 2 * scaleCoeff N (i + 1) +
      scaleCoeff N (i + 2))
theorem scaleCoeff_first (N : ℕ) :
    scaleCoeff (N + 1) 0 = (1 / 4) * (2 + scaleCoeff N 0 + scaleCoeff N 1) := by
  rw [scaleCoeff]
theorem scaleCoeff_next (N i : ℕ) :
    scaleCoeff (N + 1) (i + 1) = (1 / 4) * (scaleCoeff N i + 2 * scaleCoeff N (i + 1) +
      scaleCoeff N (i + 2)) := by
  rw [scaleCoeff]
theorem scaleCoeff_vanish {N i : ℕ} (hi : N ≤ i) : scaleCoeff N i = 0 := by
  induction N generalizing i with
  | zero => rw [scaleCoeff]
  | succ N ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [scaleCoeff, ih (i := i) (by omega), ih (i := i + 1) (by omega),
        ih (i := i + 2) (by omega)]
      norm_num
theorem scaleCoeff_bounds (N i : ℕ) : 0 ≤ scaleCoeff N i ∧ scaleCoeff N i ≤ 1 := by
  induction N generalizing i with
  | zero => rw [scaleCoeff]; exact ⟨le_rfl, zero_le_one⟩
  | succ N ih =>
    cases i with
    | zero =>
      rw [scaleCoeff]
      constructor <;> linarith only [(ih 0).1, (ih 0).2, (ih 1).1, (ih 1).2]
    | succ i =>
      rw [scaleCoeff]
      constructor
      · linarith only [(ih i).1, (ih (i + 1)).1, (ih (i + 2)).1]
      · linarith only [(ih i).2, (ih (i + 1)).2, (ih (i + 2)).2]
private theorem scaleCoeff_step (N i : ℕ) : scaleCoeff N i ≤ scaleCoeff (N + 1) i := by
  induction N generalizing i with
  | zero =>
    rw [scaleCoeff]
    exact (scaleCoeff_bounds 1 i).1
  | succ N ih =>
    cases i with
    | zero =>
      rw [scaleCoeff_first N, scaleCoeff_first (N + 1)]
      linarith only [ih 0, ih 1]
    | succ i =>
      rw [scaleCoeff_next N i, scaleCoeff_next (N + 1) i]
      linarith only [ih i, ih (i + 1), ih (i + 2)]
private theorem scaleCoeff_mono (i : ℕ) : Monotone (fun N => scaleCoeff N i) :=
  monotone_nat_of_le_succ fun N => scaleCoeff_step N i
private theorem scaleCoeff_exists_limit :
    ∃ L : ℕ → ℝ, (∀ i, 0 ≤ L i ∧ L i ≤ 1) ∧
      ∀ i k : ℕ, Tendsto (fun N => scaleCoeff (N + k) i) atTop (nhds (L i)) := by
  let L (i : ℕ) := sSup (Set.range fun N => scaleCoeff N i)
  have hb (i : ℕ) : BddAbove (Set.range fun N => scaleCoeff N i) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (scaleCoeff_bounds N i).2
  have hle (N i : ℕ) : scaleCoeff N i ≤ L i := le_csSup (hb i) ⟨N, rfl⟩
  refine ⟨L, ?_, ?_⟩
  · intro i
    refine ⟨(scaleCoeff_bounds 0 i).1.trans (hle 0 i), csSup_le (Set.range_nonempty _) ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (scaleCoeff_bounds N i).2
  · intro i k
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨x, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) ha
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hN.trans_le (scaleCoeff_mono i (show N ≤ n + k by omega))
    · intro b hb'
      exact Eventually.of_forall fun n => (hle (n + k) i).trans_lt hb'
theorem tendsto_scaleCoeff (i : ℕ) :
    Tendsto (fun N => scaleCoeff N i) atTop (nhds 1) := by
  obtain ⟨L, hL, ht⟩ := scaleCoeff_exists_limit
  have h (j : ℕ) : Tendsto (fun N => scaleCoeff N j) atTop (nhds (L j)) := ht j 0
  have h₀ : L 0 = (1 / 4) * (2 + L 0 + L 1) := by
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    apply tendsto_nhds_unique (ht 0 1)
    simpa only [scaleCoeff] using ((htwo.add (h 0)).add (h 1)).const_mul (1 / 4 : ℝ)
  have hs (j : ℕ) : L (j + 1) = (1 / 4) * (L j + 2 * L (j + 1) + L (j + 2)) := by
    apply tendsto_nhds_unique (ht (j + 1) 1)
    simpa only [scaleCoeff] using
      (((h j).add ((h (j + 1)).const_mul 2)).add (h (j + 2))).const_mul (1 / 4 : ℝ)
  have hd (j : ℕ) : L (j + 1) = L j - 2 * (1 - L 0) := by
    induction j with
    | zero => linarith only [h₀]
    | succ j ih => linarith only [ih, hs j]
  have hf (j : ℕ) : L j = L 0 - (j : ℝ) * (2 * (1 - L 0)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hd j]
  have he : L 0 = 1 := by
    refine le_antisymm (hL 0).2 (le_of_not_gt ?_)
    intro hlt
    have hp := mul_pos zero_lt_two (sub_pos.mpr hlt)
    obtain ⟨j, hj⟩ := exists_nat_gt (L 0 / (2 * (1 - L 0)))
    linarith only [(div_lt_iff₀ hp).mp hj, hf j, (hL j).1]
  have hi : L i = 1 := by rw [hf i, he, sub_self, mul_zero, mul_zero, sub_zero]
  simpa only [hi] using h i
noncomputable def scaleWeight (N i : ℕ) : ℝ :=
  (2 / ((2 * i + 1 : ℕ) : ℝ)) * scaleCoeff N i
theorem scaleWeight_nonneg (N i : ℕ) : 0 ≤ scaleWeight N i :=
  mul_nonneg (div_nonneg zero_lt_two.le (Nat.cast_nonneg _)) (scaleCoeff_bounds N i).1
end SteklovOdd

namespace SteklovOdd
private noncomputable def oddSine (s : ℝ) (i : ℕ) : ℝ :=
  Real.sin (((2 * i + 1 : ℕ) : ℝ) * s)
private theorem sine_shift_pair (s t : ℝ) :
    Real.sin (t - 2 * s) + 2 * Real.sin t + Real.sin (t + 2 * s) =
      4 * Real.cos s ^ 2 * Real.sin t := by
  rw [Real.sin_sub, Real.sin_add, Real.cos_two_mul]
  ring
private theorem oddSine_first (s : ℝ) :
    oddSine s 0 + oddSine s 1 = 4 * Real.cos s ^ 2 * oddSine s 0 := by
  have h := sine_shift_pair s s
  rw [show s - 2 * s = -s by ring, Real.sin_neg, show s + 2 * s = 3 * s by ring] at h
  norm_num [oddSine]
  linarith only [h]
private theorem oddSine_next (s : ℝ) (i : ℕ) :
    oddSine s i + 2 * oddSine s (i + 1) + oddSine s (i + 2) =
      4 * Real.cos s ^ 2 * oddSine s (i + 1) := by
  let t (j : ℕ) := ((2 * j + 1 : ℕ) : ℝ) * s
  have h₁ : t (i + 1) - 2 * s = t i := by
    simp only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h₂ : t (i + 1) + 2 * s = t (i + 2) := by
    simp only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h := sine_shift_pair s (t (i + 1))
  rw [h₁, h₂] at h
  exact h
private theorem scaleCoeff_telescope (N k : ℕ) (s : ℝ) :
    (∑ i ∈ Finset.range (k + 1), 2 * scaleCoeff (N + 1) i * oddSine s i) =
      oddSine s 0 + Real.cos s ^ 2 *
        (∑ i ∈ Finset.range (k + 1), 2 * scaleCoeff N i * oddSine s i) +
      (scaleCoeff N (k + 1) * oddSine s k - scaleCoeff N k * oddSine s (k + 1)) / 2 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, scaleCoeff_first]
    have h := congrArg (fun x => scaleCoeff N 0 * x) (oddSine_first s)
    linarith only [h]
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), ih, Finset.sum_range_succ _ (k + 1),
      scaleCoeff_next N k]
    have h := congrArg (fun x => scaleCoeff N (k + 1) * x) (oddSine_next s k)
    linarith only [h]
private noncomputable def scaleSine (N : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, 2 * scaleCoeff N i * oddSine s i
private theorem scaleSine_step (N : ℕ) (s : ℝ) :
    scaleSine (N + 1) s = Real.sin s + Real.cos s ^ 2 * scaleSine N s := by
  have h := scaleCoeff_telescope N N s
  rw [Finset.sum_range_succ (fun i => 2 * scaleCoeff N i * oddSine s i) N,
    scaleCoeff_vanish (le_refl N), scaleCoeff_vanish (Nat.le_succ N)] at h
  have h₀ : oddSine s 0 = Real.sin s := by simp [oddSine]
  simpa only [scaleSine, h₀, mul_zero, zero_mul, add_zero, sub_zero, zero_div] using h
private theorem scaleSine_add (N : ℕ) (s : ℝ) :
    scaleSine (N + 1) s = scaleSine N s + Real.sin s * Real.cos s ^ (2 * N) := by
  induction N with
  | zero => simp [scaleSine_step, show scaleSine 0 s = 0 by simp [scaleSine]]
  | succ N ih =>
    have h := congrArg (fun x => Real.cos s ^ 2 * x) ih
    rw [Nat.mul_succ, pow_add]
    linarith only [h, scaleSine_step N s, scaleSine_step (N + 1) s]
private theorem kernel_sine_deriv (N : ℕ) (s : ℝ) :
    HasDerivAt (scaleKernel N) (-scaleSine N s) s := by
  induction N with
  | zero =>
    rw [show scaleKernel 0 = fun _ => 0 by funext x; simp [scaleKernel]]
    simpa [scaleSine] using (hasDerivAt_const (x := s) (c := (0 : ℝ)))
  | succ N ih =>
    have hn : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have he : -(Real.sin s * Real.cos s ^ (2 * N)) =
        (((2 * N + 1 : ℕ) : ℝ) * Real.cos s ^ (2 * N + 1 - 1) * -Real.sin s) /
          ((2 * N + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hn, Nat.add_sub_cancel]
      ring
    rw [scaleKernel_succ, scaleSine_add, show ∀ a b : ℝ, -(a + b) = -a + -b from
      fun a b => by ring, he]
    exact ih.add (((Real.hasDerivAt_cos s).pow (2 * N + 1)).div_const _)
private noncomputable def scaleCosine (N k : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, scaleWeight N i * Real.cos (((2 * i + 1 : ℕ) : ℝ) * s)
private theorem scaleCosine_deriv (N k : ℕ) (s : ℝ) :
    HasDerivAt (scaleCosine N k)
      (-(∑ i ∈ Finset.range k, 2 * scaleCoeff N i * oddSine s i)) s := by
  induction k with
  | zero =>
    rw [show scaleCosine N 0 = fun _ => 0 by funext x; simp [scaleCosine]]
    simpa using (hasDerivAt_const (x := s) (c := (0 : ℝ)))
  | succ k ih =>
    let m := ((2 * k + 1 : ℕ) : ℝ)
    have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hf : scaleCosine N (k + 1) = fun x =>
        scaleCosine N k x + scaleWeight N k * Real.cos (m * x) := by
      funext x
      exact Finset.sum_range_succ _ k
    have he : -(2 * scaleCoeff N k * oddSine s k) =
        scaleWeight N k * (-Real.sin (m * s) * (m * 1)) := by
      change -(2 * scaleCoeff N k * Real.sin (m * s)) =
        (2 / m * scaleCoeff N k) * (-Real.sin (m * s) * (m * 1))
      calc
        _ = -(2 / m * m * scaleCoeff N k * Real.sin (m * s)) := by
          rw [div_mul_cancel₀ _ hm]
        _ = _ := by ring
    rw [hf, Finset.sum_range_succ, show ∀ a b : ℝ, -(a + b) = -a + -b from
      fun a b => by ring, he]
    exact ih.add ((((hasDerivAt_id' s).const_mul m).cos).const_mul (scaleWeight N k))
private theorem constant_of_zero_deriv {f : ℝ → ℝ} (hd : ∀ s, HasDerivAt f 0 s)
    (a b : ℝ) : f a = f b := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hh (x y : ℝ) (hxy : x < y) : f y = f x := by
    obtain ⟨z, _, he⟩ :=
      exists_hasDerivAt_eq_slope f (fun _ => 0) hxy hc.continuousOn (fun s _ => hd s)
    rw [eq_div_iff (sub_pos.mpr hxy).ne', zero_mul] at he
    exact sub_eq_zero.mp he.symm
  rcases lt_trichotomy a b with h | h | h
  · exact (hh a b h).symm
  · rw [h]
  · exact hh b a h
theorem scaleKernel_expansion (N : ℕ) (s : ℝ) :
    scaleKernel N s =
      ∑ i ∈ Finset.range N, scaleWeight N i * Real.cos (((2 * i + 1 : ℕ) : ℝ) * s) := by
  have hd (x : ℝ) : HasDerivAt (fun t => scaleKernel N t - scaleCosine N N t) 0 x := by
    have h := (kernel_sine_deriv N x).sub (scaleCosine_deriv N N x)
    change HasDerivAt (fun t => scaleKernel N t - scaleCosine N N t)
      (-scaleSine N x - -scaleSine N x) x at h
    rwa [sub_self] at h
  have hz (i : ℕ) : Real.cos (((2 * i + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show ((2 * (i + 1) + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          ((2 * i + 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring, Real.cos_add_pi, ih, neg_zero]
  have h₁ : scaleKernel N (Real.pi / 2) = 0 := by
    unfold scaleKernel
    exact Finset.sum_eq_zero fun j _ => by
      rw [Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _), zero_div]
  have h₂ : scaleCosine N N (Real.pi / 2) = 0 := by simp only [scaleCosine, hz, mul_zero, Finset.sum_const_zero]
  have h := constant_of_zero_deriv hd s (Real.pi / 2)
  change scaleKernel N s - scaleCosine N N s =
    scaleKernel N (Real.pi / 2) - scaleCosine N N (Real.pi / 2) at h
  rw [h₁, h₂, sub_zero] at h
  exact sub_eq_zero.mp h
end SteklovOdd

namespace SteklovOdd
open Filter Set
noncomputable def scaleSlope (N : ℕ) (s : ℝ) : ℝ :=
  s * (1 - Real.cos s ^ (2 * N)) / Real.sin s
private noncomputable def slopeNumerator (N : ℕ) (s : ℝ) : ℝ :=
  (1 - (Real.cos s ^ 2) ^ N) * (Real.sin s - s * Real.cos s) +
    s * Real.cos s * (2 * (N : ℝ) * (Real.cos s ^ 2) ^ (N - 1) * Real.sin s ^ 2)
private theorem hasDerivAt_scaleSlope (N : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    HasDerivAt (scaleSlope N) (slopeNumerator N s / Real.sin s ^ 2) s := by
  have hq : HasDerivAt (fun x => Real.cos x ^ 2) (2 * Real.cos s * -Real.sin s) s := by
    simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      using! (Real.hasDerivAt_cos s).pow 2
  have hpow : HasDerivAt (fun x => 1 - (Real.cos x ^ 2) ^ N)
      (-((N : ℝ) * (Real.cos s ^ 2) ^ (N - 1) * (2 * Real.cos s * -Real.sin s))) s :=
    (hq.pow N).const_sub 1
  have hf : scaleSlope N = fun x => x * (1 - (Real.cos x ^ 2) ^ N) / Real.sin x := by
    funext x
    rw [scaleSlope, pow_mul]
  have hd : slopeNumerator N s =
      (1 * (1 - (Real.cos s ^ 2) ^ N) +
        s * (-((N : ℝ) * (Real.cos s ^ 2) ^ (N - 1) * (2 * Real.cos s * -Real.sin s)))) *
        Real.sin s - s * (1 - (Real.cos s ^ 2) ^ N) * Real.cos s := by
    unfold slopeNumerator
    ring
  rw [hf, hd]
  exact ((hasDerivAt_id' s).mul hpow).div (Real.hasDerivAt_sin s)
    (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
private theorem sine_minus_mul_cos_nonneg {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    0 ≤ Real.sin s - s * Real.cos s := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hs.1
    Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le hs.2.le hx.2.le
  rw [he, Real.sin_zero, sub_zero, sub_zero, le_div_iff₀ hs.1, mul_comm] at h
  exact sub_nonneg.mpr h
private theorem eventually_scale_bound {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) * c ^ (N - 1) + c ^ N ≤ 1 := by
  have hlim := tendsto_self_mul_const_pow_of_lt_one hc.le hu
  have hpos : 0 < (1 - c) * c / 2 := half_pos (mul_pos (sub_pos.mpr hu) hc)
  filter_upwards [(tendsto_order.mp hlim).2 _ hpos, eventually_ge_atTop (1 : ℕ)] with N hN hn
  have hpow : c ^ N ≤ c := by
    simpa only [pow_one] using pow_le_pow_of_le_one hc.le hu.le hn
  have hm : 2 * (N : ℝ) * c ^ (N - 1) ≤ 1 - c := by
    apply le_of_mul_le_mul_right _ hc
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    linarith only [hN]
  linarith only [hm, hpow]
private theorem slopeNumerator_nonneg {b c s : ℝ} {N : ℕ}
    (hb : b < Real.pi) (hs : s ∈ Ioo 0 b) (hc : Real.cos b ^ 2 ≤ c)
    (hN : 2 * (N : ℝ) * c ^ (N - 1) + c ^ N ≤ 1) : 0 ≤ slopeNumerator N s := by
  have hs' : s ∈ Ioo 0 Real.pi := ⟨hs.1, hs.2.trans hb⟩
  have hq := sq_nonneg (Real.cos s)
  have hq₁ : Real.cos s ^ 2 ≤ 1 := by
    linarith only [Real.sin_sq_add_cos_sq s, sq_nonneg (Real.sin s)]
  have hmain := sub_nonneg.mpr (pow_le_one₀ hq hq₁ (n := N))
  have hn : 0 ≤ 2 * (N : ℝ) := mul_nonneg zero_lt_two.le (Nat.cast_nonneg _)
  unfold slopeNumerator
  rcases le_total 0 (Real.cos s) with hp | hp
  · exact add_nonneg (mul_nonneg hmain (sine_minus_mul_cos_nonneg hs'))
      (mul_nonneg (mul_nonneg hs.1.le hp)
        (mul_nonneg (mul_nonneg hn (pow_nonneg hq _)) (sq_nonneg _)))
  have hqb : Real.cos s ^ 2 ≤ c := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hs.1.le hb.le hs.2.le
    have h₂ := pow_le_pow_left₀ (neg_nonneg.mpr hp) (neg_le_neg h) 2
    rw [neg_sq, neg_sq] at h₂
    exact h₂.trans hc
  have hsin : Real.sin s ^ 2 ≤ 1 := by linarith only [Real.sin_sq_add_cos_sq s, hq]
  have hterm : 2 * (N : ℝ) * (Real.cos s ^ 2) ^ (N - 1) * Real.sin s ^ 2 ≤
      1 - (Real.cos s ^ 2) ^ N := by
    have he := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqb (N - 1)) hn)
      hsin (sq_nonneg _) (mul_nonneg hn (pow_nonneg (hq.trans hqb) _))
    rw [mul_one] at he
    linarith only [he, hN, pow_le_pow_left₀ hq hqb N]
  calc
    0 ≤ (1 - (Real.cos s ^ 2) ^ N) * Real.sin s :=
      mul_nonneg hmain (Real.sin_pos_of_pos_of_lt_pi hs'.1 hs'.2).le
    _ = (1 - (Real.cos s ^ 2) ^ N) * (Real.sin s - s * Real.cos s) +
        s * Real.cos s * (1 - (Real.cos s ^ 2) ^ N) := by ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonpos_left hterm (mul_nonpos_of_nonneg_of_nonpos hs.1.le hp))
theorem eventually_monotoneOn_scaleSlope {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) :
    ∀ᶠ N : ℕ in atTop, MonotoneOn (scaleSlope N) (Ioo 0 b) := by
  have hq : Real.cos b ^ 2 < 1 := by
    linarith only [Real.sin_sq_add_cos_sq b,
      pow_pos (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2) 2]
  let c := (1 + Real.cos b ^ 2) / 2
  have hc : 0 < c := by unfold c; linarith only [sq_nonneg (Real.cos b)]
  have hu : c < 1 := by unfold c; linarith only [hq]
  have hl : Real.cos b ^ 2 ≤ c := by unfold c; linarith only [hq]
  filter_upwards [eventually_scale_bound hc hu] with N hN
  have hd (s : ℝ) (hs : s ∈ Ioo 0 b) :
      HasDerivAt (scaleSlope N) (slopeNumerator N s / Real.sin s ^ 2) s :=
    hasDerivAt_scaleSlope N ⟨hs.1, hs.2.trans hb.2⟩
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun s => slopeNumerator N s / Real.sin s ^ 2) (convex_Ioo _ _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  exact div_nonneg (slopeNumerator_nonneg hb.2 (interior_subset hs) hl hN) (sq_nonneg _)
end SteklovOdd

namespace SteklovOdd
open Filter Set
noncomputable def scaleFold (N : ℕ) (t s : ℝ) : ℝ :=
  scaleKernel N (Real.pi * t / 2 * s)
theorem continuous_scaleFold (N : ℕ) (t : ℝ) : Continuous (scaleFold N t) := by
  have hc : Continuous (fun s : ℝ => Real.cos (Real.pi * t / 2 * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  unfold scaleFold scaleKernel
  exact continuous_finsetSum _ fun j _ => (hc.pow (2 * j + 1)).div_const _
private theorem scaleArg_lt {t b s : ℝ} (ht : t ∈ Ioo 0 b) (hs : s ≤ 2) :
    Real.pi * t / 2 * s < Real.pi * b := by
  have ha := half_pos (mul_pos Real.pi_pos ht.1)
  have h := mul_le_mul_of_nonneg_left hs ha.le
  linarith only [h, mul_lt_mul_of_pos_left ht.2 Real.pi_pos]
private theorem scaleArg_mem {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : s ∈ Icc 0 2) :
    Real.pi * t / 2 * s ∈ Icc 0 Real.pi := by
  have hu := scaleArg_lt ht hs.2
  rw [mul_one] at hu
  exact ⟨mul_nonneg (half_pos (mul_pos Real.pi_pos ht.1)).le hs.1, hu.le⟩
private theorem scaleArg_le {t u s : ℝ} (htu : t ≤ u) (hs : 0 ≤ s) :
    Real.pi * t / 2 * s ≤ Real.pi * u / 2 * s :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left htu Real.pi_pos.le) zero_lt_two.le) hs
theorem antitoneOn_scaleFold (N : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    AntitoneOn (scaleFold N t) (Icc 0 2) := by
  intro x hx y hy hxy
  exact scaleKernel_antitoneOn N (scaleArg_mem ht hx) (scaleArg_mem ht hy)
    (mul_le_mul_of_nonneg_left hxy (half_pos (mul_pos Real.pi_pos ht.1)).le)
theorem scaleFold_le (N : ℕ) {t u s : ℝ} (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (htu : t ≤ u) (hs : s ∈ Icc 0 2) : scaleFold N u s ≤ scaleFold N t s :=
  scaleKernel_antitoneOn N (scaleArg_mem ht hs) (scaleArg_mem hu hs) (scaleArg_le htu hs.1)
private theorem hasDerivAt_scaleFold (N : ℕ) {t s : ℝ} (hs : 0 < s)
    (ha : Real.pi * t / 2 * s ∈ Ioo 0 Real.pi) :
    HasDerivAt (scaleFold N t) (-scaleSlope N (Real.pi * t / 2 * s) / s) s := by
  let a := Real.pi * t / 2
  have hlin : HasDerivAt (fun x : ℝ => a * x) a s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul a
  have he : -scaleSlope N (a * s) / s =
      (-(1 - Real.cos (a * s) ^ (2 * N)) / Real.sin (a * s)) * a := by
    rw [div_eq_iff hs.ne', scaleSlope]
    ring
  change HasDerivAt (scaleFold N t) (-scaleSlope N (a * s) / s) s
  rw [he]
  exact (hasDerivAt_scaleKernel N ha).comp s hlin
theorem eventually_scaleFold_gap {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ Ioo (0 : ℝ) b, ∀ u ∈ Ioo (0 : ℝ) b, t ≤ u →
      AntitoneOn (fun s => scaleFold N u s - scaleFold N t s) (Icc (0 : ℝ) 2) := by
  have hb' : Real.pi * b ∈ Ioo 0 Real.pi :=
    ⟨mul_pos Real.pi_pos hb.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hb.2 Real.pi_pos⟩
  filter_upwards [eventually_monotoneOn_scaleSlope hb'] with N hN
  intro t ht u hu htu
  have hm {v s : ℝ} (hv : v ∈ Ioo 0 b) (hs : s ∈ Ioo 0 2) :
      Real.pi * v / 2 * s ∈ Ioo 0 (Real.pi * b) :=
    ⟨mul_pos (half_pos (mul_pos Real.pi_pos hv.1)) hs.1, scaleArg_lt hv hs.2.le⟩
  have hd {v s : ℝ} (hv : v ∈ Ioo 0 b) (hs : s ∈ Ioo 0 2) :
      HasDerivAt (scaleFold N v) (-scaleSlope N (Real.pi * v / 2 * s) / s) s :=
    hasDerivAt_scaleFold N hs.1 ⟨(hm hv hs).1, (hm hv hs).2.trans hb'.2⟩
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun s => -scaleSlope N (Real.pi * u / 2 * s) / s -
      -scaleSlope N (Real.pi * t / 2 * s) / s) (convex_Icc _ _)
    ((continuous_scaleFold N u).sub (continuous_scaleFold N t)).continuousOn ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    exact ((hd hu hs).sub (hd ht hs)).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have h := hN (hm ht hs) (hm hu hs) (scaleArg_le htu hs.1.le)
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hs.1.le)
private theorem scaleKernel_pair (N : ℕ) (hN : 0 < N) {p q : ℝ}
    (hpq : 0 ≤ Real.cos p + Real.cos q) :
    Real.cos p + Real.cos q ≤ scaleKernel N p + scaleKernel N q := by
  induction N with
  | zero => exact (Nat.not_lt_zero _ hN).elim
  | succ N ih =>
    by_cases hz : N = 0
    · subst N
      simp [scaleKernel]
    have ho : Odd (2 * N + 1) := ⟨N, rfl⟩
    have h := ho.pow_le_pow.mpr (show -Real.cos p ≤ Real.cos q by linarith only [hpq])
    rw [ho.neg_pow] at h
    have hsum : 0 ≤ Real.cos p ^ (2 * N + 1) + Real.cos q ^ (2 * N + 1) := by
      linarith only [h]
    rw [scaleKernel_succ, add_add_add_comm, ← add_div]
    exact (ih (Nat.pos_of_ne_zero hz)).trans
      (le_add_of_nonneg_right (div_nonneg hsum (Nat.cast_nonneg _)))
theorem scaleFold_pos (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ε ≤ scaleFold N t |x - y| + scaleFold N t |x + y| := by
  let a := Real.pi * t / 2
  have ha : 0 < a := half_pos (mul_pos Real.pi_pos ht.1)
  have hu : a < Real.pi / 2 := by
    unfold a
    linarith only [mul_lt_mul_of_pos_left ht.2 Real.pi_pos]
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans ha, hu⟩
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Real.cos a ≤ Real.cos (a * x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ha.le hx.1)
      (by linarith only [hu, Real.pi_pos]) (by simpa using mul_le_mul_of_nonneg_left hx.2 ha.le)
  have he (z : ℝ) : Real.cos (a * |z|) = Real.cos (a * z) := by
    rw [show a * |z| = |a * z| by rw [abs_mul, abs_of_nonneg ha.le], Real.cos_abs]
  have hε := mul_pos zero_lt_two (pow_pos hc 2)
  refine ⟨2 * Real.cos a ^ 2, hε, ?_⟩
  intro x hx y hy
  have h : 2 * Real.cos a ^ 2 ≤ Real.cos (a * |x - y|) + Real.cos (a * |x + y|) := by
    calc
      _ = 2 * (Real.cos a * Real.cos a) := by rw [pow_two]
      _ ≤ 2 * (Real.cos (a * x) * Real.cos (a * y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hl x hx) (hl y hy) hc.le
          (hc.le.trans (hl x hx))) zero_lt_two.le
      _ = _ := by rw [he, he, mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring
  exact h.trans (scaleKernel_pair N hN (hε.le.trans h))
end SteklovOdd

namespace SteklovOdd
noncomputable def scaleFeature (N : ℕ) : C(ℝ, EuclideanSpace ℝ (Fin N)) := by
  let f (s : ℝ) (i : Fin N) :=
    Real.sqrt (2 * scaleWeight N i.val) * Real.cos (((2 * i.val + 1 : ℕ) : ℝ) * s)
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact ⟨fun s => WithLp.toLp 2 (f s),
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin N => ℝ)).comp hf⟩
theorem scaleFeature_apply (N : ℕ) (s : ℝ) (i : Fin N) :
    scaleFeature N s i =
      Real.sqrt (2 * scaleWeight N i.val) * Real.cos (((2 * i.val + 1 : ℕ) : ℝ) * s) := rfl
theorem scaleFeature_eval {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    inner ℝ c (scaleFeature N s) = ∑ i : Fin N,
      c i * Real.sqrt (2 * scaleWeight N i.val) * Real.cos (((2 * i.val + 1 : ℕ) : ℝ) * s) := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, scaleFeature_apply, mul_assoc]
private theorem scaleFeature_term {w : ℝ} (hw : 0 ≤ w) (n a x y : ℝ) :
    Real.sqrt (2 * w) * Real.cos (n * (a * x)) * Real.sqrt (2 * w) * Real.cos (n * (a * y)) =
      w * Real.cos (n * (a * |x - y|)) + w * Real.cos (n * (a * |x + y|)) := by
  have he (z : ℝ) : Real.cos (n * (a * |z|)) = Real.cos (n * (a * z)) := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, mul_neg, Real.cos_neg]
  calc
    _ = Real.sqrt (2 * w) ^ 2 * Real.cos (n * (a * x)) * Real.cos (n * (a * y)) := by ring
    _ = _ := by
      rw [Real.sq_sqrt (mul_nonneg zero_lt_two.le hw), he, he, mul_sub a x y, mul_add a x y,
        mul_sub n, mul_add n, Real.cos_sub, Real.cos_add]
      ring
theorem scaleFeature_gram (N : ℕ) (t x y : ℝ) :
    inner ℝ (scaleFeature N (Real.pi * t / 2 * x)) (scaleFeature N (Real.pi * t / 2 * y)) =
      scaleFold N t |x - y| + scaleFold N t |x + y| := by
  rw [scaleFeature_eval]
  simp only [scaleFeature_apply, scaleFold, scaleKernel_expansion]
  rw [← Finset.sum_add_distrib, Finset.sum_range]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact scaleFeature_term (scaleWeight_nonneg N i.val) _ _ _ _
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem scaleFeature_eval_baseMode {N : ℕ} (c : EuclideanSpace ℝ (Fin N))
    {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N)
    (ha : ∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) (s : ℝ) :
    inner ℝ c (scaleFeature N s) = trigEval (baseMode 1 a) s := by
  have h : trigEval (baseMode 1 a) s =
      ∑ i : Fin N, a i.val * Real.cos ((modeFreq 1 i.val : ℝ) * s) := by
    rw [eval_baseMode]
    exact (Finsupp.sum_of_support_subset a hs (fun j u => u * Real.cos ((modeFreq 1 j : ℝ) * s))
      (fun _ _ => zero_mul _)).trans
      (Finset.sum_range (n := N) (fun j => a j * Real.cos ((modeFreq 1 j : ℝ) * s)))
  rw [scaleFeature_eval, h]
  simp only [ha, modeFreq, Nat.mul_one]
private theorem baseMode_quarter_mass {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs t 2) (baseMode 1 a) =
      4 * (∫ s in (0 : ℝ)..(Real.pi * t / 2), (trigEval (baseMode 1 a) s) ^ 2) := by
  let f (s : ℝ) := (trigEval (baseMode 1 a) s) ^ 2
  have hc : Continuous f :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hp : Function.Periodic f Real.pi := by
    intro s
    have h := eval_baseMode_anti Nat.one_pos a s
    rw [Nat.mul_one, Nat.cast_ofNat, show 2 * Real.pi / 2 = Real.pi by ring] at h
    simp only [f, h, neg_sq]
  have he (s : ℝ) : f (-s) = f s := by
    simp only [f, eval_baseMode, mul_neg, Real.cos_neg]
  have hm : (∫ s in -(Real.pi * t / 2)..0, f s) = ∫ s in (0 : ℝ)..(Real.pi * t / 2), f s := by
    have h := intervalIntegral.integral_comp_neg f (a := 0) (b := Real.pi * t / 2)
    simp only [he, neg_zero] at h
    exact h.symm
  change (∫ s in symArcs t 2, f s) = 4 * (∫ s in (0 : ℝ)..(Real.pi * t / 2), f s)
  rw [two_arc_window_integral ht hc hp, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), hm]
  ring
theorem scaleFeature_mass {N : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (c : EuclideanSpace ℝ (Fin N)) {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N)
    (ha : ∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) :
    (∫ s in (0 : ℝ)..(Real.pi * t / 2), (inner ℝ c (scaleFeature N s)) ^ 2) / Real.pi =
      bdryL2 (symArcs t 2) (baseMode 1 a) / (4 * Real.pi) := by
  simp only [scaleFeature_eval_baseMode c hs ha, baseMode_quarter_mass ht]
  rw [div_eq_div_iff Real.pi_pos.ne' (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne']
  ring
end SteklovOdd

namespace SteklovOdd
open Filter OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem scaleFeature_norm_sq {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) :
    ‖c‖ ^ 2 = ∑ i : Fin N, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply, pow_two]
private theorem scaleEnergy_term (N i : ℕ) (x : ℝ) :
    (2 * (i : ℝ) + 1) * (x * Real.sqrt (2 * scaleWeight N i)) ^ 2 =
      4 * (scaleCoeff N i * x ^ 2) := by
  have hn : 2 * (i : ℝ) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg zero_lt_two.le (Nat.cast_nonneg _)) zero_lt_one).ne'
  have hw : (2 * (i : ℝ) + 1) * scaleWeight N i = 2 * scaleCoeff N i := by
    simp only [scaleWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [← mul_assoc, mul_comm (2 * (i : ℝ) + 1) (2 / (2 * (i : ℝ) + 1)),
      div_mul_cancel₀ _ hn]
  rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_lt_two.le (scaleWeight_nonneg N i))]
  calc
    _ = 2 * ((2 * (i : ℝ) + 1) * scaleWeight N i) * x ^ 2 := by ring
    _ = _ := by rw [hw]; ring
theorem scaleFeature_energy {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) {a : ℕ →₀ ℝ}
    (hs : a.support ⊆ Finset.range N)
    (ha : ∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) :
    dirichletEnergy (baseMode 1 a) =
      4 * Real.pi * ∑ i : Fin N, scaleCoeff N i.val * (c i) ^ 2 := by
  rw [band_energy_eq_matrixEnergy hs, matrixEnergy]
  simp only [ha, scaleEnergy_term, ← Finset.mul_sum]
  ring
theorem scaleFeature_energy_le {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) {a : ℕ →₀ ℝ}
    (hs : a.support ⊆ Finset.range N)
    (ha : ∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) :
    dirichletEnergy (baseMode 1 a) ≤ 4 * Real.pi * ‖c‖ ^ 2 := by
  rw [scaleFeature_energy c hs ha, scaleFeature_norm_sq]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
  refine Finset.sum_le_sum ?_
  intro i _
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (scaleCoeff_bounds N i.val).2 (sq_nonneg (c i))
theorem eventually_scaleFeature_energy (a : ℕ →₀ ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ N : ℕ in atTop, ∃ c : EuclideanSpace ℝ (Fin N), a.support ⊆ Finset.range N ∧
      (∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) ∧
      r * (4 * Real.pi * ‖c‖ ^ 2) ≤ dirichletEnergy (baseMode 1 a) := by
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ∈ a.support, i < N ∧ r < scaleCoeff N i :=
    (eventually_all_finset a.support).2 fun i _ =>
      (eventually_gt_atTop i).and ((tendsto_order.mp (tendsto_scaleCoeff i)).1 r hr1)
  filter_upwards [he] with N hN
  have hs : a.support ⊆ Finset.range N := fun i hi => Finset.mem_range.mpr (hN i hi).1
  let c : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2
    (fun i : Fin N => a i.val / Real.sqrt (2 * scaleWeight N i.val))
  have hc (i : Fin N) : c i = a i.val / Real.sqrt (2 * scaleWeight N i.val) := rfl
  have ha (i : Fin N) : a i.val = c i * Real.sqrt (2 * scaleWeight N i.val) := by
    rw [hc]
    by_cases hi : i.val ∈ a.support
    · have hp : 0 < scaleWeight N i.val := by
        unfold scaleWeight
        exact mul_pos (div_pos zero_lt_two (Nat.cast_pos.mpr (Nat.succ_pos _)))
          (hr.trans (hN i.val hi).2)
      exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos zero_lt_two hp)).ne').symm
    · rw [Finsupp.notMem_support_iff.mp hi, zero_div, zero_mul]
  refine ⟨c, hs, ha, ?_⟩
  rw [scaleFeature_energy c hs ha, scaleFeature_norm_sq, mul_left_comm r (4 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hi : i.val ∈ a.support
  · exact mul_le_mul_of_nonneg_right (hN i.val hi).2.le (sq_nonneg _)
  · simp [hc, Finsupp.notMem_support_iff.mp hi]
end SteklovOdd

namespace SteklovOdd
open Set Filter
noncomputable def scaleProfile (N : ℕ) := featureProfile (scaleFeature N)
theorem scaleFeature_model {N : ℕ} (hN : 0 < N) :
    FeatureModel (scaleFeature N) (scaleFold N) := by
  constructor
  · intro t ht
    exact ⟨continuous_scaleFold N t, antitoneOn_scaleFold N ht, scaleFold_pos N hN ht⟩
  · intro t _
    exact featureA_fold _ _ (fun x _ y _ => scaleFeature_gram N t x y)
theorem scaleProfile_pos {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < scaleProfile N t := by
  obtain ⟨_, _, _, _, U, hU, _⟩ := (scaleFeature_model hN).maximizer ht
  unfold scaleProfile
  rw [hU]
  exact mul_pos (half_pos ht.1) U.hp
theorem eventually_concaveOn_scaleProfile {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∀ᶠ N : ℕ in atTop, ConcaveOn ℝ (Ioo 0 b) (scaleProfile N) := by
  filter_upwards [eventually_gt_atTop 0, eventually_scaleFold_gap hb] with N hN hg
  have hm := scaleFeature_model hN
  exact concaveOn_of_fold_contacts hb.2.le hm.good
    (fun _ ht _ hu htu _ hs => scaleFold_le N ht hu htu hs) hg hm.monotone hm.contact
end SteklovOdd

namespace SteklovOdd
open Set Filter OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem scaleProfile_le_oddCosRecip {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    scaleProfile N t ≤ oddCosRecip t := by
  obtain ⟨c, hc, he, _⟩ := (scaleFeature_model hN).maximizer ht
  obtain ⟨a, hs, ha⟩ := exists_band_extension
    (fun i : Fin N => c i * Real.sqrt (2 * scaleWeight N i.val))
  have hm := scaleFeature_mass ht c hs (fun i => congrFun ha i)
  have hE := scaleFeature_energy_le c hs (fun i => congrFun ha i)
  rw [hc, one_pow, mul_one] at hE
  unfold scaleProfile
  rw [← he, featureTrial, hm, div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
  exact (mass_le_oddCosRecip ht a).trans
    (mul_le_mul_of_nonneg_left hE (oddCosRecip_bounds ht).1.le)
theorem eventually_trial_le_scaleProfile {t : ℝ} (ht : t ∈ Ioo 0 1) (a : ℕ →₀ ℝ)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ N : ℕ in atTop, r * bandRatio t a ≤ scaleProfile N t := by
  filter_upwards [eventually_gt_atTop 0, eventually_scaleFeature_energy a hr hr1]
    with N hN h
  obtain ⟨c, hs, ha, hE⟩ := h
  have hp := scaleProfile_pos hN ht
  have htrial := (scaleFeature_model hN).trial_le ht c
  rw [featureTrial, scaleFeature_mass ht c hs ha,
    div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)] at htrial
  change _ ≤ scaleProfile N t * ‖c‖ ^ 2 * (4 * Real.pi) at htrial
  rw [mul_comm, ← le_div_iff₀ hr]
  apply bandRatio_le (div_nonneg hp.le hr.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  calc
    _ ≤ scaleProfile N t * ‖c‖ ^ 2 * (4 * Real.pi) * r :=
      mul_le_mul_of_nonneg_right htrial hr.le
    _ = scaleProfile N t * (r * (4 * Real.pi * ‖c‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE hp.le
theorem tendsto_scaleProfile {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun N => scaleProfile N t) atTop (nhds (oddCosRecip t)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro z hz
    have hz' := max_lt hz (oddCosRecip_bounds ht).1
    obtain ⟨M, hM⟩ := ((tendsto_order.mp (tendsto_bandProfile ht)).1 _ hz').exists
    obtain ⟨q, ⟨a, _, rfl⟩, hq⟩ := exists_lt_of_lt_csSup (bandValues_nonempty M t) hM
    have hq0 : 0 < bandRatio t a := (le_max_right z 0).trans_lt hq
    have hlt : max z 0 / bandRatio t a < 1 := (div_lt_iff₀ hq0).mpr (by rwa [one_mul])
    obtain ⟨r, hr, hr1⟩ := exists_between hlt
    have hr0 := (div_nonneg (le_max_right z 0) hq0.le).trans_lt hr
    filter_upwards [eventually_trial_le_scaleProfile ht a hr0 hr1] with N hN
    exact ((le_max_left z 0).trans_lt ((div_lt_iff₀ hq0).mp hr)).trans_le hN
  · intro z hz
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (scaleProfile_le_oddCosRecip hN ht).trans_lt hz
end SteklovOdd

namespace SteklovOdd
open Set
theorem affine_support_of_concave {F : ℝ → ℝ} {a : ℝ}
    (hc : ConcaveOn ℝ (Icc 0 1) F) (h0 : F 0 = 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (h1 : F a ≤ F 1) :
    ∃ d s : ℝ, 0 ≤ d ∧ 0 ≤ s ∧ d + s * a = F a ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F t ≤ d + s * t := by
  let S : Set ℝ := {m | ∃ t ∈ Icc (0 : ℝ) 1, a < t ∧ m = (F t - F a) / (t - a)}
  have hone : (F 1 - F a) / (1 - a) ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, ha.2, rfl⟩
  have bound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxa : x < a) :
      ∀ m ∈ S, m ≤ (F a - F x) / (a - x) := by
    rintro m ⟨t, ht, hat, rfl⟩
    exact hc.slope_anti_adjacent hx ht hxa hat
  have hbd : BddAbove S := ⟨_, bound 0 ⟨le_rfl, zero_le_one⟩ ha.1⟩
  let s := sSup S
  have hs : 0 ≤ s := (div_nonneg (sub_nonneg.mpr h1)
    (sub_nonneg.mpr ha.2.le)).trans (le_csSup hbd hone)
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxa : x < a) :
      s * (a - x) ≤ F a - F x :=
    (le_div_iff₀ (sub_pos.mpr hxa)).mp (csSup_le ⟨_, hone⟩ (bound x hx hxa))
  refine ⟨F a - s * a, s, ?_, hs, sub_add_cancel _ _, ?_⟩
  · have h := hl 0 ⟨le_rfl, zero_le_one⟩ ha.1
    rw [h0, sub_zero, sub_zero] at h
    exact sub_nonneg.mpr h
  · intro t ht
    rcases lt_trichotomy t a with h | h | h
    · have h' := hl t ht h
      rw [mul_sub] at h'
      linarith only [h']
    · rw [h, sub_add_cancel]
    · have h' : (F t - F a) / (t - a) ≤ s :=
        le_csSup hbd (show _ ∈ S from ⟨t, ht, h, rfl⟩)
      have hr := (div_le_iff₀ (sub_pos.mpr h)).mp h'
      rw [mul_sub] at hr
      linarith only [hr]
theorem div_le_of_larger_denominators {A q B : ℝ} (ha : 0 < A) (hq : 0 < q)
    (h : ∀ y : ℝ, q < y → A / y ≤ B) : A / q ≤ B := by
  have hb : 0 < B := (div_pos ha (add_pos hq one_pos)).trans_le
    (h (q + 1) (lt_add_of_pos_right _ one_pos))
  apply le_of_not_gt
  intro hlt
  have hq' : q < A / B := (lt_div_iff₀ hb).mpr (by
    rw [mul_comm]
    exact (lt_div_iff₀ hq).mp hlt)
  obtain ⟨y, hy, hy'⟩ := exists_between hq'
  have hyB := (lt_div_iff₀ hb).mp hy'
  rw [mul_comm] at hyB
  exact (not_lt_of_ge ((div_le_iff₀ (hq.trans hy)).mp (h y hy))) hyB
end SteklovOdd

namespace SteklovOdd
open Set
private theorem right_endpoint_slope
    (hc : ConcaveOn ℝ (Ioo 0 1) oddCosRecip)
    {x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hz : z ≤ 1) (hxy : x < y) (hyz : y < z) :
    (oddCosRecip z - oddCosRecip y) / (z - y) ≤
      (oddCosRecip y - oddCosRecip x) / (y - x) := by
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxy, hyz.trans_le hz⟩
  rcases hz.lt_or_eq with h | rfl
  · exact hc.slope_anti_adjacent hx ⟨hy.1.trans hyz, h⟩ hxy hyz
  let s := (oddCosRecip y - oddCosRecip x) / (y - x)
  have hs : 0 ≤ s := div_nonneg
    (sub_nonneg.mpr (oddCosRecip_monotone ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy.le))
    (sub_nonneg.mpr hxy.le)
  rw [oddCosRecip_one, div_le_iff₀ (sub_pos.mpr hyz)]
  change 1 - oddCosRecip y ≤ s * (1 - y)
  apply le_of_not_gt
  intro hlt
  have hmax : max y (oddCosRecip y + s * (1 - y)) < 1 :=
    max_lt hyz (by linarith only [hlt])
  obtain ⟨t, hmt, ht⟩ := exists_between hmax
  obtain ⟨hyt, hlow⟩ := max_lt_iff.mp hmt
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.trans hyt, ht⟩
  have hu : oddCosRecip t - oddCosRecip y ≤ s * (t - y) :=
    (div_le_iff₀ (sub_pos.mpr hyt)).mp (hc.slope_anti_adjacent hx ht' hxy hyt)
  have hm : s * (t - y) ≤ s * (1 - y) :=
    mul_le_mul_of_nonneg_left (by linarith only [ht]) hs
  linarith only [hu, hm, hlow, lt_oddCosRecip ht']
theorem oddCosRecip_concaveOn_closed
    (hc : ConcaveOn ℝ (Ioo 0 1) oddCosRecip) :
    ConcaveOn ℝ (Icc 0 1) oddCosRecip := by
  apply concaveOn_of_slope_anti_adjacent (convex_Icc 0 1)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
  rcases hx.1.lt_or_eq with h | h
  · exact right_endpoint_slope hc ⟨h, hxy.trans hy.2⟩ hz.2 hxy hyz
  rw [← h, oddCosRecip_zero, sub_zero, sub_zero]
  let s := (oddCosRecip z - oddCosRecip y) / (z - y)
  change s ≤ oddCosRecip y / y
  apply le_of_not_gt
  intro hlt
  have hp := (oddCosRecip_bounds hy).1
  have hs := (div_pos hp hy.1).trans hlt
  have hd : oddCosRecip y / s < y := by
    rw [div_lt_iff₀ hs, mul_comm]
    exact (div_lt_iff₀ hy.1).mp hlt
  obtain ⟨u, hlu, huy⟩ := exists_between hd
  have hu := (div_pos hp hs).trans hlu
  have ht : y - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr huy, (sub_lt_self _ hu).trans hy.2⟩
  have hty := sub_lt_self y hu
  have hb : s * (y - (y - u)) ≤ oddCosRecip y - oddCosRecip (y - u) :=
    (le_div_iff₀ (sub_pos.mpr hty)).mp (right_endpoint_slope hc ht hz.2 hty hyz)
  rw [sub_sub_cancel, mul_comm] at hb
  exact (not_lt_of_ge (hb.trans (sub_le_self _ (oddCosRecip_bounds ht).1.le)))
    ((div_lt_iff₀ hs).mp hlu)
end SteklovOdd

namespace SteklovOdd
theorem oddCosRecip_concave_interior :
    ConcaveOn ℝ (Set.Ioo 0 1) oddCosRecip := by
  apply concaveOn_of_slope_anti_adjacent (convex_Ioo 0 1)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  obtain ⟨b, hzb, hb⟩ := exists_between hz.2
  have h := eventually_concaveOn_scaleProfile (b := b) ⟨hz.1.trans hzb, hb⟩
  have tx := tendsto_scaleProfile hx
  have ty := tendsto_scaleProfile hy
  have tz := tendsto_scaleProfile hz
  apply le_of_tendsto_of_tendsto ((tz.sub ty).div_const (z - y)) ((ty.sub tx).div_const (y - x))
  filter_upwards [h] with N hN
  exact hN.slope_anti_adjacent ⟨hx.1, hxy.trans (hyz.trans hzb)⟩ ⟨hz.1, hzb⟩ hxy hyz
theorem oddCosRecip_concave_closed : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip :=
  oddCosRecip_concaveOn_closed oddCosRecip_concave_interior
end SteklovOdd

namespace SteklovOdd
private theorem pair_third_mem : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩
private theorem pair_three_fifths_mem : (3 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩
theorem pair_small_rate {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : t ≤ 1 / 3) :
    2 * t ≤ oddCosRecip t := by
  have ha : 0 ≤ 1 - 3 * t := by linarith only [hs]
  have hb : 0 ≤ 3 * t := by linarith only [ht.1]
  have h := oddCosRecip_concave_closed.2 ⟨le_rfl, zero_le_one⟩ pair_third_mem ha hb (by ring)
  simp only [smul_eq_mul, oddCosRecip_zero, mul_zero, zero_add] at h
  rw [show 3 * t * (1 / 3) = t by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_left pair_anchor_third.1 hb]
theorem pair_middle_rate {t : ℝ} (ha : 1 / 3 ≤ t) (hb : t ≤ 3 / 5) :
    Real.pi * t + 1 ≤ Real.pi * oddCosRecip t ∧
      1 + 3 * Real.pi / 8 ≤ Real.pi * oddCosRecip t := by
  constructor
  · have hl : Real.pi * (1 / 3) + 1 ≤ Real.pi * oddCosRecip (1 / 3) := by
      linarith only [pair_anchor_third.2, Real.pi_pos]
    have hu : 0 ≤ (9 - 15 * t) / 4 := by linarith only [hb]
    have hv : 0 ≤ (15 * t - 5) / 4 := by linarith only [ha]
    have h := oddCosRecip_concave_closed.2 pair_third_mem pair_three_fifths_mem hu hv (by ring)
    simp only [smul_eq_mul] at h
    rw [show (9 - 15 * t) / 4 * (1 / 3) + (15 * t - 5) / 4 * (3 / 5) = t by ring] at h
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hl hu, mul_le_mul_of_nonneg_left pair_anchor_three_fifths.1 hv]
  · have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨pair_third_mem.1.trans ha, hb.trans pair_three_fifths_mem.2⟩
    exact pair_anchor_third.2.trans
      (mul_le_mul_of_nonneg_left (oddCosRecip_monotone pair_third_mem ht ha) Real.pi_pos.le)
theorem pair_large_rate {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : 3 / 5 ≤ t) :
    11 / 12 ≤ oddCosRecip t :=
  pair_anchor_three_fifths.2.trans
    (oddCosRecip_monotone pair_three_fifths_mem ⟨ht.1.le, ht.2.le⟩ hs)
end SteklovOdd

namespace SteklovOdd
theorem continuous_pairWave (a b : ℝ) : Continuous (pairWave a b) :=
  (continuous_const.mul Real.continuous_cos).add
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
theorem excess_pair_fold (t b q : ℝ) :
    excessCost (pairWave 1 b) t 0 q = q * (Real.pi*t) +
      ∫ x in (0 : ℝ)..(Real.pi/2), max ((Real.cos x + b*Real.cos (2*x))^2-q) 0 +
        max ((Real.cos x - b*Real.cos (2*x))^2-q) 0 := by
  let g (x : ℝ) := max ((pairWave 1 b x)^2 - q) 0
  have hg : Continuous g := (((continuous_pairWave 1 b).pow 2).sub continuous_const).max
    continuous_const
  have hr : Continuous (fun x => g (Real.pi - x)) := hg.comp (continuous_const.sub continuous_id)
  have he (x : ℝ) : pairWave 1 b (Real.pi-x) = -(Real.cos x - b*Real.cos (2*x)) := by
    rw [pairWave, Real.cos_pi_sub, mul_sub, Real.cos_two_pi_sub]
    ring
  have hf : (∫ x in (0 : ℝ)..Real.pi, g x) =
      ∫ x in (0 : ℝ)..Real.pi/2, g x + g (Real.pi-x) := by
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left g, sub_zero,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  simp only [excessCost, sub_zero]
  apply congrArg (fun z => q * (Real.pi*t) + z)
  refine hf.trans ?_
  apply intervalIntegral.integral_congr
  intro x _
  simp only [g, he, neg_sq]
  simp only [pairWave, one_mul]
end SteklovOdd

namespace SteklovOdd
open Set
theorem pair_oscillation (b x y : ℝ) :
    (pairWave 1 b x - pairWave 1 b y)^2 ≤ 4 * (1 + 2*b^2) := by
  let z := Real.cos x
  let w := Real.cos y
  let s := |z+w|
  have hz := abs_le.mp (Real.abs_cos_le_one x)
  have hw := abs_le.mp (Real.abs_cos_le_one y)
  have hs : |z-w| + s ≤ 2 := by
    unfold s z w
    apply le_sub_iff_add_le.mp
    apply abs_le.mpr
    constructor
    · rw [neg_sub, sub_le_iff_le_add]
      exact abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hw.2]⟩
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      exact abs_le.mpr ⟨by linarith only [hw.1], by linarith only [hz.2]⟩
  have hr : |z-w| ≤ 2-s := le_sub_iff_add_le.mpr hs
  have hh : (2-s)^2 * (1+2*s^2) ≤ 4 := by
    have hu := (abs_nonneg _).trans hr
    have hp : 0 ≤ s := abs_nonneg _
    linarith only [sq_nonneg s, mul_nonneg (mul_nonneg hp hu) (sq_nonneg (1-s))]
  have hc : (1+2*b*(z+w))^2 ≤ (1+2*b^2)*(1+2*s^2) := by
    unfold s
    rw [sq_abs]
    linarith only [sq_nonneg (b - (z+w))]
  have hb : 0 ≤ 1 + 2*b^2 := by linarith only [sq_nonneg b]
  have he : pairWave 1 b x - pairWave 1 b y = (z-w)*(1+2*b*(z+w)) := by
    unfold pairWave z w
    rw [Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hd := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hd
  rw [he, mul_pow]
  calc
    _ ≤ (2-s)^2 * ((1+2*b^2)*(1+2*s^2)) := mul_le_mul hd hc (sq_nonneg _) (sq_nonneg _)
    _ = (2-s)^2 * (1+2*s^2) * (1+2*b^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hb
theorem pair_center (b : ℝ) :
    ∃ d : ℝ, ∀ x ∈ Icc (0 : ℝ) Real.pi, (pairWave 1 b x - d)^2 ≤ 1 + 2*b^2 := by
  have hc := (continuous_pairWave 1 b).continuousOn (s := Icc (0 : ℝ) Real.pi)
  have hn := Set.nonempty_Icc.mpr Real.pi_pos.le
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn hn hc
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMinOn hn hc
  refine ⟨(pairWave 1 b x + pairWave 1 b y)/2, ?_⟩
  intro u hu
  have hl : pairWave 1 b y ≤ pairWave 1 b u := hy hu
  have hh : pairWave 1 b u ≤ pairWave 1 b x := hx hu
  linarith only [pair_oscillation b x y, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
theorem pair_small (t b : ℝ) (hr : 2*t ≤ oddCosRecip t) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (pairWave 1 b) t d q ≤ oddCosRecip t * (Real.pi / 2 * (1 + 2*b^2)) := by
  obtain ⟨d,hd⟩ := pair_center b
  let B := 1 + 2*b^2
  have hb : 0 ≤ B := by unfold B; linarith only [sq_nonneg b]
  refine ⟨d, B, hb, ?_⟩
  have hz : (∫ x in (0 : ℝ)..Real.pi, max ((pairWave 1 b x - d)^2 - B) 0) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le Real.pi_pos.le] at hx
        exact max_eq_right (sub_nonpos.mpr (hd x hx))
      _ = 0 := by simp
  rw [excessCost, hz, add_zero]
  exact (show B * (Real.pi*t) = 2*t * (Real.pi/2 * B) by ring).le.trans
    (mul_le_mul_of_nonneg_right hr (mul_nonneg Real.pi_div_two_pos.le hb))
end SteklovOdd

namespace SteklovOdd
noncomputable def pairMiddleValue (b x : ℝ) : ℝ :=
  max ((Real.cos x + b * Real.cos (2 * x)) ^ 2 - 1 / 2) 0 +
    max ((Real.cos x - b * Real.cos (2 * x)) ^ 2 - 1 / 2) 0
private theorem pair_max_add_le {p q A : ℝ} (hz : 0 ≤ A) (hp : p ≤ A)
    (hq : q ≤ A) (hs : p + q ≤ A) : max p 0 + max q 0 ≤ A := by
  rcases le_total p 0 with h | h
  · rw [max_eq_right h, zero_add]
    exact max_le hq hz
  rw [max_eq_left h]
  rcases le_total q 0 with h' | h'
  · rw [max_eq_right h', add_zero]
    exact hp
  rw [max_eq_left h']
  exact hs
private theorem pair_middle_factors (b y r : ℝ) (he : r = 2 * y ^ 2 - 1) :
    (y + b * r) ^ 2 - 1 / 2 + b ^ 2 * r = r * (1 + 2 * b * y) ^ 2 / 2 ∧
    (y - b * r) ^ 2 - 1 / 2 + b ^ 2 * r = r * (1 - 2 * b * y) ^ 2 / 2 ∧
    ((y + b * r) ^ 2 - 1 / 2) + ((y - b * r) ^ 2 - 1 / 2) =
      r + 2 * b ^ 2 * r ^ 2 := by
  rw [he]
  constructor
  · ring
  constructor <;> ring
private theorem pair_middle_positive (b y r : ℝ) (he : r = 2 * y ^ 2 - 1) (hr : 0 ≤ r) :
    max ((y + b * r) ^ 2 - 1 / 2) 0 + max ((y - b * r) ^ 2 - 1 / 2) 0 ≤
      r + b ^ 2 * r + 2 * b ^ 2 * r ^ 2 := by
  obtain ⟨hp, hm, hs⟩ := pair_middle_factors b y r he
  have hl := mul_nonneg (sq_nonneg b) hr
  have hq := mul_nonneg (sq_nonneg b) (sq_nonneg r)
  have h₁ := mul_nonneg hr (sq_nonneg (1 + 2 * b * y))
  have h₂ := mul_nonneg hr (sq_nonneg (1 - 2 * b * y))
  apply pair_max_add_le
  · linarith only [hr, hl, hq]
  · linarith only [hm, hs, h₂]
  · linarith only [hp, hs, h₁]
  · linarith only [hl, hs]
private theorem pair_middle_negative (b y r : ℝ) (he : r = 2 * y ^ 2 - 1)
    (hr : r ≤ 0) (hl : -1 ≤ r) :
    max ((y + b * r) ^ 2 - 1 / 2) 0 + max ((y - b * r) ^ 2 - 1 / 2) 0 ≤
      -(b ^ 2) * r + b ^ 2 * r ^ 2 := by
  obtain ⟨hp, hm, hs⟩ := pair_middle_factors b y r he
  have hb := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hr
  have hq := mul_nonneg (sq_nonneg b) (sq_nonneg r)
  have h₁ := mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg (1 + 2 * b * y))
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg (1 - 2 * b * y))
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b)
    (mul_nonpos_of_nonpos_of_nonneg hr (show 0 ≤ 1 + r by linarith only [hl]))
  apply pair_max_add_le
  · linarith only [hb, hq]
  · linarith only [hp, h₁, hq]
  · linarith only [hm, h₂, hq]
  · linarith only [hs, hr, h₃]
theorem pair_middle_point (b x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    pairMiddleValue b x + pairMiddleValue b (Real.pi / 2 - x) ≤
      (1 + 2 * b ^ 2) * Real.cos (2 * x) + 3 * b ^ 2 * Real.cos (2 * x) ^ 2 := by
  have hr : 0 ≤ Real.cos (2 * x) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hx.1, Real.pi_pos], by linarith only [hx.2]⟩
  have ha := pair_middle_positive b (Real.cos x) (Real.cos (2 * x)) (Real.cos_two_mul x) hr
  have he : Real.cos (2 * (Real.pi / 2 - x)) = -Real.cos (2 * x) := by
    rw [show 2 * (Real.pi / 2 - x) = Real.pi - 2 * x by ring, Real.cos_pi_sub]
  have hb := pair_middle_negative b (Real.cos (Real.pi / 2 - x))
    (Real.cos (2 * (Real.pi / 2 - x))) (Real.cos_two_mul _)
    (by rw [he]; exact neg_nonpos.mpr hr) (Real.neg_one_le_cos _)
  unfold pairMiddleValue
  refine (add_le_add ha hb).trans_eq ?_
  rw [he]
  ring
end SteklovOdd

namespace SteklovOdd
private theorem continuous_pairMiddleValue (b : ℝ) : Continuous (pairMiddleValue b) := by
  have hc : Continuous (fun x : ℝ => b * Real.cos (2 * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  unfold pairMiddleValue
  exact ((((Real.continuous_cos.add hc).pow 2).sub continuous_const).max continuous_const).add
    ((((Real.continuous_cos.sub hc).pow 2).sub continuous_const).max continuous_const)
private theorem continuous_pair_majorant (A B : ℝ) :
    Continuous (fun x : ℝ => A * Real.cos (2 * x) + B * Real.cos (2 * x) ^ 2) := by
  have hc : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  exact (continuous_const.mul hc).add (continuous_const.mul (hc.pow 2))
private theorem integral_pair_majorant (A B : ℝ) :
    (∫ x in (0 : ℝ)..(Real.pi / 4), A * Real.cos (2 * x) + B * Real.cos (2 * x) ^ 2) =
      A / 2 + B * (Real.pi / 8) := by
  have hd (x : ℝ) : HasDerivAt
      (fun z : ℝ => A * (Real.sin (2 * z) / 2) + B * (z / 2 + Real.sin (4 * z) / 8))
      (A * Real.cos (2 * x) + B * Real.cos (2 * x) ^ 2) x := by
    have he : A * (Real.cos (2 * x) * (2 * 1) / 2) +
        B * (1 / 2 + Real.cos (4 * x) * (4 * 1) / 8) =
        A * Real.cos (2 * x) + B * Real.cos (2 * x) ^ 2 := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul (2 * x)]
      ring
    rw [← he]
    exact ((((hasDerivAt_id' x).const_mul 2).sin.div_const 2).const_mul A).add
      ((((hasDerivAt_id' x).div_const 2).add
        (((hasDerivAt_id' x).const_mul 4).sin.div_const 8)).const_mul B)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_pair_majorant A B).intervalIntegrable _ _),
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    show 4 * (Real.pi / 4) = Real.pi by ring,
    Real.sin_pi_div_two, Real.sin_pi]
  simp only [mul_zero, Real.sin_zero]
  ring
theorem pair_middle_integral (b : ℝ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), pairMiddleValue b x) ≤
      1 / 2 + (1 + 3 * Real.pi / 8) * b ^ 2 := by
  have hc := continuous_pairMiddleValue b
  have hr : Continuous (fun x : ℝ => pairMiddleValue b (Real.pi / 2 - x)) :=
    hc.comp (continuous_const.sub continuous_id)
  have he : (∫ x in (0 : ℝ)..(Real.pi / 2), pairMiddleValue b x) =
      ∫ x in (0 : ℝ)..(Real.pi / 4),
        pairMiddleValue b x + pairMiddleValue b (Real.pi / 2 - x) := by
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left (pairMiddleValue b), sub_zero,
      show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
      intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [he]
  calc
    _ ≤ ∫ x in (0 : ℝ)..(Real.pi / 4),
        (1 + 2 * b ^ 2) * Real.cos (2 * x) + 3 * b ^ 2 * Real.cos (2 * x) ^ 2 := by
      refine intervalIntegral.integral_mono_on
        (show (0 : ℝ) ≤ Real.pi / 4 by linarith only [Real.pi_pos])
        ((hc.add hr).intervalIntegrable _ _)
        ((continuous_pair_majorant (1 + 2 * b ^ 2) (3 * b ^ 2)).intervalIntegrable _ _) ?_
      intro x hx
      exact pair_middle_point b x hx
    _ = _ := by
      rw [integral_pair_majorant]
      ring
theorem pair_middle (t b : ℝ) (ha : Real.pi * t + 1 ≤ Real.pi * oddCosRecip t)
    (hb : 1 + 3 * Real.pi / 8 ≤ Real.pi * oddCosRecip t) :
    excessCost (pairWave 1 b) t 0 (1 / 2) ≤
      oddCosRecip t * (Real.pi / 2 * (1 + 2 * b ^ 2)) := by
  rw [excess_pair_fold]
  change 1 / 2 * (Real.pi * t) + (∫ x in (0 : ℝ)..(Real.pi / 2), pairMiddleValue b x) ≤ _
  linarith only [ha, mul_le_mul_of_nonneg_right hb (sq_nonneg b), pair_middle_integral b]
end SteklovOdd

namespace SteklovOdd
noncomputable def pairClip (b q x : ℝ) : ℝ :=
  max ((Real.cos x + b * Real.cos (2 * x)) ^ 2 - q) 0 +
  max ((Real.cos x - b * Real.cos (2 * x)) ^ 2 - q) 0
noncomputable def pairCross (b q x : ℝ) : ℝ :=
  pairClip b q x - pairClip 0 q x - 2 * (b * Real.cos (2 * x)) ^ 2
theorem continuous_pairClip (b q : ℝ) : Continuous (pairClip b q) := by
  have h : Continuous (fun x : ℝ => b * Real.cos (2 * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact ((((Real.continuous_cos.add h).pow 2).sub continuous_const).max continuous_const).add
    ((((Real.continuous_cos.sub h).pow 2).sub continuous_const).max continuous_const)
theorem continuous_pairCross (b q : ℝ) : Continuous (pairCross b q) := by
  have h : Continuous (fun x : ℝ => b * Real.cos (2 * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact ((continuous_pairClip b q).sub (continuous_pairClip 0 q)).sub
    (continuous_const.mul (h.pow 2))
private theorem pairCross_algebra {y h q R : ℝ} (hR : 0 ≤ R)
    (hd : |2 * y * h| ≤ |y ^ 2 - q| + R) :
    max ((y + h) ^ 2 - q) 0 + max ((y - h) ^ 2 - q) 0 -
      (max (y ^ 2 - q) 0 + max (y ^ 2 - q) 0) - 2 * h ^ 2 ≤ R := by
  have ha : |y ^ 2 - q| = 2 * max (y ^ 2 - q) 0 - (y ^ 2 - q) := by
    rcases le_total 0 (y ^ 2 - q) with he | he
    · rw [abs_of_nonneg he, max_eq_left he]
      ring
    · rw [abs_of_nonpos he, max_eq_right he]
      ring
  rw [ha, abs_le] at hd
  have hu := le_max_left (y ^ 2 - q) 0
  have hl := le_max_right (y ^ 2 - q) 0
  rcases le_total 0 ((y + h) ^ 2 - q) with hp | hp <;>
    rcases le_total 0 ((y - h) ^ 2 - q) with hm | hm
  · rw [max_eq_left hp, max_eq_left hm]
    linarith only [hu, hR]
  · rw [max_eq_left hp, max_eq_right hm]
    linarith only [hd.2, sq_nonneg h]
  · rw [max_eq_right hp, max_eq_left hm]
    linarith only [hd.1, sq_nonneg h]
  · rw [max_eq_right hp, max_eq_right hm]
    linarith only [hl, sq_nonneg h, hR]
private theorem pairCross_high {x b q : ℝ} (hb : b ^ 2 ≤ 1 / 10) (hq : q ≤ 2 / 5)
    (hx : 1 / 2 ≤ Real.cos x ^ 2) : pairCross b q x ≤ 0 := by
  have hr : 0 ≤ 2 * Real.cos x ^ 2 - 1 := by linarith only [hx]
  have hu : 2 * Real.cos x ^ 2 - 1 ≤ 1 := by
    rw [← Real.cos_two_mul]
    exact Real.cos_le_one _
  have hp (d : ℝ) (hd : d ^ 2 ≤ 1 / 10) :
      0 ≤ (Real.cos x + d * Real.cos (2 * x)) ^ 2 - q := by
    rw [Real.cos_two_mul]
    linarith only [mul_nonneg hr (sq_nonneg (1 + 2 * d * Real.cos x)),
      mul_le_of_le_one_left (sq_nonneg d) hu, hd, hq]
  have hm := hp (-b) (by rwa [neg_sq])
  rw [neg_mul, ← sub_eq_add_neg] at hm
  have h₀ : 0 ≤ Real.cos x ^ 2 - q := by linarith only [hx, hq]
  simp only [pairCross, pairClip, zero_mul, add_zero, sub_zero, max_eq_left (hp b hb),
    max_eq_left hm, max_eq_left h₀]
  exact le_of_eq (by ring)
private theorem pairCross_low {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hy : Real.cos x ^ 2 ≤ 1 / 2) (b : ℝ) :
    |2 * Real.cos x * (b * Real.cos (2 * x))| ≤ 3 / 5 * |b| ∧
    |2 * Real.cos x * (b * Real.cos (2 * x))| ≤ |b| * Real.sin (2 * x) := by
  have hc := Real.cos_nonneg_of_mem_Icc
    (show x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hx.1, hx.2⟩)
  have hz : Real.cos (2 * x) ≤ 0 := by rw [Real.cos_two_mul]; linarith only [hy]
  have he : |2 * Real.cos x * (b * Real.cos (2 * x))| =
      (2 * Real.cos x * (1 - 2 * Real.cos x ^ 2)) * |b| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hc), abs_mul,
      abs_of_nonpos hz, Real.cos_two_mul]
    ring
  rw [he]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h := mul_nonneg (sq_nonneg (Real.cos x - 2 / 5))
      (show 0 ≤ Real.cos x + 4 / 5 by linarith only [hc])
    linarith only [h, Real.cos_le_one x]
  · have hs := Real.sin_nonneg_of_mem_Icc
      (show x ∈ Set.Icc (0 : ℝ) Real.pi from ⟨hx.1, by linarith only [hx.2, Real.pi_pos]⟩)
    have h : 1 - 2 * Real.cos x ^ 2 ≤ Real.sin x := by
      linarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x),
        mul_le_of_le_one_right hs (Real.sin_le_one x)]
    rw [mul_comm |b|, Real.sin_two_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left h hc]
theorem pairCross_control {b q x : ℝ} (hb : b ^ 2 ≤ 1 / 10) (hq : q ≤ 2 / 5)
    (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    pairCross b q x ≤ |b| * Real.sin (2 * x) ∧
    (3 / 5 * |b| ≤ |Real.cos x ^ 2 - q| → pairCross b q x ≤ 0) := by
  have hs : 0 ≤ |b| * Real.sin (2 * x) :=
    mul_nonneg (abs_nonneg _) (Real.sin_nonneg_of_mem_Icc
      ⟨mul_nonneg zero_le_two hx.1, by linarith only [hx.2]⟩)
  rcases le_total (1 / 2 : ℝ) (Real.cos x ^ 2) with hy | hy
  · exact ⟨(pairCross_high hb hq hy).trans hs, fun _ => pairCross_high hb hq hy⟩
  have h := pairCross_low hx hy b
  simp only [pairCross, pairClip, zero_mul, add_zero, sub_zero]
  constructor
  · exact pairCross_algebra hs (h.2.trans (le_add_of_nonneg_left (abs_nonneg _)))
  · intro hu
    exact pairCross_algebra le_rfl ((h.1.trans hu).trans (le_add_of_nonneg_right le_rfl))
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
private theorem pairLayer_order {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi / 2)
    (hxy : x ≤ y) : Real.cos y ^ 2 ≤ Real.cos x ^ 2 := by
  have hn := Real.cos_nonneg_of_mem_Icc
    (show y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hx.trans hxy), hy⟩)
  exact pow_le_pow_left₀ hn (Real.cos_le_cos_of_nonneg_of_le_pi hx
    (by linarith only [hy, Real.pi_pos]) hxy) 2
private theorem pairLayer_cuts {q w : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (hu : q + w ≤ 1) :
    ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ Real.pi / 2 ∧ Real.cos l ^ 2 = q + w ∧
      q - w ≤ Real.cos r ^ 2 ∧ (Real.cos r ^ 2 ≤ q - w ∨ r = Real.pi / 2) := by
  have hc : Continuous (fun x : ℝ => Real.cos x ^ 2) := Real.continuous_cos.pow 2
  have h₀ : Real.cos 0 ^ 2 = 1 := by rw [Real.cos_zero, one_pow]
  have h₁ : Real.cos (Real.pi / 2) ^ 2 = 0 := by rw [Real.cos_pi_div_two]; norm_num
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc' Real.pi_div_two_pos.le hc.continuousOn
    (show q + w ∈ Icc (Real.cos (Real.pi / 2) ^ 2) (Real.cos 0 ^ 2) from
      ⟨h₁.le.trans (add_nonneg hq hw), hu.trans h₀.ge⟩)
  change Real.cos l ^ 2 = q + w at he
  rcases le_total (q - w) 0 with h | h
  · exact ⟨l, Real.pi / 2, hl.1, hl.2, le_rfl, he, h.trans h₁.ge, Or.inr rfl⟩
  obtain ⟨r, hr, he'⟩ := intermediate_value_Icc' hl.2 hc.continuousOn
    (show q - w ∈ Icc (Real.cos (Real.pi / 2) ^ 2) (Real.cos l ^ 2) from
      ⟨h₁.le.trans h, by linarith only [he, hw]⟩)
  exact ⟨l, r, hl.1, hr.1, hr.2, he, he'.ge, Or.inl he'.le⟩
private theorem pairLayer_integral (l r : ℝ) :
    (∫ x in l..r, Real.sin (2 * x)) = Real.cos l ^ 2 - Real.cos r ^ 2 := by
  have hc : Continuous (fun x : ℝ => Real.sin (2 * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => -(Real.cos z * Real.cos z))
      (Real.sin (2 * x)) x := by
    have he : Real.sin (2 * x) =
        -(-Real.sin x * Real.cos x + Real.cos x * -Real.sin x) := by
      rw [Real.sin_two_mul]
      ring
    rw [he]
    exact ((Real.hasDerivAt_cos x).mul (Real.hasDerivAt_cos x)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  ring
theorem pairCross_integral {b q : ℝ} (hb : b ^ 2 ≤ 1 / 10) (hq₀ : 0 ≤ q)
    (hq : q ≤ 2 / 5) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), pairCross b q x) ≤ 6 / 5 * b ^ 2 := by
  have hu : |b| ≤ 1 := by
    linarith only [hb, sq_abs b, sq_nonneg (|b| - 1)]
  obtain ⟨l, r, hl, hlr, hr, he, he', hend⟩ := pairLayer_cuts hq₀
    (show 0 ≤ 3 / 5 * |b| by linarith only [abs_nonneg b]) (by linarith only [hu, hq])
  have hc := continuous_pairCross b q
  have outside {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ Real.pi / 2) (hst : s ≤ t)
      (ho : ∀ x ∈ Icc s t, 3 / 5 * |b| ≤ |Real.cos x ^ 2 - q|) :
      (∫ x in s..t, pairCross b q x) ≤ 0 := by
    calc
      _ ≤ ∫ _x in s..t, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on hst (hc.intervalIntegrable _ _)
          intervalIntegrable_const ?_
        intro x hx
        exact (pairCross_control hb hq ⟨hs.trans hx.1, hx.2.trans ht⟩).2 (ho x hx)
      _ = 0 := by simp
  have left : (∫ x in (0 : ℝ)..l, pairCross b q x) ≤ 0 := by
    apply outside le_rfl (hlr.trans hr) hl
    intro x hx
    apply le_trans _ (le_abs_self _)
    linarith only [he, pairLayer_order hx.1 (hlr.trans hr) hx.2]
  have right : (∫ x in r..(Real.pi / 2), pairCross b q x) ≤ 0 := by
    rcases hend with h | h
    · apply outside (hl.trans hlr) le_rfl hr
      intro x hx
      have ha := le_abs_self (-(Real.cos x ^ 2 - q))
      rw [abs_neg] at ha
      linarith only [h, pairLayer_order (hl.trans hlr) hx.2 hx.1, ha]
    · simp [h]
  have middle : (∫ x in l..r, pairCross b q x) ≤ 6 / 5 * b ^ 2 := by
    have hs : Continuous (fun x : ℝ => |b| * Real.sin (2 * x)) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    calc
      _ ≤ ∫ x in l..r, |b| * Real.sin (2 * x) := by
        refine intervalIntegral.integral_mono_on hlr (hc.intervalIntegrable _ _)
          (hs.intervalIntegrable _ _) ?_
        intro x hx
        exact (pairCross_control hb hq ⟨hl.trans hx.1, hx.2.trans hr⟩).1
      _ = |b| * (Real.cos l ^ 2 - Real.cos r ^ 2) := by
        rw [intervalIntegral.integral_const_mul, pairLayer_integral]
      _ ≤ |b| * (6 / 5 * |b|) := mul_le_mul_of_nonneg_left
        (by linarith only [he, he']) (abs_nonneg _)
      _ = 6 / 5 * b ^ 2 := by rw [mul_left_comm, ← sq, sq_abs]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ l) (hc.intervalIntegrable l _),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable l r) (hc.intervalIntegrable r _)]
  linarith only [left, middle, right]
end SteklovOdd

namespace SteklovOdd
noncomputable def firstCoupling (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t)) / Real.pi
theorem firstCoupling_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < firstCoupling t := by
  have hp := mul_pos Real.pi_pos ht.1
  have hu : Real.pi * t < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hp.le le_rfl hu
  rw [Real.cos_pi] at hc
  unfold firstCoupling
  exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hp hu)
    (by linarith only [hc])) Real.pi_pos
theorem cosineFraction_gain {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    cosineFraction t + (firstCoupling t) ^ 2 / 3 ≤ oddCosRecip t := by
  have h₁ : Real.pi * t + Real.sin (Real.pi * t) = cosineFraction t * Real.pi := by
    exact (first_scaled t).symm
  have h₂ : Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t)) =
      firstCoupling t * Real.pi := by
    rw [firstCoupling, div_mul_cancel₀ _ Real.pi_pos.ne']
  have h₃ : 0 ≤ Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3 := by
    have h := pairMass_nonneg ht 0 1
    rw [pairMass] at h
    linarith only [h]
  have hs := sq_nonneg (firstCoupling t / 3)
  have he : 0 < (1 : ℝ) ^ 2 + 3 * (firstCoupling t / 3) ^ 2 := by
    linarith only [hs]
  have h := twoMode_lower ht 1 (firstCoupling t / 3)
  rw [div_le_iff₀ (mul_pos Real.pi_pos he), pairMass_alt, h₁, h₂] at h
  have hu := mul_le_mul_of_nonneg_right (oddCosRecip_bounds ht).2
    (mul_nonneg Real.pi_pos.le hs)
  apply le_of_mul_le_mul_right _ Real.pi_pos
  linarith only [h, hu, mul_nonneg h₃ hs]
theorem cosineFraction_lt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    cosineFraction t < oddCosRecip t :=
  (lt_add_of_pos_right _ (div_pos (pow_pos (firstCoupling_pos ht) 2)
    (by norm_num : (0 : ℝ) < 3))).trans_le (cosineFraction_gain ht)
end SteklovOdd

namespace SteklovOdd
private theorem first_cosine_integral (t : ℝ) :
    2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), Real.cos x ^ 2) =
      cosineFraction t * (Real.pi / 2) := by
  let a := Real.pi * t / 2
  have hc := Real.continuous_cos.pow 2
  have he : (∫ x in -a..0, Real.cos x ^ 2) = ∫ x in (0 : ℝ)..a, Real.cos x ^ 2 := by
    have h := intervalIntegral.integral_comp_neg (fun x => Real.cos x ^ 2) (a := 0) (b := a)
    simpa only [Real.cos_neg, neg_zero] using h.symm
  have h := cosine_arcs_mass t
  change 2 * (∫ x in -a..a, Real.cos x ^ 2) = _ at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun x => Real.cos x ^ 2)
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), he] at h
  have hs : cosineFraction t * Real.pi = Real.pi * t + Real.sin (Real.pi * t) :=
    first_scaled t
  change 2 * (∫ x in (0 : ℝ)..a, Real.cos x ^ 2) = _
  linarith only [h, hs]
theorem first_excess_exact (v : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    excessCost (halfSeries v 1) t 0 ((v 0 * Real.cos (Real.pi * t / 2)) ^ 2) =
      cosineFraction t * halfCost v 1 := by
  have hw : halfSeries v 1 = pairWave (v 0) 0 := by
    funext x
    simp [halfSeries, pairWave]
  have hc : halfCost v 1 = Real.pi / 2 * (v 0) ^ 2 := by simp [halfCost]
  have hab : 4 * |(0 : ℝ)| ≤ |v 0| := by simp
  have he : excessCost (halfSeries v 1) t 0 ((v 0 * Real.cos (Real.pi * t / 2)) ^ 2) =
      2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), (v 0 * Real.cos x) ^ 2) := by
    rw [hw]
    simpa only [pairShift, pairLevel, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero] using pairWave_excess (a := v 0) (b := 0) ht hab
  rw [he, hc]
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, mul_left_comm (2 : ℝ), first_cosine_integral t]
  ring
end SteklovOdd

namespace SteklovOdd
private theorem pair_large_level {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : 3 / 5 ≤ t) :
    Real.cos (Real.pi * t / 2) ^ 2 ≤ 2 / 5 := by
  have hs := Real.le_sin_mul (x := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi * (3 / 5) by linarith only [Real.pi_pos])
    (show Real.pi * t ≤ Real.pi from mul_le_of_le_one_right Real.pi_pos.le ht.2.le)
    (mul_le_mul_of_nonneg_left ht' Real.pi_pos.le)
  rw [show Real.pi * (3 / 5) = Real.pi / 2 + Real.pi / 2 * (1 / 5) by ring,
    Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at hc
  have hd := Real.cos_two_mul (Real.pi * t / 2)
  rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at hd
  linarith only [hs, hc, hd]
private theorem pair_second_integral (b : ℝ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), 2 * (b * Real.cos (2 * x)) ^ 2) =
      Real.pi / 2 * b ^ 2 := by
  have hc : Continuous (fun x : ℝ => 2 * (b * Real.cos (2 * x)) ^ 2) :=
    continuous_const.mul ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow 2)
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => (z + Real.sin (4 * z) / 4) * b ^ 2)
      (2 * (b * Real.cos (2 * x)) ^ 2) x := by
    have he : 2 * (b * Real.cos (2 * x)) ^ 2 =
        (1 + Real.cos (4 * x) * (4 * 1) / 4) * b ^ 2 := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul (2 * x)]
      ring
    rw [he]
    exact ((hasDerivAt_id' x).add
      (((hasDerivAt_id' x).const_mul 4).sin.div_const 4)).mul_const (b ^ 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _), show 4 * (Real.pi / 2) = Real.pi + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi, mul_zero, Real.sin_zero]
  ring
theorem pair_excess_correction {b q : ℝ} (hb : b ^ 2 ≤ 1 / 10) (hq₀ : 0 ≤ q)
    (hq : q ≤ 2 / 5) (t : ℝ) :
    excessCost (pairWave 1 b) t 0 q ≤
      excessCost (pairWave 1 0) t 0 q + (Real.pi / 2 + 6 / 5) * b ^ 2 := by
  have hc : Continuous (fun x : ℝ => 2 * (b * Real.cos (2 * x)) ^ 2) :=
    continuous_const.mul ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow 2)
  have h := pairCross_integral hb hq₀ hq
  unfold pairCross at h
  rw [intervalIntegral.integral_sub
    (f := fun x => pairClip b q x - pairClip 0 q x)
    (g := fun x => 2 * (b * Real.cos (2 * x)) ^ 2)
    (((continuous_pairClip b q).sub (continuous_pairClip 0 q)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_sub
    ((continuous_pairClip b q).intervalIntegrable _ _)
    ((continuous_pairClip 0 q).intervalIntegrable _ _), pair_second_integral] at h
  rw [excess_pair_fold, excess_pair_fold]
  change q * (Real.pi * t) + (∫ x in (0 : ℝ)..(Real.pi / 2), pairClip b q x) ≤
    q * (Real.pi * t) + (∫ x in (0 : ℝ)..(Real.pi / 2), pairClip 0 q x) +
      (Real.pi / 2 + 6 / 5) * b ^ 2
  linarith only [h]
private theorem pair_large_first {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    excessCost (pairWave 1 0) t 0 (Real.cos (Real.pi * t / 2) ^ 2) ≤
      oddCosRecip t * (Real.pi / 2) := by
  have hw : halfSeries (fun _ => 1) 1 = pairWave 1 0 := by
    funext x
    simp [halfSeries, pairWave]
  have h := first_excess_exact (fun _ => 1) ht
  rw [hw] at h
  have he : excessCost (pairWave 1 0) t 0 (Real.cos (Real.pi * t / 2) ^ 2) =
      cosineFraction t * (Real.pi / 2) := by simpa [halfCost] using h
  rw [he]
  exact mul_le_mul_of_nonneg_right (cosineFraction_lt ht).le Real.pi_div_two_pos.le
private theorem pair_large_full (t b : ℝ) :
    excessCost (pairWave 1 b) t 0 0 = Real.pi / 2 * (1 + b ^ 2) := by
  let v : ℕ → ℝ := fun i => if i = 0 then 1 else b
  have hw : halfSeries v 2 = pairWave 1 b := by
    funext x
    rw [halfSeries, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [v, pairWave]
  rw [← hw, excess_zero, halfNormSq, Finset.sum_range_succ _ 1, Finset.sum_range_one]
  norm_num [v]
theorem pair_large {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : 3 / 5 ≤ t)
    (hF : 11 / 12 ≤ oddCosRecip t) (b : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ excessCost (pairWave 1 b) t 0 q ≤
      oddCosRecip t * (Real.pi / 2 * (1 + 2 * b ^ 2)) := by
  rcases le_total (b ^ 2) (1 / 10) with hb | hb
  · refine ⟨Real.cos (Real.pi * t / 2) ^ 2, sq_nonneg _, (pair_excess_correction hb (sq_nonneg _)
      (pair_large_level ht ht') t).trans ?_⟩
    have he : Real.pi / 2 + 6 / 5 ≤ oddCosRecip t * Real.pi := by
      linarith only [mul_le_mul_of_nonneg_right hF Real.pi_pos.le, Real.pi_gt_three]
    linarith only [pair_large_first ht, mul_le_mul_of_nonneg_right he (sq_nonneg b)]
  · refine ⟨0, le_rfl, ?_⟩
    rw [pair_large_full]
    have hu : 1 + b ^ 2 ≤ oddCosRecip t * (1 + 2 * b ^ 2) := by
      linarith only [hb, hF, mul_le_mul_of_nonneg_right hF (sq_nonneg b)]
    linarith only [mul_le_mul_of_nonneg_left hu Real.pi_div_two_pos.le]
end SteklovOdd

namespace SteklovOdd
theorem excessCost_scale (f : ℝ → ℝ) (t d q a : ℝ) :
    excessCost (fun x => a * f x) t (a*d) (a^2*q) = a^2 * excessCost f t d q := by
  have he (x : ℝ) : max ((a * f x - a*d)^2 - a^2*q) 0 =
      a^2 * max ((f x - d)^2-q) 0 := by
    rw [← mul_sub, mul_pow, ← mul_sub]
    rcases le_total 0 ((f x - d)^2-q) with h | h
    · rw [max_eq_left h, max_eq_left (mul_nonneg (sq_nonneg _) h)]
    rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h), mul_zero]
  simp only [excessCost, he, intervalIntegral.integral_const_mul]
  ring
end SteklovOdd

namespace SteklovOdd
open Set
theorem pair_unit_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (pairWave 1 b) t d q ≤ oddCosRecip t * (Real.pi / 2 * (1 + 2*b^2)) := by
  rcases le_total t (1/3) with hl | hl
  · exact pair_small t b (pair_small_rate ht hl)
  rcases le_total t (3/5) with hu | hu
  · obtain ⟨ha,hb⟩ := pair_middle_rate hl hu
    exact ⟨0, 1/2, by norm_num, pair_middle t b ha hb⟩
  obtain ⟨q,hq,h⟩ := pair_large ht hu (pair_large_rate ht hu) b
  exact ⟨0, q, hq, h⟩
theorem pair_excess_all {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) :
    ∃ d q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v 2) t d q ≤ oddCosRecip t * halfCost v 2 := by
  have hw : halfSeries v 2 = pairWave (v 0) (v 1) := by
    funext x
    rw [halfSeries, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [pairWave]
  have hc : halfCost v 2 = Real.pi / 2 * ((v 0)^2 + 2*(v 1)^2) := by
    rw [halfCost, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num
  by_cases hv : v 0 = 0
  · refine ⟨0, halfEnvelope v 2 ^ 2, sq_nonneg _, ?_⟩
    rw [excess_envelope, hc, halfEnvelope, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    simp only [hv, abs_zero, zero_add, sq_abs, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right (lt_oddCosRecip ht).le
      (mul_nonneg Real.pi_pos.le (sq_nonneg (v 1)))]
  let b := v 1 / v 0
  have he : v 0 * b = v 1 := mul_div_cancel₀ _ hv
  obtain ⟨d,q,hq,h⟩ := pair_unit_excess ht b
  have hs : halfSeries v 2 = fun x => v 0 * pairWave 1 b x := by
    funext x
    rw [hw, pairWave, pairWave, mul_add, one_mul, ← mul_assoc (v 0) b, he]
  have hE : halfCost v 2 = (v 0)^2 * (Real.pi / 2 * (1 + 2*b^2)) := by
    rw [hc, ← he]
    ring
  refine ⟨v 0 * d, (v 0)^2 * q, mul_nonneg (sq_nonneg _) hq, ?_⟩
  rw [hs, excessCost_scale, hE, mul_left_comm (oddCosRecip t)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
end SteklovOdd

namespace SteklovOdd
noncomputable def oddHarmonic (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range K, 1 / ((2 * i + 1 : ℕ) : ℝ)
private theorem oddHarmonic_double {n : ℕ} (hn : 0 < n) :
    oddHarmonic n + 1 / 4 ≤ oddHarmonic (n + n) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : (∑ _i ∈ Finset.range n, (1 : ℝ) / (4 * (n : ℝ))) = 1 / 4 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_mul_eq_div_div, mul_div_cancel₀ _ hn'.ne']
  unfold oddHarmonic
  rw [Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  rw [← hsum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : 2 * (n + i) + 1 ≤ 4 * n := by omega
  apply one_div_le_one_div_of_le
  · exact Nat.cast_pos.mpr (Nat.succ_pos _)
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hidx : ((2 * (n + i) + 1 : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ))
theorem oddHarmonic_dyadic (m : ℕ) : (m : ℝ) / 4 ≤ oddHarmonic (2 ^ m) := by
  induction m with
  | zero => norm_num [oddHarmonic, Finset.sum_range_one]
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, Nat.cast_succ, add_div]
    exact (add_le_add ih le_rfl).trans (oddHarmonic_double (pow_pos (by decide : 0 < (2 : ℕ)) m))
theorem oddHarmonic_ge (N : ℕ) : 4 * (N : ℝ) ≤ oddHarmonic (2 ^ (16 * N)) := by
  have h := oddHarmonic_dyadic (16 * N)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory
noncomputable def reciprocalOdd (i : ℕ) : ℝ := 1 / (((2*i+1 : ℕ) : ℝ))
theorem reciprocalOdd_cost (K : ℕ) :
    oddCost reciprocalOdd K = Real.pi / 2 * oddHarmonic K := by
  unfold oddCost oddHarmonic
  apply congrArg (fun z => Real.pi / 2 * z)
  refine Finset.sum_congr rfl ?_
  intro i _
  have hp : 0 < ((2*i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [reciprocalOdd, pow_two, ← mul_assoc, mul_div_cancel₀ _ hp.ne', one_mul]
theorem reciprocalOdd_pointwise {t x : ℝ} {K : ℕ}
    (hs : (K : ℝ) * t ≤ 1 / 6) (hx : x ∈ Icc (0 : ℝ) (Real.pi*t/2)) :
    oddHarmonic K * (Real.sqrt 3 / 2) ≤ oddWave reciprocalOdd K x := by
  rw [oddHarmonic, oddWave, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hp : 0 < ((2*i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have he : ((2*i+1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
    have := Finset.mem_range.mp hi
    exact_mod_cast (show 2*i+1 ≤ 2*K by omega)
  have hm : ((2*i+1 : ℕ) : ℝ) * x ≤ Real.pi / 6 := by
    have hh := mul_le_mul he hx.2 hx.1 (mul_nonneg zero_le_two (Nat.cast_nonneg K))
    linarith only [hh, mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hp.le hx.1)
    (show Real.pi / 6 ≤ Real.pi by linarith only [Real.pi_pos]) hm
  rw [Real.cos_pi_div_six] at hc
  rw [reciprocalOdd]
  exact mul_le_mul_of_nonneg_left hc (one_div_pos.mpr hp).le
theorem oddHarmonic_bound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {K : ℕ}
    (hs : (K : ℝ) * t ≤ 1 / 6) : 3 / 2 * t * oddHarmonic K ≤ oddCosRecip t := by
  have hn : 0 ≤ oddHarmonic K :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  rcases hn.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    exact (oddCosRecip_bounds ht).1.le
  have hc := (continuous_oddWave reciprocalOdd K).pow 2
  have hi : (∫ _ in (0 : ℝ)..(Real.pi*t/2), (oddHarmonic K * (Real.sqrt 3 / 2))^2) ≤
      ∫ x in (0 : ℝ)..(Real.pi*t/2), (oddWave reciprocalOdd K x)^2 := by
    refine intervalIntegral.integral_mono_on (half_pos (mul_pos Real.pi_pos ht.1)).le
      intervalIntegrable_const (hc.intervalIntegrable _ _) ?_
    intro x hx
    exact pow_le_pow_left₀ (mul_nonneg hp.le (div_nonneg (Real.sqrt_nonneg _) zero_le_two)) (reciprocalOdd_pointwise hs hx) 2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hh := oddWave_tail reciprocalOdd K ht
  rw [reciprocalOdd_cost] at hh
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hi
  apply le_of_mul_le_mul_right _ (mul_pos Real.pi_div_two_pos hp)
  linarith only [hi, hh]
end SteklovOdd

namespace SteklovOdd
noncomputable def harmonicSum (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, 1 / ((i + 1 : ℕ) : ℝ)
private theorem oddHarmonic_block {A : ℕ} (hA : 0 < A) (B : ℕ) :
    oddHarmonic (A * B) + (1 / ((B + 1 : ℕ) : ℝ)) / 2 ≤ oddHarmonic (A * (B + 1)) := by
  have hA' : 0 < (A : ℝ) := Nat.cast_pos.mpr hA
  have hsum : (∑ _i ∈ Finset.range A, (1 : ℝ) / ((((B + 1 : ℕ) : ℝ) * 2) * (A : ℝ))) =
      (1 / ((B + 1 : ℕ) : ℝ)) / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_mul_eq_div_div, mul_div_cancel₀ _ hA'.ne', div_mul_eq_div_div]
  unfold oddHarmonic
  rw [Nat.mul_succ, Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  rw [← hsum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : 2 * (A * B + i) + 1 ≤ (B + 1) * 2 * A := by
    rw [show (B + 1) * 2 * A = 2 * (A * B + A) by ring]
    omega
  apply one_div_le_one_div_of_le
  · exact Nat.cast_pos.mpr (Nat.succ_pos _)
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hidx :
        ((2 * (A * B + i) + 1 : ℕ) : ℝ) ≤ (((B + 1) * 2 * A : ℕ) : ℝ))
theorem oddHarmonic_product {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    oddHarmonic A + (harmonicSum B - 1) / 2 ≤ oddHarmonic (A * B) := by
  change 1 ≤ B at hB
  induction B, hB using Nat.le_induction with
  | base => simp [harmonicSum]
  | succ B _ ih =>
    have hs : harmonicSum (B + 1) = harmonicSum B + 1 / ((B + 1 : ℕ) : ℝ) := by
      unfold harmonicSum
      rw [Finset.sum_range_succ]
    rw [hs]
    linarith only [ih, oddHarmonic_block hA B]
private theorem harmonicSum_double {N : ℕ} (hN : 0 < N) :
    harmonicSum N + 1 / 2 ≤ harmonicSum (2 * N) := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : (∑ _i ∈ Finset.range N, (1 : ℝ) / (2 * (N : ℝ))) = 1 / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_mul_eq_div_div, mul_div_cancel₀ _ hN'.ne']
  unfold harmonicSum
  rw [two_mul N, Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  rw [← hsum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : N + i + 1 ≤ 2 * N := by omega
  apply one_div_le_one_div_of_le
  · exact Nat.cast_pos.mpr (Nat.succ_pos _)
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hidx : ((N + i + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ))
theorem oddHarmonic_cube {N : ℕ} (hN : 0 < N) :
    4 * harmonicSum N ≤ 3 * oddHarmonic ((2 * N) ^ 3) := by
  let K := 2 * N
  have hK : 0 < K := Nat.mul_pos (by decide : 0 < 2) hN
  have h₁ := oddHarmonic_product Nat.one_pos hK
  rw [one_mul, show oddHarmonic 1 = 1 by simp [oddHarmonic]] at h₁
  have h₂ := oddHarmonic_product hK hK
  have h₃ := oddHarmonic_product (Nat.mul_pos hK hK) hK
  have hd : harmonicSum N + 1 / 2 ≤ harmonicSum K := harmonicSum_double hN
  have hn : 0 ≤ harmonicSum N := by
    unfold harmonicSum
    exact Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  change 4 * harmonicSum N ≤ 3 * oddHarmonic (K ^ 3)
  rw [show K ^ 3 = K * K * K by ring]
  linarith only [h₁, h₂, h₃, hd, hn]
end SteklovOdd

namespace SteklovOdd
theorem halfEnvelope_sq_harmonic (v : ℕ → ℝ) (N : ℕ) :
    halfEnvelope v N ^ 2 * (Real.pi / 2) ≤ harmonicSum N * halfCost v N := by
  let w (i : ℕ) := Real.sqrt ((i + 1 : ℕ) : ℝ)
  let f (i : ℕ) := 1 / w i
  let g (i : ℕ) := w i * |v i|
  have hw (i : ℕ) : 0 < w i := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos i))
  have hs (i : ℕ) : w i ^ 2 = ((i + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hfg (i : ℕ) : f i * g i = |v i| := by
    unfold f g
    rw [← mul_assoc, div_mul_cancel₀ _ (hw i).ne', one_mul]
  have hf (i : ℕ) : f i ^ 2 = 1 / ((i + 1 : ℕ) : ℝ) := by
    unfold f
    rw [div_pow, one_pow, hs]
  have hg (i : ℕ) : g i ^ 2 = ((i + 1 : ℕ) : ℝ) * (v i) ^ 2 := by
    unfold g
    rw [mul_pow, hs, sq_abs]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
  simp only [hfg, hf, hg] at hc
  unfold halfEnvelope harmonicSum halfCost
  exact (mul_le_mul_of_nonneg_right hc Real.pi_div_two_pos.le).trans_eq (by ring)
theorem harmonic_envelope_excess {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (h : 2 * harmonicSum N * t ≤ oddCosRecip t) :
    excessCost (halfSeries v N) t 0 (halfEnvelope v N ^ 2) ≤ oddCosRecip t * halfCost v N := by
  rw [excess_envelope]
  have he := mul_le_mul_of_nonneg_right (halfEnvelope_sq_harmonic v N) ht.1.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (halfCost_nonneg v N))
  linarith only [he]
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology
theorem oddCosRecip_div_at_zero :
    Tendsto (fun t => oddCosRecip t / t) (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt b
  let K : ℕ := 2 ^ (16*N)
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hh : b ≤ 3 / 2 * oddHarmonic K := by
    have hu : 4 * (N : ℝ) ≤ oddHarmonic K := oddHarmonic_ge N
    linarith only [hu, hN, (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
  have he : Iio (min 1 (1/6/(K : ℝ))) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (lt_min zero_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 6) hk)))
  filter_upwards [self_mem_nhdsWithin, he] with t ht ht'
  have ht₀ : 0 < t := ht
  obtain ⟨hu,hs⟩ := lt_min_iff.mp (mem_Iio.mp ht')
  have hc : (K : ℝ)*t ≤ 1 / 6 := by rw [mul_comm]; exact ((lt_div_iff₀ hk).mp hs).le
  apply (le_div_iff₀ ht₀).mpr
  linarith only [mul_le_mul_of_nonneg_right hh ht₀.le, oddHarmonic_bound ⟨ht₀, hu⟩ hc]
theorem short_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ)
    {N : ℕ} (hn : 0 < N) (hs : 48 * (N : ℝ)^3 * t ≤ 1) :
    excessCost (halfSeries v N) t 0 (halfEnvelope v N ^ 2) ≤ oddCosRecip t * halfCost v N := by
  have hc : (((2*N)^3 : ℕ) : ℝ) * t ≤ 1 / 6 := by
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hs]
  apply harmonic_envelope_excess ht
  linarith only [oddHarmonic_bound ht hc, mul_le_mul_of_nonneg_left (oddHarmonic_cube hn) ht.1.le]
end SteklovOdd

namespace SteklovOdd
open Set
noncomputable def tailAllowance (t : ℝ) : ℝ :=
  (oddCosRecip t - cosineFraction t) / (1 - cosineFraction t)
theorem tailAllowance_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    tailAllowance t ∈ Ioc (0 : ℝ) 1 := by
  have hp := sub_pos.mpr (cosineFraction_bounds ht).2
  exact ⟨div_pos (sub_pos.mpr (cosineFraction_lt ht)) hp,
    (div_le_one hp).mpr (sub_le_sub (oddCosRecip_bounds ht).2 le_rfl)⟩
theorem blockRate_allowance {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    blockRate (cosineFraction t) (tailAllowance t) = oddCosRecip t := by
  rw [blockRate, tailAllowance, mul_div_cancel₀ _ (sub_pos.mpr (cosineFraction_bounds ht).2).ne']
  ring
def LightRemainder (t : ℝ) (v : ℕ → ℝ) (N : ℕ) : Prop :=
  halfNormSq (afterModes v 1) N ≤ tailAllowance t * halfCost (afterModes v 1) N
theorem lightRemainder_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) {N : ℕ}
    (hn : 1 ≤ N) (hs : LightRemainder t v N) :
    ∃ q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v N) t 0 q ≤ oddCosRecip t * halfCost v N := by
  have ha := (cosineFraction_bounds ht).1
  obtain ⟨hp,hu⟩ := tailAllowance_mem ht
  have h := excessCost_blocks v hn ha hp hu (first_excess_exact v ht).le hs
  rw [blockRate_allowance ht] at h
  exact ⟨_, mul_nonneg (blockFactor_nonneg ha hp hu) (sq_nonneg _), h⟩
end SteklovOdd

namespace SteklovOdd
open Set
noncomputable def perturbScale (t : ℝ) : ℝ := (firstCoupling t)^2 / 6
def SmallPerturbation (t : ℝ) (v : ℕ → ℝ) (N : ℕ) : Prop :=
  (1 + 1 / perturbScale t) * halfNormSq (afterModes v 1) N ≤
    perturbScale t * halfCost v 1 +
      (cosineFraction t + 2 * perturbScale t) * halfCost (afterModes v 1) N
theorem perturbScale_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < perturbScale t :=
  div_pos (pow_pos (firstCoupling_pos ht) 2) (by norm_num)
theorem perturb_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) {N : ℕ}
    (hn : 1 ≤ N) (hs : SmallPerturbation t v N) :
    ∃ q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v N) t 0 q ≤ oddCosRecip t * halfCost v N := by
  let q := (v 0 * Real.cos (Real.pi*t/2))^2
  have hp := perturbScale_pos ht
  have h₀ : cosineFraction t + 2 * perturbScale t ≤ oddCosRecip t := by
    unfold perturbScale
    linarith only [cosineFraction_gain ht]
  have h₁ : (1 + perturbScale t) * cosineFraction t ≤ cosineFraction t + perturbScale t := by
    linarith only [mul_le_mul_of_nonneg_left (cosineFraction_bounds ht).2.le hp.le]
  have h := excessCost_add_le (continuous_halfSeries v 1)
    (continuous_halfSeries (afterModes v 1) N) t 0 q hp
  have hh : halfSeries v N = fun x => halfSeries v 1 x + halfSeries (afterModes v 1) N x :=
    funext (halfSeries_blocks v hn)
  have he : excessCost (halfSeries v 1) t 0 q = cosineFraction t * halfCost v 1 :=
    first_excess_exact v ht
  rw [← hh, he, halfSeries_sq] at h
  refine ⟨_, mul_nonneg (add_pos one_pos hp).le (sq_nonneg _), h.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ (halfCost_nonneg v N))
  rw [halfCost_blocks v hn]
  unfold SmallPerturbation halfNormSq at hs
  linarith only [hs, mul_le_mul_of_nonneg_right h₁ (halfCost_nonneg v 1)]
end SteklovOdd

namespace SteklovOdd
open Set
def CoreTrace (t : ℝ) (v : ℕ → ℝ) (N : ℕ) : Prop :=
  (∃ i ∈ Finset.range N, 2 ≤ i ∧ v i ≠ 0) ∧
  1 < 48 * (N : ℝ)^3 * t ∧
  ¬ SmallPerturbation t v N ∧
  (firstCoupling t)^2 * halfCost (afterModes v 1) N <
    3 * (1 - cosineFraction t) * halfNormSq (afterModes v 1) N ∧
  (cosineFraction t + 2 * perturbScale t) * halfCost v N < halfNormSq v N ∧
  (cosineFraction t + 2 * perturbScale t) * halfCost v N <
    halfEnvelope v N ^ 2 * (Real.pi*t)
theorem no_higher_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (v : ℕ → ℝ) {N : ℕ} (hn : 2 ≤ N)
    (h : ¬ ∃ i ∈ Finset.range N, 2 ≤ i ∧ v i ≠ 0) :
    ∃ d q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N := by
  have hr (i : ℕ) (hi : i ∈ Finset.range N) : afterModes v 2 i = 0 := by
    by_cases hlt : i < 2
    · exact if_pos hlt
    rw [afterModes, if_neg hlt]
    by_contra hv
    exact h ⟨i, hi, le_of_not_gt hlt, hv⟩
  have hg (x : ℝ) : halfSeries (afterModes v 2) N x = 0 :=
    by
      unfold halfSeries
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp only [hr i hi, zero_mul]
  have hc : halfCost (afterModes v 2) N = 0 := by
    unfold halfCost
    refine mul_eq_zero.mpr (Or.inr ?_)
    refine Finset.sum_eq_zero ?_
    intro i hi
    simp [hr i hi]
  have he : halfSeries v N = halfSeries v 2 := by
    funext x
    rw [halfSeries_blocks v hn, hg, add_zero]
  rw [he, halfCost_blocks v hn, hc, add_zero]
  exact pair_excess_all ht v
theorem coreTrace_of_obstruction {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ)
    {N : ℕ} (hn : 2 ≤ N)
    (h : ¬ ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N) :
    CoreTrace t v N := by
  have hn' : 1 ≤ N := by omega
  have hg : ¬ LightRemainder t v N := by
    intro hs
    exact h ⟨0, lightRemainder_excess ht v hn' hs⟩
  have hu : UnresolvedTrace t v N := by
    by_contra he
    exact h (excess_of_screened ht v N he)
  have hc : cosineFraction t + 2 * perturbScale t ≤ oddCosRecip t := by
    unfold perturbScale
    linarith only [cosineFraction_gain ht]
  have hb := mul_le_mul_of_nonneg_right hc (halfCost_nonneg v N)
  refine ⟨?_, ?_, ?_, ?_, hb.trans_lt hu.1, hb.trans_lt hu.2.1⟩
  · by_contra hh
    exact h (no_higher_excess ht v hn hh)
  · apply lt_of_not_ge
    intro hs
    exact h ⟨0, _, sq_nonneg _, short_excess ht v hn' hs⟩
  · intro hs
    exact h ⟨0, perturb_excess ht v hn' hs⟩
  · unfold LightRemainder tailAllowance at hg
    rw [div_mul_eq_mul_div, not_le, div_lt_iff₀ (sub_pos.mpr (cosineFraction_bounds ht).2)] at hg
    have hg' := mul_le_mul_of_nonneg_right (cosineFraction_gain ht)
      (halfCost_nonneg (afterModes v 1) N)
    linarith only [hg, hg']
def FiniteCoreBound : Prop :=
  ∀ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ N : ℕ, 3 ≤ N → ∀ u : Fin N → ℚ,
    finiteRatVec N u 0 = 1 → CoreTrace r (finiteRatVec N u) N → ∀ ε : ℚ, 0 < ε →
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess (finiteRatVec N u) N r d q n <
        matrixRatio r (fun i => (b i : ℝ)) * halfCost (finiteRatVec N u) N + ε
theorem FiniteCoreBound.full (h : FiniteCoreBound) : FiniteExcessBound := by
  intro r hr N hn u hu ε hε
  by_cases hc : CoreTrace r (finiteRatVec N u) N
  · obtain ⟨i,hi,hle,_⟩ := hc.1
    have := Finset.mem_range.mp hi
    exact h r hr N (by omega) u hu hc ε hε
  have he : ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries (finiteRatVec N u) N) r d q ≤
        oddCosRecip r * halfCost (finiteRatVec N u) N := by
    by_contra hb
    exact hc (coreTrace_of_obstruction hr _ hn hb)
  obtain ⟨d,q,hq,hd⟩ := he
  exact exists_finite_excess hr _ _ (excess_approx _ _ hq hd) ε hε
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem moving_of_reflected {k : ℕ} (hk : 0 < k) {Γ : Set ℝ} {α : ℝ}
    (hα : 0 < α) (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    {F : ℝ → ℝ} {d s q : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hq : 0 < q)
    (hQ : ((k : ℝ) + 1) * q = 2 * Real.pi * (d + s * α))
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ d + s * t)
    (hr : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) F p)
    (u : Fin (k + 1) → TrigPoly) :
    ∃ A : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      ContinuousOn A (Set.Icc 0 q) ∧
      (∀ i j, A q i j = A 0 (finRotate (k + 1) i) j) ∧
      ∀ z ∈ Set.Icc (0 : ℝ) q, ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
        (∀ i, ∑ j, A z i j * c j = 0) →
        SectorEstimate (k + 1) Γ (∑ j, c j • u j) F q := by
  have hi := diskDensity_integrable hm
  have hp := diskDensity_periodic Γ
  obtain ⟨X, hc, hx, _, hX, hstep⟩ :=
    exists_affine_cuts hd hs hi (diskDensity_range Γ) hp (diskDensity_integral hΓ hm hv hα) hQ
  let f (j : Fin (k + 1)) (x : ℝ) := diskDensity Γ x * trigEval (u j) x
  have hfi (j : Fin (k + 1)) : ∀ a b, IntervalIntegrable (f j) volume a b :=
    trialColumn_integrable hi (u j)
  have hfp (j : Fin (k + 1)) : Function.Periodic (f j) (2 * Real.pi) :=
    trialColumn_periodic hp (u j)
  refine ⟨cutMoments X q f, (continuous_cutMoments hc hfi).continuousOn,
    cutMoments_row_cycle hX hfp, ?_⟩
  intro z _ c _ hz
  let p : TrigPoly := ∑ j, c j • u j
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hper : Function.Periodic (fun x => diskDensity Γ x * (trigEval p x) ^ 2)
      (2 * Real.pi) := by
    intro x
    exact congrArg₂ (· * ·) (hp x) (congrArg (fun r : ℝ => r ^ 2) (trigEval_periodic p x))
  refine sectorEstimate_of_cuts (p := p) hk hq hx hX (fun y => hstep y q hq) hF
    (diskDensity_mul_integrable hm hg) hper (diskDensity_bdryL2 hΓ hm p) (hr p) z ?_
  intro i
  unfold p
  rw [trialMoment_sum hi]
  exact hz i
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem lower_of_weak_support {k : ℕ} (ho : Odd k) (hk : 0 < k)
    {Γ : Set ℝ} {α : ℝ} (ha : 0 < α) (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (hne : ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u)
    {F : ℝ → ℝ} {d s q : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hq : 0 < q)
    (hQ : ((k : ℝ) + 1) * q = 2 * Real.pi * (d + s * α))
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ d + s * t)
    (href : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) F p) :
    Real.pi / q ≤ steklovEig k Γ := by
  apply div_le_of_larger_denominators Real.pi_pos hq
  intro y hy
  let δ := ((k : ℝ) + 1) * (y - q) / (2 * Real.pi)
  have hk1 : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
  have hp : 0 < δ := div_pos (mul_pos hk1 (sub_pos.mpr hy)) Real.two_pi_pos
  have hδ : 2 * Real.pi * δ = ((k : ℝ) + 1) * (y - q) :=
    mul_div_cancel₀ _ Real.two_pi_pos.ne'
  have hc : ((k : ℝ) + 1) * y = 2 * Real.pi * (d + δ + s * α) := by
    calc
      _ = ((k : ℝ) + 1) * q + ((k : ℝ) + 1) * (y - q) := by ring
      _ = _ := by rw [hQ, ← hδ]; ring
  have hsup' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : F t ≤ d + δ + s * t :=
    (hsup t ht).trans (add_le_add (le_add_of_nonneg_right hp.le) le_rfl)
  have hy' := hq.trans hy
  exact lower_of_moving_sectors (F := F) ho hy' hne (trialValues_bdd hΓ)
    (fun u _ => moving_of_reflected hk ha hΓ hm hv (add_pos_of_nonneg_of_pos hd hp)
      hs hy' hc hsup' href u)
theorem steklovEig_lower_of_support {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (he : d + s * α = oddCosRecip α)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t)
    (href : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) oddCosRecip p) :
    Real.pi / (2 * Real.pi * oddCosRecip α / ((k : ℝ) + 1)) ≤ steklovEig k Γ := by
  have hr : 0 < r := by omega
  have hk' : 0 < k := by omega
  have hk1 : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
  have hq := div_pos (mul_pos Real.two_pi_pos (oddCosRecip_bounds ha).1) hk1
  obtain ⟨v, hvi, _⟩ :=
    symmetric_upper_trials (orthogonalTrials_of_oddCosInf ha hr hk le_rfl) 1 one_pos
  have hvol : 0 < volume Γ := by
    rw [hv]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
  refine lower_of_weak_support ho hk' ha.1 hΓ hm hv ⟨v, hvi.transfer hΓ hvol⟩
    hd hs hq ?_ hsup href
  rw [he, mul_div_cancel₀ _ hk1.ne']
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
theorem exists_half_trial (v : ℕ → ℝ) (N : ℕ) (d : ℝ) :
    ∃ p : TrigPoly, (∀ x, trigEval p x = halfSeries v N x - d) ∧
      dirichletEnergy p = 2 * halfCost v N := by
  refine ⟨seriesPoly v N (-d), ?_, seriesPoly_energy v N (-d)⟩
  intro x
  rw [seriesPoly_eval, add_comm, sub_eq_add_neg]
end SteklovOdd

namespace SteklovOdd
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private theorem cancel_two_moments (m : Fin 2 → ℝ) :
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
private theorem tail_integrable_all (α a b : ℝ) :
    IntervalIntegrable (tailWeight α) volume a b := by
  have hle (l r : ℝ) {x y : ℝ} (hxy : x ≤ y) :
      IntervalIntegrable (intervalWeight l r) volume x y := by
    have h : IntervalIntegrable (fun _ => (1 : ℝ)) volume x y :=
      intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le hxy] at h ⊢
    exact h.indicator measurableSet_Ioc
  rcases le_total a b with h | h
  · exact (hle 0 (Real.pi * α / 2) h).add (hle (Real.pi - Real.pi * α / 2) Real.pi h)
  · exact ((hle 0 (Real.pi * α / 2) h).add
      (hle (Real.pi - Real.pi * α / 2) Real.pi h)).symm
theorem symmetric_first_eq_of_tails {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ p : TrigPoly,
      (∫ x in (0 : ℝ)..Real.pi, tailWeight α x * trigEval (p.1, 0) x) = 0 →
      bdryL2 (symArcs α 2) p ≤ oddCosRecip α * dirichletEnergy p) :
    steklovEig 1 (symArcs α 2) = oddCosInf α := by
  refine le_antisymm ?_ ?_
  · simpa only [Nat.cast_one, one_mul] using
      steklovEig_upper_oddCosInf (k := 1) (r := 1) ha one_pos rfl
  obtain ⟨v, hvi, _⟩ := symmetric_upper_trials
    (orthogonalTrials_of_oddCosInf (k := 1) (r := 1) ha one_pos rfl le_rfl) 1 one_pos
  have hsub : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  refine steklovEig_lower ⟨v, hvi⟩ (trialValues_bdd hsub) ?_
  intro u hu
  let P : TrigPoly →ₗ[ℝ] TrigPoly :=
    (LinearMap.fst ℝ (ℕ →₀ ℝ) (ℕ →₀ ℝ)).prod 0
  let m (j : Fin 2) := ∫ x in (0 : ℝ)..Real.pi, tailWeight α x * trigEval (P (u j)) x
  obtain ⟨c, hc, hz⟩ := cancel_two_moments m
  refine ⟨c, hc, ?_⟩
  have hzero : (∫ x in (0 : ℝ)..Real.pi,
      tailWeight α x * trigEval (P (∑ j, c j • u j)) x) = 0 := by
    simp only [map_sum, map_smul]
    rw [trialMoment_sum (k := 1) (tail_integrable_all α) (fun j => P (u j)) c]
    exact hz
  have hmass := h (∑ j, c j • u j) hzero
  rw [oddCosRecip_interior ha, le_inv_mul_iff₀ (zero_lt_one.trans_le (one_le_oddCosInf ha))]
    at hmass
  exact (le_div_iff₀ (hu c hc)).mpr hmass
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
namespace SunParts
private theorem two_windows {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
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
private theorem odd_integral {f : ℝ → ℝ} {a b : ℝ}
    (ho : ∀ x, f (a + b - x) = -f x) : (∫ x in a..b, f x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b) f (a+b)
  rw [show a+b-a = b by ring, show a+b-b = a by ring] at h
  simp only [ho, intervalIntegral.integral_neg] at h
  linarith only [h]
private theorem split_arc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b m : ℝ} (hm : a+b = 2*m)
    (he : ∀ x, f (a+b-x) = f x) (ho : ∀ x, g (a+b-x) = -g x) :
    (∫ x in a..b, (f x + g x)^2) =
      2 * (∫ x in a..m, f x ^ 2) + (∫ x in a..b, g x ^ 2) ∧
    (∫ x in a..b, (f x + g x)^2) =
      2 * (∫ x in m..b, f x ^ 2) + (∫ x in a..b, g x ^ 2) := by
  have hcross : (∫ x in a..b, 2 * f x * g x) = 0 := by
    apply odd_integral (f := fun x => 2 * f x * g x)
    intro x
    rw [he, ho, mul_neg]
  have hf' : Continuous (fun x => f x ^ 2) := hf.pow 2
  have hg' : Continuous (fun x => g x ^ 2) := hg.pow 2
  have hfg' : Continuous (fun x => f x ^ 2 + g x ^ 2) := hf'.add hg'
  have hmid := intervalIntegral.integral_comp_sub_left (a := a) (b := m)
    (fun x => f x ^ 2) (a+b)
  rw [show a+b-m = m by linarith only [hm], show a+b-a = b by ring] at hmid
  simp only [he] at hmid
  have hsum : (∫ x in a..b, (f x + g x)^2) =
      (∫ x in a..b, f x ^ 2) + (∫ x in a..b, g x ^ 2) := by
    have hc : Continuous (fun x => 2 * f x * g x) := (continuous_const.mul hf).mul hg
    have hw (x : ℝ) : (f x + g x)^2 = (f x ^ 2 + g x ^ 2) + 2 * f x * g x := by ring
    simp only [hw]
    rw [intervalIntegral.integral_add (hfg'.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), hcross, add_zero,
      intervalIntegral.integral_add (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf'.intervalIntegrable a m) (hf'.intervalIntegrable m b)] at hsum
  constructor <;> linarith only [hsum, hmid]
private theorem single_sector (p : TrigPoly) {a b t : ℝ} (ht : 0 < t)
    (hlen : b-a = t*Real.pi) (ho : ∀ x, trigEval p (a+b-x) = -trigEval p x) :
    (∫ x in a..b, (trigEval p x)^2) ≤ t * ∫ x in a..b, angularEnergy p x := by
  let w : ℝ → ℝ := fun _ => 1
  have hw : HalfWeight w 1 :=
    ⟨intervalIntegrable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩, by simp [w]⟩
  have hab : a < b := sub_pos.mp (by rw [hlen]; exact mul_pos ht Real.pi_pos)
  have he : a+t*Real.pi = b := by linarith only [hlen]
  have hl : (b-a) / Real.pi = t := by
    rw [hlen, mul_div_cancel_right₀ _ Real.pi_pos.ne']
  have hz : (∫ x in (0 : ℝ)..Real.pi, w x * trigEval p (a+(b-a)/Real.pi*x)) = 0 := by
    have hu := half_angular_substitution (trigEval p) a t
    rw [he, odd_integral (a := a) (b := b) ho] at hu
    simpa only [w, one_mul, hl] using (mul_eq_zero.mp hu).resolve_left ht.ne'
  have hu := halfTrace_bound ⟨zero_lt_one, le_rfl⟩ hw (halfEstimate_full hw) p hab hz
  simp only [halfMass, w, one_mul, hl, oddCosRecip_one] at hu
  have hr := half_angular_substitution (fun x => (trigEval p x)^2) a t
  rw [he] at hr
  exact hr.symm.le.trans (mul_le_mul_of_nonneg_left hu ht.le)
private theorem sector_sum (p : TrigPoly) {h : ℝ}
    (hh : 0 < h) (hle : h ≤ Real.pi / 2) :
    (∫ x in -h..h, angularEnergy p x) +
    (∫ x in Real.pi-h..Real.pi+h, angularEnergy p x) ≤ dirichletEnergy p := by
  let f := angularEnergy p
  have hc := continuous_angularEnergy p
  have ht := (angularEnergy_periodic p).intervalIntegral_add_eq (-h) 0
  rw [zero_add, angularEnergy_total] at ht
  calc
    _ ≤ (∫ x in -h..h, f x) + (∫ x in h..-h+2*Real.pi, f x) := by
      exact add_le_add le_rfl (intervalIntegral.integral_mono_interval
        (by linarith only [hle] : h ≤ Real.pi-h)
        (by linarith only [hh] : Real.pi-h ≤ Real.pi+h)
        (by linarith only [hle] : Real.pi+h ≤ -h+2*Real.pi)
        (f := angularEnergy p) (Filter.Eventually.of_forall (angularEnergy_nonneg p)) (hc.intervalIntegrable _ _))
    _ = _ := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-h) h) (hc.intervalIntegrable h (-h+2*Real.pi))).trans ht
private theorem cosine_bound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (p : TrigPoly)
    (hs : p.2 = 0)
    (hz : (∫ x in (0 : ℝ)..Real.pi, tailWeight t x * trigEval p x) = 0) :
    2 * tailMass t (trigEval p) ≤ oddCosRecip t * dirichletEnergy p := by
  have he (x : ℝ) : angularEnergy p (-x) = angularEnergy p x := by
    have hz₁ (n : ℕ) : sineCoeff p n = 0 := by simp [sineCoeff, hs]
    simp only [angularEnergy, angularEntry, hz₁, mul_zero, zero_mul, sub_self, add_zero,
      mul_neg, Real.cos_neg]
  have hr (x : ℝ) : angularEnergy p (2 * Real.pi - x) = angularEnergy p x := by
    rw [sub_eq_neg_add, angularEnergy_periodic p (-x), he]
  have h : (∫ x in (0 : ℝ)..Real.pi, angularEnergy p x) =
      ∫ x in Real.pi..2 * Real.pi, angularEnergy p x := by
    calc
      _ = ∫ x in (0 : ℝ)..Real.pi, angularEnergy p (2 * Real.pi - x) := by simp only [hr]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left, sub_zero,
          show 2 * Real.pi - Real.pi = Real.pi by ring]
  have hc := continuous_angularEnergy p
  have htot := angularEnergy_total p
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ Real.pi) (hc.intervalIntegrable _ _), ← h] at htot
  have harg (x : ℝ) : 0 + (Real.pi - 0) / Real.pi * x = x := by
    rw [sub_zero, div_self Real.pi_pos.ne', one_mul, zero_add]
  have hh := halfTrace_bound ⟨ht.1, ht.2.le⟩ (tailWeight_valid ht) (halfEstimate_tails ht) p
    Real.pi_pos (by simpa only [harg] using hz)
  simp only [harg] at hh
  rw [tailWeight_mass ht (analyticOnNhd_trigEval p).continuous] at hh
  rw [← htot, mul_add]
  linarith only [hh]
theorem symmetric_trace {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (p : TrigPoly)
    (hz : (∫ x in (0 : ℝ)..Real.pi, tailWeight t x * trigEval (p.1,0) x) = 0) :
    bdryL2 (symArcs t 2) p ≤ oddCosRecip t * dirichletEnergy p := by
  let c : TrigPoly := (p.1, 0)
  let s : TrigPoly := (0, p.2)
  let h := Real.pi*t/2
  have hh : 0 < h := half_pos (mul_pos Real.pi_pos ht.1)
  have hle : h ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le ht.2.le) zero_le_two
  have hsum (x : ℝ) : trigEval p x = trigEval c x + trigEval s x := by
    simp [trigEval, c, s]
  have henergy : dirichletEnergy p = dirichletEnergy c + dirichletEnergy s := by
    simp [dirichletEnergy, c, s, mul_add]
  have hc (x : ℝ) : trigEval c (-x) = trigEval c x := by
    simp [trigEval, c, mul_neg]
  have hs (x : ℝ) : trigEval s (-x) = -trigEval s x := by
    simp [trigEval, s, Finsupp.sum, Finset.sum_neg_distrib, mul_neg]
  have hc₁ (x : ℝ) : trigEval c (-h+h-x) = trigEval c x := by
    rw [neg_add_cancel, zero_sub, hc]
  have hs₁ (x : ℝ) : trigEval s (-h+h-x) = -trigEval s x := by
    rw [neg_add_cancel, zero_sub, hs]
  have hc₂ (x : ℝ) : trigEval c (Real.pi-h+(Real.pi+h)-x) = trigEval c x := by
    rw [show Real.pi-h+(Real.pi+h)-x = -x+2*Real.pi by ring, trigEval_periodic c (-x), hc]
  have hs₂ (x : ℝ) : trigEval s (Real.pi-h+(Real.pi+h)-x) = -trigEval s x := by
    rw [show Real.pi-h+(Real.pi+h)-x = -x+2*Real.pi by ring, trigEval_periodic s (-x), hs]
  have hfc := (analyticOnNhd_trigEval c).continuous
  have hfs := (analyticOnNhd_trigEval s).continuous
  have he₁ := (split_arc hfc hfs (a := -h) (b := h) (m := 0) (by ring) hc₁ hs₁).2
  have he₂ := (split_arc hfc hfs (a := Real.pi-h) (b := Real.pi+h) (m := Real.pi)
    (by ring) hc₂ hs₂).1
  have ha := single_sector s (a := -h) (b := h) ht.1 (by unfold h; ring) hs₁
  have hb := single_sector s (a := Real.pi-h) (b := Real.pi+h) ht.1 (by unfold h; ring) hs₂
  have hsin := add_le_add ha hb
  rw [← mul_add] at hsin
  have hsin' := (hsin.trans (mul_le_mul_of_nonneg_left (sector_sum s hh hle) ht.1.le)).trans
    (mul_le_mul_of_nonneg_right (lt_oddCosRecip ht).le (energy_nonneg s))
  have hcos := cosine_bound ht c rfl hz
  have hp : Function.Periodic (fun x => (trigEval p x)^2) (2 * Real.pi) := by
    intro x
    simp only [trigEval_periodic p x]
  rw [bdryL2, two_windows ht (f := fun x => (trigEval p x)^2)
    ((analyticOnNhd_trigEval p).continuous.pow 2) hp,
    henergy, mul_add]
  simp only [hsum]
  rw [he₁, he₂]
  rw [tailMass] at hcos
  linarith only [hcos, hsin']
end SunParts
theorem symmetric_first_eq_oddCosInf {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    steklovEig 1 (symArcs t 2) = oddCosInf t :=
  symmetric_first_eq_of_tails ht (SunParts.symmetric_trace ht)
theorem oddCosInf_le_symmetric_first {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    oddCosInf t ≤ steklovEig 1 (symArcs t 2) :=
  (symmetric_first_eq_oddCosInf ht).ge
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private noncomputable def sectorFold (a b x : ℝ) : ℝ :=
  a + (b-a) / Real.pi * min x (2 * Real.pi - x)
def reflectedSector (Γ : Set ℝ) (a b : ℝ) : Set ℝ :=
  Ico (0 : ℝ) (2 * Real.pi) ∩
    {x | toIcoMod Real.two_pi_pos 0 (sectorFold a b x) ∈ Γ}
theorem reflectedSector_sub (Γ : Set ℝ) (a b : ℝ) :
    reflectedSector Γ a b ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
theorem reflectedSector_measurable {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (a b : ℝ) : MeasurableSet (reflectedSector Γ a b) := by
  have hc : Continuous (sectorFold a b) :=
    continuous_const.add (continuous_const.mul
      (continuous_id.min (continuous_const.sub continuous_id)))
  have he : {x | toIcoMod Real.two_pi_pos 0 (sectorFold a b x) ∈ Γ} =
      ⋃ j : ℤ, (fun x => sectorFold a b x - j • (2 * Real.pi)) ⁻¹' Γ := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    constructor
    · intro hx
      exact ⟨toIcoDiv Real.two_pi_pos 0 (sectorFold a b x), hx⟩
    · rintro ⟨j, hj⟩
      have hh : toIcoMod Real.two_pi_pos 0 (sectorFold a b x - j • (2 * Real.pi)) =
          sectorFold a b x - j • (2 * Real.pi) :=
        (toIcoMod_eq_self Real.two_pi_pos).mpr (by simpa only [zero_add] using hs hj)
      rw [toIcoMod_sub_zsmul] at hh
      rwa [hh]
  unfold reflectedSector
  rw [he]
  exact measurableSet_Ico.inter (MeasurableSet.iUnion fun _ =>
    hm.preimage (hc.sub continuous_const).measurable)
private theorem sector_fold_density {Γ : Set ℝ} {a b x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    diskDensity (reflectedSector Γ a b) x = diskDensity Γ (sectorFold a b x) := by
  rw [diskDensity_eqOn _ hx]
  by_cases hh : toIcoMod Real.two_pi_pos 0 (sectorFold a b x) ∈ Γ <;>
    simp [reflectedSector, diskDensity, hx, hh]
theorem integral_reflectedSector {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ x, f (2 * Real.pi - x) = f x) :
    (∫ x in reflectedSector Γ a b, f x) =
      2 * ∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ a b x * f x := by
  let D := reflectedSector Γ a b
  let g (x : ℝ) := diskDensity D x * f x
  have hd : MeasurableSet D := reflectedSector_measurable hs hm a b
  have hi : ∀ u v, IntervalIntegrable g volume u v := diskDensity_mul_integrable hd hf
  have hleft (x : ℝ) (hx : x ∈ Icc (0 : ℝ) Real.pi) :
      diskDensity D x = sectorWeight Γ a b x := by
    have hu : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨hx.1, by linarith only [hx.2, Real.pi_pos]⟩
    unfold D
    rw [sector_fold_density hu, sectorFold, sectorWeight, min_eq_left (by linarith only [hx.2])]
  have hright : (∫ x in (0 : ℝ)..Real.pi, g (2 * Real.pi - x)) =
      ∫ x in Real.pi..2 * Real.pi, g x := by
    rw [intervalIntegral.integral_comp_sub_left g, sub_zero,
      show 2 * Real.pi - Real.pi = Real.pi by ring]
  rw [← diskDensity_mul_integral (reflectedSector_sub Γ a b) hd f]
  change (∫ x in (0 : ℝ)..2 * Real.pi, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi _ _),
    ← hright, two_mul (∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ a b x * f x)]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact congrArg (· * f x) (hleft x hx)
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    change diskDensity D (2 * Real.pi - x) * f (2 * Real.pi - x) =
      sectorWeight Γ a b x * f x
    rw [he, ← hleft x hx]
    rcases hx.1.eq_or_lt with h | h
    · subst x
      rw [sub_zero, ← zero_add (2 * Real.pi), diskDensity_periodic D 0]
    · have h₁ : 2 * Real.pi - x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith only [hx.2, Real.pi_pos], sub_lt_self _ h⟩
      have h₂ : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨hx.1, by linarith only [hx.2, Real.pi_pos]⟩
      unfold D
      rw [sector_fold_density h₁, sector_fold_density h₂]
      simp only [sectorFold, sub_sub_cancel, min_comm (2 * Real.pi - x) x]
theorem volume_reflectedSector {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) {a b t : ℝ} (hw : HalfWeight (sectorWeight Γ a b) t) :
    volume (reflectedSector Γ a b) = ENNReal.ofReal (2 * Real.pi * t) := by
  have hfin : volume (reflectedSector Γ a b) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (reflectedSector_sub Γ a b)) ?_)
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have he := integral_reflectedSector hs hm a b
    (f := fun _ => (1 : ℝ)) continuous_const (fun _ => rfl)
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hw.mass, ← mul_assoc] at he
  exact (ENNReal.ofReal_toReal hfin).symm.trans (congrArg ENNReal.ofReal he)
private theorem reflected_halfSeries (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    halfSeries v N (2 * Real.pi - x) = halfSeries v N x := by
  unfold halfSeries
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_sub, Real.cos_nat_mul_two_pi_sub]
theorem halfEstimate_of_first_lower {Γ : Set ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hw : HalfWeight (sectorWeight Γ a b) t)
    (hl : oddCosInf t ≤ steklovEig 1 (reflectedSector Γ a b)) :
    HalfEstimate (sectorWeight Γ a b) t := by
  intro v N
  let w := sectorWeight Γ a b
  let d := halfMean w (halfSeries v N) t
  let f (x : ℝ) := halfSeries v N x - d
  have hc := continuous_halfSeries v N
  have hf : Continuous f := hc.sub continuous_const
  have he (x : ℝ) : f (2 * Real.pi - x) = f x := by
    simp only [f, reflected_halfSeries]
  have hz : (∫ x in (0 : ℝ)..Real.pi, w x * f x) = 0 := by
    have hi := hw.integrable.mul_continuousOn hc.continuousOn
    have hj := hw.integrable.mul_continuousOn
      (show Continuous (fun _ : ℝ => d) from continuous_const).continuousOn
    have hmean : d * (Real.pi * t) = ∫ x in (0 : ℝ)..Real.pi, w x * halfSeries v N x :=
      div_mul_cancel₀ _ (mul_pos Real.pi_pos ht.1).ne'
    have hw' : (∫ x in (0 : ℝ)..Real.pi, w x) = Real.pi * t := hw.mass
    simp only [f, mul_sub]
    rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_mul_const, hw',
      mul_comm _ d, hmean, sub_self]
  obtain ⟨p, hp, hE⟩ := exists_half_trial v N d
  have hpf : trigEval p = f := funext hp
  have hpz : (∫ x in reflectedSector Γ a b, trigEval p x) = 0 := by
    rw [hpf, integral_reflectedSector hs hm a b hf he, hz, mul_zero]
  have hpm : bdryL2 (reflectedSector Γ a b) p = 2 * halfMass w f := by
    unfold bdryL2
    rw [hpf, integral_reflectedSector hs hm a b (f := fun x => f x ^ 2)
      (hf.pow 2) (fun x => by rw [he]), halfMass]
  have hv : 0 < volume (reflectedSector Γ a b) := by
    rw [volume_reflectedSector hs hm hw]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ht.1)
  have h := (mul_le_mul_of_nonneg_right hl (mass_nonneg _ p)).trans
    (first_mul_mass_le (reflectedSector_sub Γ a b)
      (reflectedSector_measurable hs hm a b) hv p hpz)
  rw [hpm, hE] at h
  refine ⟨d, ?_⟩
  rw [oddCosRecip_interior ht, le_inv_mul_iff₀ (zero_lt_one.trans_le (one_le_oddCosInf ht))]
  change oddCosInf t * halfMass w f ≤ halfCost v N
  linarith only [h]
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
theorem wx_positive_support {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) :
    ∃ d s : ℝ, 0 < d ∧ 0 < s ∧ d + s * α = oddCosRecip α ∧
      ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t := by
  have hlt : oddCosRecip α < oddCosRecip 1 := by
    rw [oddCosRecip_one]
    exact oddCosRecip_lt_one ha
  obtain ⟨d, s, hd, hs, he, hsup⟩ :=
    affine_support_of_concave oddCosRecip_concave_closed oddCosRecip_zero ha hlt.le
  refine ⟨d, s, hd.lt_of_ne ?_, hs.lt_of_ne ?_, he, hsup⟩
  · intro h
    subst d
    have H := oddCosRecip_div_at_zero.eventually (eventually_gt_atTop s)
    have H' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := by
      have h₁ : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, h₁] with t ht ht₁
      exact ⟨ht, ht₁⟩
    obtain ⟨t, ht, ht'⟩ := (H.and H').exists
    have hv := hsup t ⟨ht'.1.le, ht'.2.le⟩
    rw [zero_add] at hv
    exact (not_lt_of_ge hv) ((lt_div_iff₀ ht'.1).mp ht)
  · intro h
    subst s
    have hv := hsup 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_mul, add_zero] at hv he
    exact hlt.not_ge (hv.trans he.le)
private theorem wx_lower_for_centered {k : ℕ} (hk : 0 < k)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {d s q : ℝ} (hq : 0 < q)
    (hsup : ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t)
    {X : ℝ → ℝ} (hx : StrictMono X)
    (hX : ∀ y, X (y + ((k : ℝ) + 1) * q) = X y + 2 * Real.pi)
    (hstep : ∀ y : ℝ, ∃ t ∈ Icc (0 : ℝ) 1,
      (∫ x in X y..X (y + q), diskDensity Γ x) = (X (y + q) - X y) * t ∧
      (X (y + q) - X y) * (d + s * t) = q)
    (p : TrigPoly) (hr : ReflectedBound (diskDensity Γ) oddCosRecip p) (z : ℝ)
    (hz : ∀ i : Fin (k + 1),
      (∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
        diskDensity Γ x * trigEval p x) = 0)
    (hp : 0 < bdryL2 Γ p) :
    Real.pi / q ≤ dirichletEnergy p / bdryL2 Γ p := by
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hper : Function.Periodic (fun x => diskDensity Γ x * (trigEval p x) ^ 2)
      (2 * Real.pi) := by
    intro x
    exact congrArg₂ (· * ·) (diskDensity_periodic Γ x)
      (congrArg (fun r : ℝ => r ^ 2) (trigEval_periodic p x))
  obtain ⟨w, t, B, E, hB, hE, hcost, hpos, hlocal⟩ :=
    sectorEstimate_of_cuts (p := p) hk hq hx hX hstep hsup
      (diskDensity_mul_integrable hm hg) hper (diskDensity_bdryL2 hΓ hm p) hr z hz
  rw [hB] at hp
  rw [hB, hE]
  exact sectorRayleigh Real.pi_pos hq hcost hpos hlocal hp
private theorem wx_centered_trial {k : ℕ} (ho : Odd k)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hne : (trialMaxima k Γ).Nonempty)
    {X : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hc : Continuous X)
    (hX : ∀ y, X (y + ((k : ℝ) + 1) * q) = X y + 2 * Real.pi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℝ) (p : TrigPoly), z ∈ Icc (0 : ℝ) q ∧ bdryL2 Γ p = 1 ∧
      (∀ i : Fin (k + 1),
        (∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
          diskDensity Γ x * trigEval p x) = 0) ∧
      dirichletEnergy p < steklovEig k Γ + ε := by
  have hlt : sInf (trialMaxima k Γ) < steklovEig k Γ + ε :=
    lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨u, hu, rfl⟩, hmax⟩ := exists_lt_of_csInf_lt hne hlt
  have hi := diskDensity_integrable hm
  let f (j : Fin (k + 1)) (x : ℝ) := diskDensity Γ x * trigEval (u j) x
  have hfi (j : Fin (k + 1)) : ∀ a b, IntervalIntegrable (f j) volume a b :=
    trialColumn_integrable hi (u j)
  have hfp (j : Fin (k + 1)) : Function.Periodic (f j) (2 * Real.pi) :=
    trialColumn_periodic (diskDensity_periodic Γ) (u j)
  obtain ⟨z, hz, c, hc', hzero⟩ := exists_zero_cutMoments ho hq.le hc hX hfi hfp
  let p : TrigPoly := ∑ j, c j • u j
  have hp : 0 < bdryL2 Γ p := hu c hc'
  let a := (Real.sqrt (bdryL2 Γ p))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have ha2 : a ^ 2 = (bdryL2 Γ p)⁻¹ := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hp.le]
  refine ⟨z, a • p, hz, ?_, ?_, ?_⟩
  · rw [mass_scale Γ p ha.ne', ha2, inv_mul_cancel₀ hp.ne']
  · intro i
    have hz' : (∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
        diskDensity Γ x * trigEval p x) = 0 := by
      unfold p
      rw [trialMoment_sum hi]
      exact hzero i
    have hv (x : ℝ) : diskDensity Γ x * trigEval (a • p) x =
        a * (diskDensity Γ x * trigEval p x) := by
      rw [trigEval_scale p ha.ne', mul_left_comm]
    simp only [hv, intervalIntegral.integral_const_mul, hz', mul_zero]
  · have htrial : trialQuot Γ u c ≤ rayleighMax k Γ u :=
      le_csSup (trialValues_bdd hΓ u hu) ⟨c, hc', rfl⟩
    rw [energy_scale p ha.ne', ha2, mul_comm, ← div_eq_mul_inv]
    exact htrial.trans_lt hmax
theorem exists_wxCut {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α q : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1)
    (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (hq : 0 < q) (hQ : ((k : ℝ)+1) * q = 2 * Real.pi * oddCosRecip α)
    (he : steklovEig k Γ = Real.pi / q)
    (href : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) oddCosRecip p) :
    Nonempty (WXCut k Γ α q) := by
  obtain ⟨d, s, hd, hs, ht, hsup⟩ := wx_positive_support ha
  have hQ' : ((k : ℝ)+1) * q = 2 * Real.pi * (d + s * α) := by rw [ht, hQ]
  obtain ⟨X, hc, hx, h0, hX, hstep⟩ :=
    exists_affine_cuts hd hs.le (diskDensity_integrable hm) (diskDensity_range Γ)
      (diskDensity_periodic Γ) (diskDensity_integral hΓ hm hv ha.1) hQ'
  have hr : 0 < r := by omega
  have hk' : 0 < k := by omega
  obtain ⟨v, hvi, _⟩ :=
    symmetric_upper_trials (orthogonalTrials_of_oddCosInf ha hr hk le_rfl) 1 one_pos
  have hvol : 0 < volume Γ := by
    rw [hv]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
  have hne : (trialMaxima k Γ).Nonempty :=
    ⟨rayleighMax k Γ v, v, hvi.transfer hΓ hvol, rfl⟩
  have hε (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  choose z p hz hp hz' hu using fun j => wx_centered_trial ho hΓ hm hne hq hc hX (hε j)
  have hlow (j : ℕ) : Real.pi / q ≤ dirichletEnergy (p j) := by
    have hl := wx_lower_for_centered hk' hΓ hm hq hsup hx hX
      (fun y => hstep y q hq) (p j) (href (p j)) (z j) (hz' j) (by rw [hp]; exact one_pos)
    rwa [hp, div_one] at hl
  have hupper : Tendsto (fun j : ℕ => steklovEig k Γ + 1 / ((j : ℝ) + 1))
      atTop (𝓝 (Real.pi / q)) := by
    have hconst : Tendsto (fun _ : ℕ => steklovEig k Γ) atTop (𝓝 (steklovEig k Γ)) :=
      tendsto_const_nhds
    have h := hconst.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    rw [← he]
    exact h
  have hlim : Tendsto (fun j => dirichletEnergy (p j)) atTop (𝓝 (Real.pi / q)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow
      (fun j => (hu j).le)
  obtain ⟨z₀, hz₀, φ, hφ, hφz⟩ := isCompact_Icc.tendsto_subseq hz
  exact ⟨⟨d, s, X, z₀, z ∘ φ, p ∘ φ, hd, hs, hsup, ht, hc, hx, h0, hX,
    fun y => hstep y q hq, hz₀, fun j => hz (φ j), hφz, fun j => hp (φ j),
    fun j => hz' (φ j), hlim.comp hφ.tendsto_atTop⟩⟩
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
theorem cell_moment_transport {Γ : Set ℝ} (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) {m : ℕ} (hm₀ : 0 < m) {a b ϕ : ℝ} (i : ℕ)
    (hlen : b - a = 2 * Real.pi / (m : ℝ))
    (hphase : (m : ℝ) * (a - ϕ) = (i : ℝ) * (2 * Real.pi)) :
    (∫ x in a..b, diskDensity Γ x * Real.cos ((m : ℝ) * (x - ϕ))) =
      (∫ x in reflectedSector Γ a b, Real.cos (2*x)) / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm₀
  let l := (b - a) / Real.pi
  have hL : (m : ℝ) * l = 2 := by
    unfold l
    rw [← mul_div_assoc, hlen, mul_div_cancel₀ _ hm'.ne',
      mul_div_cancel_right₀ _ Real.pi_pos.ne']
  have hb : a + l * Real.pi = b := by
    unfold l
    rw [div_mul_cancel₀ _ Real.pi_pos.ne', add_comm, sub_add_cancel]
  have hc : Continuous (fun x : ℝ => Real.cos (2*x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have he (x : ℝ) : Real.cos (2 * (2 * Real.pi - x)) = Real.cos (2*x) := by
    rw [show 2 * (2 * Real.pi - x) = ((2 : ℕ) : ℝ) * (2 * Real.pi) - 2*x by
      rw [Nat.cast_ofNat, mul_sub], Real.cos_nat_mul_two_pi_sub]
  have hsub := half_angular_substitution
    (fun x => diskDensity Γ x * Real.cos ((m : ℝ) * (x - ϕ))) a l
  rw [hb] at hsub
  have hh (x : ℝ) : Real.cos ((m : ℝ) * (a + l * x - ϕ)) = Real.cos (2*x) := by
    rw [show a + l * x - ϕ = l * x + (a - ϕ) by ring, mul_add, ← mul_assoc, hL,
      hphase, Real.cos_add_nat_mul_two_pi]
  simp only [hh] at hsub
  rw [← hsub, integral_reflectedSector hs hm a b hc he]
  unfold sectorWeight
  apply (eq_div_iff hm'.ne').mpr
  rw [mul_comm _ (m : ℝ), ← mul_assoc, hL]
theorem odd_moment_of_cell_moments {Γ : Set ℝ} {α : ℝ} {m : ℕ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hm₀ : 0 < m) (a : ℕ → ℝ)
    (hlen : ∀ i : Fin m, a (i.val+1) - a i.val = 2 * Real.pi / (m : ℝ))
    (hcell : ∀ i : Fin m,
      (∫ x in reflectedSector Γ (a i.val) (a (i.val+1)), Real.cos (2*x)) =
        2 * Real.sin (Real.pi * α)) :
    (∫ x in Γ, Real.cos ((m : ℝ) * (x - a 0))) = 2 * Real.sin (Real.pi * α) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm₀
  have hpos (i : ℕ) (hi : i ≤ m) :
      (m : ℝ) * (a i - a 0) = (i : ℝ) * (2 * Real.pi) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hwidth : a (i+1) - a i = 2 * Real.pi / (m : ℝ) := hlen ⟨i, hi⟩
      rw [show a (i+1) - a 0 = (a i - a 0) + (a (i+1) - a i) by ring,
        mul_add, ih (Nat.le_of_succ_le hi), hwidth, mul_div_cancel₀ _ hm'.ne',
        Nat.cast_succ, add_mul, one_mul]
  have hend : a m = a 0 + 2 * Real.pi := by
    have he := mul_left_cancel₀ hm'.ne' (hpos m le_rfl)
    linarith only [he]
  let f (x : ℝ) := Real.cos ((m : ℝ) * (x - a 0))
  let g (x : ℝ) := diskDensity Γ x * f x
  have hf : Continuous f :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hg : ∀ s t, IntervalIntegrable g volume s t := diskDensity_mul_integrable hm hf
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro x
    unfold f
    rw [show x + 2 * Real.pi - a 0 = (x - a 0) + 2 * Real.pi by ring,
      mul_add, Real.cos_add_nat_mul_two_pi]
  have hpg : Function.Periodic g (2 * Real.pi) := (diskDensity_periodic Γ).mul hp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := m)
    (fun i _ => hg (a i) (a (i+1)))
  rw [← Fin.sum_univ_eq_sum_range, hend, hpg.intervalIntegral_add_eq (a 0) 0, zero_add] at hsum
  change (∫ x in Γ, f x) = _
  rw [← diskDensity_mul_integral hs hm f]
  change (∫ x in (0 : ℝ)..2 * Real.pi, g x) = _
  rw [← hsum]
  calc
    _ = ∑ _i : Fin m, (2 * Real.sin (Real.pi * α)) / (m : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (cell_moment_transport hs hm hm₀ i.val (hlen i) (hpos i.val i.isLt.le)).trans
        (congrArg (· / (m : ℝ)) (hcell i))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hm'.ne']
theorem odd_moment_of_reflected_cells {Γ : Set ℝ} {α : ℝ} {m : ℕ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm₀ : 0 < m) (a : ℕ → ℝ)
    (hlen : ∀ i : Fin m, a (i.val+1) - a i.val = 2 * Real.pi / (m : ℝ))
    (hcell : ∀ i : Fin m,
      volume (reflectedSector Γ (a i.val) (a (i.val+1)) \ symArcs α 2) = 0 ∧
      volume (symArcs α 2 \ reflectedSector Γ (a i.val) (a (i.val+1))) = 0) :
    (∫ x in Γ, Real.cos ((m : ℝ) * (x - a 0))) = 2 * Real.sin (Real.pi * α) :=
  odd_moment_of_cell_moments hs hm hm₀ a hlen
    (fun i => second_moment_of_symmetric ha (hcell i).1 (hcell i).2)
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem reflectedSector_sine_zero {Γ : Set ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ) (a b : ℝ) :
    (∫ x in reflectedSector Γ a b, Real.sin (2*x)) = 0 := by
  let D := reflectedSector Γ a b
  let g (x : ℝ) := diskDensity D x * Real.sin (2*x)
  have he (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) Real.pi) :
      diskDensity D (2 * Real.pi - x) = diskDensity D x := by
    have hu : 2 * Real.pi - x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith only [hx.2, Real.pi_pos], sub_lt_self _ hx.1⟩
    have hv : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨hx.1.le, by linarith only [hx.2, Real.pi_pos]⟩
    have hmem : 2 * Real.pi - x ∈ D ↔ x ∈ D := by
      change (2 * Real.pi - x ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
        toIcoMod Real.two_pi_pos 0 (a + (b-a)/Real.pi *
          min (2 * Real.pi - x) (2 * Real.pi - (2 * Real.pi - x))) ∈ Γ) ↔
        (x ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
        toIcoMod Real.two_pi_pos 0 (a + (b-a)/Real.pi * min x (2 * Real.pi - x)) ∈ Γ)
      rw [sub_sub_cancel, min_comm (2 * Real.pi - x), and_iff_right hu, and_iff_right hv]
    rw [diskDensity_eqOn D hu, diskDensity_eqOn D hv]
    by_cases h : x ∈ D
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]
  have hg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) Real.pi) :
      g (2 * Real.pi - x) = -g x := by
    have hsin : Real.sin (2 * (2 * Real.pi - x)) = -Real.sin (2*x) := by
      rw [show 2 * (2 * Real.pi - x) = (2 * Real.pi - 2*x) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi,
        zero_mul, one_mul, zero_sub]
    unfold g
    rw [hsin]
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simp
    · rw [he x ⟨h, hx.2⟩, mul_neg]
  have hright : (∫ x in Real.pi..2 * Real.pi, g x) = -(∫ x in (0 : ℝ)..Real.pi, g x) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) g (2 * Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
    rw [← h, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact hg x hx
  have hd : MeasurableSet D := reflectedSector_measurable hs hm a b
  have hi : ∀ u v, IntervalIntegrable g volume u v := diskDensity_mul_integrable hd
    (g := fun x => Real.sin (2*x)) (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [← diskDensity_mul_integral (reflectedSector_sub Γ a b) hd (fun x => Real.sin (2*x))]
  change (∫ x in (0 : ℝ)..2 * Real.pi, g x) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi _ _),
    hright, add_neg_cancel]
private theorem phase_moment_upper {E : Set ℝ} {t : ℝ}
    (hs : E ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2 * Real.pi * t))
    (ht : t ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    (∫ x in E, Real.cos (2*(x-β))) ≤ 2 * Real.sin (Real.pi*t) := by
  let D := Ico (0 : ℝ) (2 * Real.pi)
  let f := phaseScore t 2 β
  have hc : Continuous (fun x : ℝ => Real.cos (2*(x-β))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hf : Continuous f := by
    unfold f phaseScore
    rw [Nat.cast_ofNat]
    exact hc.sub continuous_const
  have hi : IntegrableOn (E.indicator f) D volume :=
    (show IntegrableOn f D volume from
      hf.integrableOn_Icc.mono_set Ico_subset_Icc_self).indicator hm
  have hj : IntegrableOn (fun x => max (f x) 0) D volume :=
    (hf.max continuous_const).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have h : (∫ x in D, E.indicator f x) ≤ ∫ x in D, max (f x) 0 := by
    apply integral_mono hi hj
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact le_max_left _ _
    · rw [indicator_of_notMem hx]
      exact le_max_right _ _
  rw [setIntegral_indicator hm, inter_eq_self_of_subset_right hs] at h
  unfold D f at h
  rw [integral_phaseScore_pos (m := 2) ht (Nat.succ_pos 1)] at h
  have hE := hs.trans Ico_subset_Icc_self
  have h₁ : IntegrableOn (fun x => Real.cos (2*(x-β))) E volume :=
    hc.integrableOn_Icc.mono_set hE
  have h₂ : IntegrableOn (fun _ : ℝ => Real.cos (Real.pi * t)) E volume :=
    continuous_const.integrableOn_Icc.mono_set hE
  unfold phaseScore at h
  rw [Nat.cast_ofNat, integral_sub h₁ h₂, setIntegral_const, smul_eq_mul, Measure.real, hv,
    ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos ht.1).le] at h
  linarith only [h]
private theorem phase_moment_eq {Γ : Set ℝ} {α ϕ : ℝ} {m : ℕ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hMeas : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m)
    (he : ∀ᵐ x ∂volume, x ∈ Γ ↔ x ∈ rotSet ϕ (symArcs α m)) :
    (∫ x in Γ, Real.cos ((m : ℝ)*(x-ϕ))) = 2 * Real.sin (Real.pi*α) := by
  let D := Set.Ico (0 : ℝ) (2 * Real.pi)
  let f := phaseScore α m ϕ
  have hi : (∫ x in D, max (f x) 0) = ∫ x in D, Γ.indicator f x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (μ := volume)
      (show MeasurableSet D from measurableSet_Ico)] with x hx hD
    have hs : x ∈ Γ ↔ 0 ≤ f x := hx.trans (mem_rotSet_iff_phaseScore ha hm hD)
    by_cases h : x ∈ Γ
    · rw [Set.indicator_of_mem h, max_eq_left (hs.mp h)]
    · rw [Set.indicator_of_notMem h, max_eq_right (not_le.mp (mt hs.mpr h)).le]
  rw [setIntegral_indicator hMeas, Set.inter_eq_self_of_subset_right hΓ] at hi
  unfold D f at hi
  rw [integral_phaseScore_pos ha hm] at hi
  have hsub := hΓ.trans Ico_subset_Icc_self
  have hc : Continuous (fun x => Real.cos ((m : ℝ) * (x - ϕ))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have h₁ : IntegrableOn (fun x => Real.cos ((m : ℝ) * (x - ϕ))) Γ volume :=
    hc.integrableOn_Icc.mono_set hsub
  have h₂ : IntegrableOn (fun _ : ℝ => Real.cos (Real.pi * α)) Γ volume :=
    continuous_const.integrableOn_Icc.mono_set hsub
  unfold phaseScore at hi
  rw [integral_sub h₁ h₂, setIntegral_const, smul_eq_mul, Measure.real, hv,
    ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos ha.1).le] at hi
  linarith only [hi]
private theorem optimal_axis {Γ : Set ℝ} {t β : ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * t))
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : (∫ x in Γ, Real.sin (2*x)) = 0)
    (he : ∀ᵐ x ∂volume, x ∈ Γ ↔ x ∈ rotSet β (symArcs t 2)) :
    Real.sin (2*β) = 0 ∧ (Real.cos (2*β) = 1 ∨ Real.cos (2*β) = -1) := by
  let C := ∫ x in Γ, Real.cos (2*x)
  let T := 2 * Real.sin (Real.pi*t)
  have hpos : 0 < T := mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos ht.1) (by simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos))
  have hsub := hs.trans Ico_subset_Icc_self
  have hc : Continuous (fun x : ℝ => Real.cos (2*x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsi : Continuous (fun x : ℝ => Real.sin (2*x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hmom (u : ℝ) : (∫ x in Γ, Real.cos (2*(x-u))) = C * Real.cos (2*u) := by
    have hc' : Integrable (fun x : ℝ => Real.cos (2*x)) (volume.restrict Γ) :=
      hc.integrableOn_Icc.mono_set hsub
    have hs' : Integrable (fun x : ℝ => Real.sin (2*x)) (volume.restrict Γ) :=
      hsi.integrableOn_Icc.mono_set hsub
    simp only [mul_sub, Real.cos_sub]
    rw [integral_add (hc'.mul_const (Real.cos (2*u))) (hs'.mul_const (Real.sin (2*u))),
      integral_mul_const, integral_mul_const, hz, zero_mul, add_zero]
  have hupper : C ≤ T := by
    have h := phase_moment_upper hs hm hv ht 0
    simpa only [sub_zero] using h
  have hlower : -C ≤ T := by
    have h := phase_moment_upper hs hm hv ht (Real.pi/2)
    rw [hmom, mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 from two_ne_zero), Real.cos_pi,
      mul_neg, mul_one] at h
    exact h
  have hsharp : C * Real.cos (2*β) = T := by
    have h := phase_moment_eq (m := 2) hs hm hv ht (Nat.succ_pos 1) he
    rw [Nat.cast_ofNat, hmom] at h
    exact h
  have hc0 : Real.cos (2*β) = 1 ∨ Real.cos (2*β) = -1 := by
    rcases le_or_gt 0 C with h | h
    · left
      apply le_antisymm (Real.cos_le_one _)
      by_contra! hlt
      have hp : 0 < C := h.lt_of_ne (by intro eq; rw [← eq, zero_mul] at hsharp; linarith)
      have hh := mul_lt_mul_of_pos_left hlt hp
      rw [hsharp, mul_one] at hh
      exact (not_lt_of_ge hupper) hh
    · right
      apply le_antisymm _ (Real.neg_one_le_cos _)
      by_contra! hlt
      have hh := mul_lt_mul_of_neg_left hlt h
      rw [mul_neg, mul_one, hsharp] at hh
      exact (not_lt_of_ge hlower) hh
  refine ⟨?_, hc0⟩
  have h := Real.sin_sq_add_cos_sq (2*β)
  rcases hc0 with h' | h' <;> rw [h'] at h <;> nlinarith
private theorem horizontal_pair {x t β : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hs : Real.sin (2*β) = 0) (hc : Real.cos (2*β) = 1) :
    x ∈ rotSet β (symArcs t 2) ↔ x ∈ symArcs t 2 := by
  have he : x ∈ rotSet 0 (symArcs t 2) ↔ x ∈ symArcs t 2 := by
    constructor
    · rintro ⟨_, n, hn⟩
      have hD : x - 0 + 2 * Real.pi * (n : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := hn.1
      have hn0 : n = 0 := by
        by_contra h
        rcases (show n ≤ -1 ∨ 1 ≤ n by omega) with h' | h'
        · have hl : (n : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr h'
          rw [Int.cast_neg, Int.cast_one] at hl
          linarith only [mul_le_mul_of_nonneg_left hl Real.two_pi_pos.le, hx.2, hD.1]
        · have hl : ((1 : ℤ) : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr h'
          rw [Int.cast_one] at hl
          linarith only [mul_le_mul_of_nonneg_left hl Real.two_pi_pos.le, hx.1, hD.2]
      simpa only [hn0, Int.cast_zero, mul_zero, add_zero, sub_zero] using hn
    · intro h
      exact ⟨hx, 0, by simpa using h⟩
  rw [← he, mem_rotSet_iff_phaseScore (m := 2) (ϕ := β) ht (Nat.succ_pos 1) hx,
    mem_rotSet_iff_phaseScore (m := 2) (ϕ := 0) ht (Nat.succ_pos 1) hx]
  simp only [phaseScore, Nat.cast_ofNat, sub_zero, mul_sub, Real.cos_sub,
    hc, hs, mul_one, mul_zero, add_zero]
private theorem vertical_pair {x t β : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioc (0 : ℝ) Real.pi)
    (hs : Real.sin (2*β) = 0) (hc : Real.cos (2*β) = -1)
    (hne : x ≠ Real.pi/2 - Real.pi*t/2) :
    x ∈ rotSet β (symArcs t 2) ↔
      x ∈ Ioc (Real.pi/2 - Real.pi*t/2) (Real.pi/2 + Real.pi*t/2) := by
  have hD : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨hx.1.le, by linarith only [hx.2, Real.pi_pos]⟩
  have hp := mul_pos Real.pi_pos ht.1
  have hlt : Real.pi * t < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have hb : |Real.pi - 2*x| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have hiff : Real.cos (Real.pi*t) ≤ Real.cos (Real.pi - 2*x) ↔
      |Real.pi - 2*x| ≤ Real.pi*t := by
    rw [← Real.cos_abs (Real.pi-2*x)]
    constructor
    · intro h
      by_contra! h'
      exact (not_lt_of_ge h) (Real.cos_lt_cos_of_nonneg_of_le_pi hp.le hb h')
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hlt.le
  rw [mem_rotSet_iff_phaseScore (m := 2) ht (Nat.succ_pos 1) hD, phaseScore, sub_nonneg,
    Nat.cast_ofNat, mul_sub, Real.cos_sub, hs, hc, mul_neg, mul_one, mul_zero, add_zero,
    ← Real.cos_pi_sub, hiff, abs_le, mem_Ioc]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨lt_of_le_of_ne (by linarith only [h₂]) (Ne.symm hne), by linarith only [h₁]⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩
theorem reflectedSector_orientation {Γ : Set ℝ} {a b t β : ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : HalfWeight (sectorWeight Γ a b) t)
    (h₁ : volume (reflectedSector Γ a b \ rotSet β (symArcs t 2)) = 0)
    (h₂ : volume (rotSet β (symArcs t 2) \ reflectedSector Γ a b) = 0) :
    (volume (reflectedSector Γ a b \ symArcs t 2) = 0 ∧
     volume (symArcs t 2 \ reflectedSector Γ a b) = 0) ∨
    ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) Real.pi),
      sectorWeight Γ a b x = intervalWeight (Real.pi/2 - Real.pi*t/2)
        (Real.pi/2 + Real.pi*t/2) x := by
  let D := reflectedSector Γ a b
  let R := rotSet β (symArcs t 2)
  have he : ∀ᵐ x ∂volume, x ∈ D ↔ x ∈ R := by
    have hl : ∀ᵐ x ∂volume, x ∉ D \ R := by
      apply ae_iff.mpr
      exact measure_mono_null (fun _ hx => Classical.byContradiction hx) h₁
    have hr : ∀ᵐ x ∂volume, x ∉ R \ D := by
      apply ae_iff.mpr
      exact measure_mono_null (fun _ hx => Classical.byContradiction hx) h₂
    filter_upwards [hl, hr] with x hx hy
    exact ⟨fun h => Classical.byContradiction fun hn => hx ⟨h, hn⟩,
      fun h => Classical.byContradiction fun hn => hy ⟨h, hn⟩⟩
  have hD := reflectedSector_sub Γ a b
  obtain ⟨hz, hc⟩ := optimal_axis (β := β) hD (reflectedSector_measurable hs hm a b)
    (volume_reflectedSector hs hm hw) ht (reflectedSector_sine_zero hs hm a b) he
  rcases hc with h | h
  · left
    have heq : ∀ᵐ x ∂volume, x ∈ D ↔ x ∈ symArcs t 2 := by
      filter_upwards [he] with x hx
      by_cases hh : x ∈ Ico (0 : ℝ) (2 * Real.pi)
      · exact hx.trans (horizontal_pair ht hh hz h)
      · exact iff_of_false (fun h => hh (hD h)) (fun h => hh h.1)
    constructor
    · refine measure_mono_null ?_ (ae_iff.mp heq)
      intro x hx
      exact fun h => hx.2 (h.mp hx.1)
    · refine measure_mono_null ?_ (ae_iff.mp heq)
      intro x hx
      exact fun h => hx.2 (h.mpr hx.1)
  · right
    have hexc : ∀ᵐ x ∂volume, x ≠ Real.pi/2 - Real.pi*t/2 := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_of_ae he, ae_restrict_of_ae hexc,
      ae_restrict_mem (μ := volume) (show MeasurableSet (Ioc (0 : ℝ) Real.pi) from measurableSet_Ioc)]
      with x hx hne hi
    have hmem := hx.trans (vertical_pair ht hi hz h hne)
    have hinside : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨hi.1.le, by linarith only [hi.2, Real.pi_pos]⟩
    change (x ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      toIcoMod Real.two_pi_pos 0 (a + (b-a)/Real.pi * min x (2*Real.pi-x)) ∈ Γ) ↔ _ at hmem
    rw [and_iff_right hinside, min_eq_left (by linarith only [hi.2])] at hmem
    unfold sectorWeight diskDensity intervalWeight
    by_cases h' : x ∈ Ioc (Real.pi/2 - Real.pi*t/2) (Real.pi/2 + Real.pi*t/2)
    · rw [indicator_of_mem h', indicator_of_mem (hmem.mpr h')]
    · rw [indicator_of_notMem h', indicator_of_notMem (mt hmem.mp h')]
theorem halfEstimate_vertical_strict {w : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hw : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) Real.pi), w x =
      intervalWeight (Real.pi/2 - Real.pi*t/2) (Real.pi/2 + Real.pi*t/2) x)
    (v : ℕ → ℝ) (N : ℕ) :
    ∃ d : ℝ, halfMass w (fun x => halfSeries v N x - d) ≤ t * halfCost v N := by
  let a := Real.pi/2 - Real.pi*t/2
  let b := Real.pi/2 + Real.pi*t/2
  have hp := mul_pos Real.pi_pos ht.1
  have hlt : Real.pi * t < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have ha : 0 ≤ a := by unfold a; linarith only [hlt]
  have hb : b ≤ Real.pi := by unfold b; linarith only [hlt]
  have hab : a < b := by unfold a b; linarith only [hp]
  have he : (b - a) / Real.pi = t := by
    rw [show b-a = t*Real.pi by unfold a b; ring, mul_div_cancel_right₀ _ Real.pi_pos.ne']
  let d := intervalShift v N a b
  let f (x : ℝ) := halfSeries v N x - d
  have hmass : halfMass w f = halfMass (intervalWeight a b) f := by
    unfold halfMass
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    exact congrArg (· * (f x)^2) hx
  refine ⟨d, ?_⟩
  change halfMass w f ≤ _
  rw [hmass, intervalWeight_mass ha hab hb]
  simpa only [he] using halfSeries_interval v N ha hab hb
end SteklovOdd

namespace SteklovOdd
open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
def WXRate (w : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ (v : ℕ → ℝ) (N : ℕ), ∃ d : ℝ,
    halfMass w (fun x => halfSeries v N x - d) ≤ c * halfCost v N
private theorem wx_reflected_halfSeries (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    halfSeries v N (2 * Real.pi - x) = halfSeries v N x := by
  unfold halfSeries
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_sub, Real.cos_nat_mul_two_pi_sub]
theorem wxRate_of_first_lower {Γ : Set ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hw : HalfWeight (sectorWeight Γ a b) t)
    {L : ℝ} (hL : 0 < L) (hl : L ≤ steklovEig 1 (reflectedSector Γ a b)) :
    WXRate (sectorWeight Γ a b) L⁻¹ := by
  intro v N
  let w := sectorWeight Γ a b
  let d := halfMean w (halfSeries v N) t
  let f (x : ℝ) := halfSeries v N x - d
  have hc := continuous_halfSeries v N
  have hf : Continuous f := hc.sub continuous_const
  have he (x : ℝ) : f (2 * Real.pi - x) = f x := by
    simp only [f, wx_reflected_halfSeries]
  have hz : (∫ x in (0 : ℝ)..Real.pi, w x * f x) = 0 := by
    have hi := hw.integrable.mul_continuousOn hc.continuousOn
    have hj := hw.integrable.mul_continuousOn
      (show Continuous (fun _ : ℝ => d) from continuous_const).continuousOn
    have hmean : d * (Real.pi * t) = ∫ x in (0 : ℝ)..Real.pi, w x * halfSeries v N x :=
      div_mul_cancel₀ _ (mul_pos Real.pi_pos ht.1).ne'
    have hw' : (∫ x in (0 : ℝ)..Real.pi, w x) = Real.pi * t := hw.mass
    simp only [f, mul_sub]
    rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_mul_const, hw',
      mul_comm _ d, hmean, sub_self]
  obtain ⟨p, hp, hE⟩ := exists_half_trial v N d
  have hpf : trigEval p = f := funext hp
  have hpz : (∫ x in reflectedSector Γ a b, trigEval p x) = 0 := by
    rw [hpf, integral_reflectedSector hs hm a b hf he, hz, mul_zero]
  have hpm : bdryL2 (reflectedSector Γ a b) p = 2 * halfMass w f := by
    unfold bdryL2
    rw [hpf, integral_reflectedSector hs hm a b (f := fun x => f x ^ 2)
      (hf.pow 2) (fun x => by rw [he]), halfMass]
  have hv : 0 < volume (reflectedSector Γ a b) := by
    rw [volume_reflectedSector hs hm hw]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ht.1)
  have h := (mul_le_mul_of_nonneg_right hl (mass_nonneg _ p)).trans
    (first_mul_mass_le (reflectedSector_sub Γ a b)
      (reflectedSector_measurable hs hm a b) hv p hpz)
  rw [hpm, hE] at h
  refine ⟨d, ?_⟩
  rw [le_inv_mul_iff₀ hL]
  change L * halfMass w f ≤ halfCost v N
  linarith only [h]
theorem wxRate_zero {w : ℝ → ℝ} (hw : HalfWeight w 0) : WXRate w 0 := by
  intro v N
  refine ⟨0, ?_⟩
  let f := halfSeries v N
  have hc : Continuous f := continuous_halfSeries v N
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr Real.pi_pos.le) (hc.pow 2).continuousOn
  simp only [sub_zero, zero_mul, halfMass]
  have hi := hw.integrable.mul_continuousOn
    (show Continuous (fun _ : ℝ => f u ^ 2) from continuous_const).continuousOn
  have h : (∫ x in (0 : ℝ)..Real.pi, w x * f u ^ 2) = 0 := by
    rw [intervalIntegral.integral_mul_const, hw.mass, mul_zero, zero_mul]
  exact (intervalIntegral.integral_mono_on Real.pi_pos.le (hw.sq_int hc) hi
    (fun x hx => mul_le_mul_of_nonneg_left (hu hx) (hw.bounds x hx).1)).trans h.le
theorem wxHalfWeight {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b t : ℝ} (hab : a < b)
    (he : (∫ x in a..b, diskDensity Γ x) = (b-a)*t) :
    HalfWeight (sectorWeight Γ a b) t := by
  apply sectorWeight_half hm hab
  rw [integral_mirrorArg hab _ (diskDensity_integrable hm), he, ← mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
end SteklovOdd

namespace SteklovOdd
open Set Filter
private theorem wx_contact_secants {k F : ℝ → ℝ} {a b c B : ℝ}
    (hc : ConcaveOn ℝ (Ioo 0 B) F) (hB : B ≤ 1) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcB : c < B) (U : FoldContact k F b) :
    (F c - F b) / (c - b) ≤ U.rate ∧ U.rate ≤ (F b - F a) / (b - a) := by
  obtain ⟨f, hd, he, hf⟩ := U.lower
  obtain ⟨hdL, hdR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  constructor
  · apply ge_of_tendsto hdL
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    rw [slope_comm, slope_def_field, he]
    have hxB := hx.2.trans (hbc.trans hcB)
    have hx₀ := ha.trans hx.1
    refine (hc.slope_anti_adjacent ⟨hx₀, hxB⟩
      ⟨(ha.trans hab).trans hbc, hcB⟩ hx.2 hbc).trans ?_
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (hf x ⟨hx₀, hxB.trans_le hB⟩) _) (sub_pos.mpr hx.2).le
  · apply le_of_tendsto hdR
    filter_upwards [Ioo_mem_nhdsGT hbc] with x hx
    rw [slope_def_field, he]
    have hxB := hx.2.trans hcB
    have hx₀ := (ha.trans hab).trans hx.1
    refine le_trans ?_ (hc.slope_anti_adjacent
      ⟨ha, hab.trans (hbc.trans hcB)⟩ ⟨hx₀, hxB⟩ hab hx.1)
    exact div_le_div_of_nonneg_right
      (sub_le_sub (hf x ⟨hx₀, hxB.trans_le hB⟩) (le_refl _)) (sub_pos.mpr hx.1).le
private theorem wx_contact_weight {k l F : ℝ → ℝ} {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (U : FoldContact k F b) (V : FoldContact l F c)
    (he : V.u 1 ≤ U.u 1) :
    V.rate * (F b * c) ≤ U.rate * (F c * b) := by
  rw [U.value, V.value]
  unfold FoldEigen.rate
  have hh := pow_le_pow_left₀ V.hu1.le he 2
  linarith only [mul_le_mul_of_nonneg_left hh
    (mul_nonneg (mul_nonneg hb.le hc.le) (mul_nonneg U.hp.le V.hp.le))]
theorem oddCosRecip_weighted_secants {a b c e : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hce : c < e) (he : e < 1) :
    (oddCosRecip e - oddCosRecip c) / (e - c) * (oddCosRecip b * c) ≤
      (oddCosRecip b - oddCosRecip a) / (b - a) * (oddCosRecip c * b) := by
  obtain ⟨B, heB, hB⟩ := exists_between he
  have hb₀ := ha.trans hab
  have hc₀ := hb₀.trans hbc
  have he₀ := hc₀.trans hce
  have hB' : B ∈ Ioo (0 : ℝ) 1 := ⟨he₀.trans heB, hB⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨hb₀, hbc.trans (hce.trans he)⟩
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨hc₀, hce.trans he⟩
  have ta := tendsto_scaleProfile (t := a) ⟨ha, hab.trans hb.2⟩
  have tb := tendsto_scaleProfile hb
  have tc := tendsto_scaleProfile hc
  have te := tendsto_scaleProfile (t := e) ⟨he₀, he⟩
  apply le_of_tendsto_of_tendsto (((te.sub tc).div_const (e - c)).mul (tb.mul_const c))
    (((tb.sub ta).div_const (b - a)).mul (tc.mul_const b))
  filter_upwards [eventually_gt_atTop 0, eventually_scaleFold_gap hB',
    eventually_concaveOn_scaleProfile hB'] with N hN hgap hconc
  have M := scaleFeature_model hN
  obtain ⟨U⟩ := M.contact b hb
  obtain ⟨V⟩ := M.contact c hc
  have hcB := hce.trans heB
  have hU := (wx_contact_secants hconc hB.le ha hab hbc hcB U).2
  have hV := (wx_contact_secants hconc hB.le hb₀ hbc hce heB V).1
  have hep := U.endpoint V.toFoldEigen (M.good b hb) (M.good c hc)
    (fun _ hz => scaleFold_le N hb hc hbc.le hz)
    (hgap b ⟨hb₀, hbc.trans hcB⟩ c ⟨hc₀, hcB⟩ hbc.le)
  exact (mul_le_mul_of_nonneg_right hV (mul_pos (scaleProfile_pos hN hb) hc₀).le).trans
    ((wx_contact_weight hb₀ hc₀ U V hep).trans
      (mul_le_mul_of_nonneg_right hU (mul_pos (scaleProfile_pos hN hc) hb₀).le))
private theorem wx_no_affine_contact_pair {x y d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hmajor : ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hex : oddCosRecip x = d + s * x) (hey : oddCosRecip y = d + s * y) (hxy : x < y) :
    False := by
  have heq (t : ℝ) (hxt : x < t) (hty : t < y) : oddCosRecip t = d + s * t := by
    refine le_antisymm (hmajor t ⟨hx.1.trans hxt.le, hty.le.trans hy.2⟩) ?_
    have h := oddCosRecip_concave_closed.slope_anti_adjacent hx hy hxt hty
    rw [hex, hey] at h
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hxy)
    linarith only [(div_le_div_iff₀ (sub_pos.mpr hty) (sub_pos.mpr hxt)).mp h]
  obtain ⟨a, hxa, hay⟩ := exists_between hxy
  obtain ⟨b, hab, hby⟩ := exists_between hay
  obtain ⟨c, hbc, hcy⟩ := exists_between hby
  obtain ⟨e, hce, hey'⟩ := exists_between hcy
  have h := oddCosRecip_weighted_secants (hx.1.trans_lt hxa) hab hbc hce (hey'.trans_le hy.2)
  have hxb := hxa.trans hab
  have hxc := hxb.trans hbc
  have slope (v w : ℝ) (hvw : v < w) : (d + s * w - (d + s * v)) / (w - v) = s := by
    rw [div_eq_iff (sub_pos.mpr hvw).ne']
    ring
  rw [heq a hxa hay, heq b hxb hby, heq c hxc hcy, heq e (hxc.trans hce) hey',
    slope c e hce, slope a b hab] at h
  linarith only [h, mul_pos (mul_pos hs hd) (sub_pos.mpr hbc)]
theorem oddCosRecip_contact_unique {x y d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hmajor : ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hex : oddCosRecip x = d + s * x) (hey : oddCosRecip y = d + s * y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (wx_no_affine_contact_pair hd hs hmajor hx hy hex hey h).elim
  · exact h
  · exact (wx_no_affine_contact_pair hd hs hmajor hy hx hey hex h).elim
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
theorem wx_cell_bound_of_rate {Γ : Set ℝ} (p : TrigPoly)
    {a b t c : ℝ} (hab : a < b) (hw : HalfWeight (sectorWeight Γ a b) t)
    (hz : (∫ x in a..b, diskDensity Γ x * trigEval p x) = 0)
    (hc : 0 ≤ c) (hr : ∀ (v : ℕ → ℝ) (N : ℕ), ∃ d : ℝ,
      halfMass (sectorWeight Γ a b) (fun x => halfSeries v N x - d) ≤ c * halfCost v N) :
    (∫ x in a..b, diskDensity Γ x * (trigEval p x)^2) ≤
      (b-a)*c/Real.pi * ∫ x in a..b, angularEnergy p x := by
  let f (x : ℝ) := trigEval p (a + (b-a)/Real.pi * x)
  have hf : Continuous f := (analyticOnNhd_trigEval p).continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have hs (g : ℝ → ℝ) :
      (∫ x in a..b, g x) = (b-a)/Real.pi * ∫ x in (0 : ℝ)..Real.pi,
        g (a + (b-a)/Real.pi * x) := by
    rw [half_angular_substitution, div_mul_cancel₀ _ Real.pi_pos.ne',
      add_comm a (b-a), sub_add_cancel]
  rw [hs] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (div_pos (sub_pos.mpr hab) Real.pi_pos).ne'
  have he : halfMass (sectorWeight Γ a b) f ≤ c * ∫ x in a..b, angularEnergy p x := by
    apply halfTransfer hw hf hz'
    intro N
    obtain ⟨d, hd⟩ := hr (halfCoeff f) N
    exact ⟨d, hd.trans (mul_le_mul_of_nonneg_left (halfTrace_sector p hab N) hc)⟩
  rw [hs, show (b-a) * c / Real.pi = (b-a) / Real.pi * c by ring,
    mul_assoc ((b-a) / Real.pi) c]
  exact mul_le_mul_of_nonneg_left he (div_pos (sub_pos.mpr hab) Real.pi_pos).le
namespace WXCut
variable {k : ℕ} {Γ : Set ℝ} {α q : ℝ} (C : WXCut k Γ α q)
noncomputable def cutPoint (z : ℝ) (i : ℕ) : ℝ := C.X (z + (i : ℝ) * q)
theorem cutPoint_succ (z : ℝ) (i : ℕ) :
    C.cutPoint z (i + 1) = C.X (z + (i : ℝ) * q + q) := by
  unfold cutPoint
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
theorem cutPoint_lt (hq : 0 < q) (z : ℝ) (i : ℕ) :
    C.cutPoint z i < C.cutPoint z (i + 1) := by
  rw [cutPoint_succ]
  exact C.strictMono (lt_add_of_pos_right _ hq)
theorem cutPoint_lt_period (hk : 0 < k) (hq : 0 < q) (z : ℝ) (i : ℕ) :
    C.cutPoint z (i + 1) < C.cutPoint z i + 2 * Real.pi := by
  rw [cutPoint_succ, cutPoint, ← C.period]
  apply C.strictMono
  apply add_lt_add_right
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [add_mul, one_mul]
  exact lt_add_of_pos_left _ (mul_pos hk' hq)
noncomputable def cellWidth (z : ℝ) (i : ℕ) : ℝ :=
  C.cutPoint z (i + 1) - C.cutPoint z i
noncomputable def cellFraction (z : ℝ) (i : ℕ) : ℝ :=
  (q / C.cellWidth z i - C.d) / C.s
theorem cellFraction_spec (hq : 0 < q) (z : ℝ) (i : ℕ) :
    C.cellFraction z i ∈ Icc (0 : ℝ) 1 ∧
    (∫ x in C.cutPoint z i..C.cutPoint z (i+1), diskDensity Γ x) =
      C.cellWidth z i * C.cellFraction z i ∧
    C.cellWidth z i * (C.d + C.s * C.cellFraction z i) = q := by
  obtain ⟨t, ht, hm, he⟩ := C.step (z + (i : ℝ) * q)
  have he' : C.cellWidth z i * (C.d + C.s * t) = q := by
    rw [cellWidth, cutPoint_succ]
    exact he
  have hw : 0 < C.cellWidth z i := sub_pos.mpr (C.cutPoint_lt hq z i)
  have h : q / C.cellWidth z i = C.d + C.s * t :=
    (div_eq_iff hw.ne').mpr (by rw [mul_comm, he'])
  have ht' : C.cellFraction z i = t := by
    rw [cellFraction, h, add_sub_cancel_left, mul_div_cancel_left₀ _ C.hs.ne']
  rw [ht']
  refine ⟨ht, ?_, he'⟩
  rw [cellWidth, cutPoint_succ]
  exact hm
theorem tendsto_cutPoint (i : ℕ) :
    Tendsto (fun j => C.cutPoint (C.z j) i) atTop (𝓝 (C.cutPoint C.z₀ i)) :=
  (C.continuous.tendsto (C.z₀ + (i : ℝ) * q)).comp (C.tendsto_phase.add_const ((i : ℝ) * q))
theorem tendsto_cellWidth (i : ℕ) :
    Tendsto (fun j => C.cellWidth (C.z j) i) atTop (𝓝 (C.cellWidth C.z₀ i)) :=
  (C.tendsto_cutPoint (i+1)).sub (C.tendsto_cutPoint i)
noncomputable def cellEnergy (j : ℕ) (i : Fin (k+1)) : ℝ :=
  ∫ x in C.cutPoint (C.z j) i.val..C.cutPoint (C.z j) (i.val+1),
    angularEnergy (C.p j) x
noncomputable def cellMass (j : ℕ) (i : Fin (k+1)) : ℝ :=
  ∫ x in C.cutPoint (C.z j) i.val..C.cutPoint (C.z j) (i.val+1),
    diskDensity Γ x * (trigEval (C.p j) x) ^ 2
noncomputable def deficit (j : ℕ) (i : Fin (k+1)) : ℝ :=
  q / Real.pi * C.cellEnergy j i - C.cellMass j i
theorem cellEnergy_nonneg (hq : 0 < q) (j : ℕ) (i : Fin (k+1)) :
    0 ≤ C.cellEnergy j i :=
  intervalIntegral.integral_nonneg_of_forall (C.cutPoint_lt hq (C.z j) i.val).le
    (angularEnergy_nonneg (C.p j))
theorem sum_cellEnergy (j : ℕ) :
    ∑ i, C.cellEnergy j i = dirichletEnergy (C.p j) := by
  unfold cellEnergy
  simp only [cutPoint_succ]
  exact (sum_cut_integrals C.period (continuous_angularEnergy (C.p j)).intervalIntegrable
    (angularEnergy_periodic (C.p j)) (C.z j)).trans (angularEnergy_total (C.p j))
theorem sum_cellMass (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (j : ℕ) : ∑ i, C.cellMass j i = 1 := by
  have hg : Continuous (fun x => (trigEval (C.p j) x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval (C.p j)).continuous
  have hp : Function.Periodic (fun x => diskDensity Γ x * (trigEval (C.p j) x) ^ 2)
      (2 * Real.pi) := by
    intro x
    exact congrArg₂ (· * ·) (diskDensity_periodic Γ x)
      (congrArg (fun r : ℝ => r ^ 2) (trigEval_periodic (C.p j) x))
  unfold cellMass
  simp only [cutPoint_succ]
  exact (sum_cut_integrals C.period (diskDensity_mul_integrable hm hg) hp (C.z j)).trans
    ((diskDensity_bdryL2 hΓ hm (C.p j)).trans (C.mass j))
theorem cell_zero (j : ℕ) (i : Fin (k+1)) :
    (∫ x in C.cutPoint (C.z j) i.val..C.cutPoint (C.z j) (i.val+1),
      diskDensity Γ x * trigEval (C.p j) x) = 0 := by
  rw [cutPoint_succ]
  exact C.zero j i
theorem cell_halfWeight (hm : MeasurableSet Γ) (hq : 0 < q) (z : ℝ) (i : ℕ) :
    HalfWeight (sectorWeight Γ (C.cutPoint z i) (C.cutPoint z (i+1)))
      (C.cellFraction z i) := by
  have hab := C.cutPoint_lt hq z i
  apply sectorWeight_half hm hab
  have hh := (C.cellFraction_spec hq z i).2.1
  unfold cellWidth at hh
  rw [integral_mirrorArg hab _ (diskDensity_integrable hm), hh, ← mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
private theorem local_bound {Γ : Set ℝ} (hm : MeasurableSet Γ)
    (h : MirrorInequality Γ) (p : TrigPoly)
    {a b t : ℝ} (hab : a < b) (hlen : b < a + 2 * Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) (hmass : (∫ x in a..b, diskDensity Γ x) = (b-a)*t)
    (hmean : (∫ x in a..b, diskDensity Γ x * trigEval p x) = 0) :
    (∫ x in a..b, diskDensity Γ x * (trigEval p x)^2) ≤
      (b-a)*oddCosRecip t/Real.pi * ∫ x in a..b, angularEnergy p x := by
  rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← ht0, mul_zero] at hmass
    rw [← ht0, oddCosRecip_zero, mul_zero, zero_div, zero_mul]
    exact emptySector_mass_le hm p hab hmass
  have hL := sub_pos.mpr hab
  have hm' := integral_mirrorArg hab (diskDensity Γ) (diskDensity_integrable hm)
  rw [hmass, ← mul_assoc, div_mul_cancel₀ _ hL.ne'] at hm'
  have hz := integral_mirrorArg hab (fun x => diskDensity Γ x * trigEval p x)
    (trialColumn_integrable (diskDensity_integrable hm) p)
  rw [hmean, mul_zero] at hz
  have hs := h p a b t hab hlen ⟨ht0, ht.2⟩ hm' hz
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hi := integral_mirrorArg hab (fun x => diskDensity Γ x * (trigEval p x) ^ 2)
    (diskDensity_mul_integrable hm hg)
  refine le_of_mul_le_mul_left ?_ (div_pos Real.two_pi_pos hL)
  rw [mirror_scale hL, ← hi]
  exact hs
theorem cellMass_le (hm : MeasurableSet Γ) (hmr : MirrorInequality Γ)
    (hk : 0 < k) (hq : 0 < q) (j : ℕ) (i : Fin (k+1)) :
    C.cellMass j i ≤ C.cellWidth (C.z j) i.val *
      oddCosRecip (C.cellFraction (C.z j) i.val) / Real.pi * C.cellEnergy j i := by
  obtain ⟨ht, hv, _⟩ := C.cellFraction_spec hq (C.z j) i.val
  exact local_bound hm hmr (C.p j) (C.cutPoint_lt hq (C.z j) i.val)
    (C.cutPoint_lt_period hk hq (C.z j) i.val) ht hv (C.cell_zero j i)
theorem deficit_nonneg (hm : MeasurableSet Γ) (hmr : MirrorInequality Γ)
    (hk : 0 < k) (hq : 0 < q) (j : ℕ) (i : Fin (k+1)) : 0 ≤ C.deficit j i := by
  obtain ⟨ht, _, he⟩ := C.cellFraction_spec hq (C.z j) i.val
  have hw : 0 < C.cellWidth (C.z j) i.val := sub_pos.mpr (C.cutPoint_lt hq (C.z j) i.val)
  have hc := (mul_le_mul_of_nonneg_left (C.support _ ht) hw.le).trans he.le
  exact sub_nonneg.mpr ((C.cellMass_le hm hmr hk hq j i).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc Real.pi_pos.le)
      (C.cellEnergy_nonneg hq j i)))
theorem tendsto_deficit (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hmr : MirrorInequality Γ) (hk : 0 < k) (hq : 0 < q) (i : Fin (k+1)) :
    Tendsto (fun j => C.deficit j i) atTop (𝓝 0) := by
  have ht := (C.tendsto_energy.const_mul (q / Real.pi)).sub_const 1
  have he : q / Real.pi * (Real.pi / q) - 1 = 0 := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ Real.pi_pos.ne', div_self hq.ne', sub_self]
  rw [he] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => C.deficit_nonneg hm hmr hk hq j i) ?_
  intro j
  have hsum : ∑ l, C.deficit j l = q / Real.pi * dirichletEnergy (C.p j) - 1 := by
    unfold deficit
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, C.sum_cellEnergy, C.sum_cellMass hm hΓ]
  exact (Finset.single_le_sum (f := C.deficit j)
    (fun l _ => C.deficit_nonneg hm hmr hk hq j l) (Finset.mem_univ i)).trans hsum.le
end WXCut
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
theorem WXCut.vanish_of_improvement {k : ℕ} {Γ : Set ℝ} {α q : ℝ} (C : WXCut k Γ α q)
    (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hmr : MirrorInequality Γ) (hk : 0 < k) (hq : 0 < q) (i : Fin (k+1))
    {c : ℝ} (hc : 0 ≤ c) (hgap : C.cellWidth C.z₀ i.val * c < q)
    (hr : ∀ᶠ j in atTop, WXRate
      (sectorWeight Γ (C.cutPoint (C.z j) i.val) (C.cutPoint (C.z j) (i.val+1))) c) :
    Tendsto (fun j => C.cellEnergy j i) atTop (𝓝 0) := by
  obtain ⟨p, hp, hpq⟩ := exists_between hgap
  have he : ∀ᶠ j in atTop, C.cellWidth (C.z j) i.val * c < p :=
    ((C.tendsto_cellWidth i.val).mul_const c).eventually (Iio_mem_nhds hp)
  let δ := (q-p) / Real.pi
  have hd : 0 < δ := div_pos (sub_pos.mpr hpq) Real.pi_pos
  have hlim := (C.tendsto_deficit hm hΓ hmr hk hq i).div_const δ
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun j => C.cellEnergy_nonneg hq j i)) ?_
  filter_upwards [hr, he] with j hj hle
  have hu : C.cellMass j i ≤ C.cellWidth (C.z j) i.val*c/Real.pi * C.cellEnergy j i :=
    wx_cell_bound_of_rate (C.p j) (C.cutPoint_lt hq (C.z j) i.val)
      (C.cell_halfWeight hm hq (C.z j) i.val) (C.cell_zero j i) hc hj
  have hu' := hu.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (show C.cellWidth (C.z j) i.val*c < p from hle).le Real.pi_pos.le)
    (C.cellEnergy_nonneg hq j i))
  apply (le_div_iff₀ hd).mpr
  change C.cellEnergy j i * ((q-p) / Real.pi) ≤ q / Real.pi * C.cellEnergy j i - C.cellMass j i
  rw [sub_div, mul_sub, mul_comm _ (q / Real.pi), mul_comm _ (p / Real.pi)]
  exact sub_le_sub_left hu' _
end SteklovOdd
namespace SteklovOdd
open Set Filter Topology MeasureTheory
theorem WXCut.sharp_of_nonvanishing {k : ℕ} {Γ : Set ℝ} {α q : ℝ} (C : WXCut k Γ α q)
    (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hmr : MirrorInequality Γ) (hk : 0 < k) (hq : 0 < q) (i : Fin (k+1))
    (hn : ¬ Tendsto (fun j => C.cellEnergy j i) atTop (𝓝 0))
    (hop : ∀ {a b c c' : ℝ}, a < b → 0 ≤ c → c < c' → WXRate (sectorWeight Γ a b) c →
      ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), WXRate (sectorWeight Γ u.1 u.2) c')
    (c : ℝ) (hc : 0 ≤ c)
    (hr : WXRate (sectorWeight Γ (C.cutPoint C.z₀ i.val) (C.cutPoint C.z₀ (i.val+1))) c) :
    q ≤ C.cellWidth C.z₀ i.val * c := by
  refine le_of_not_gt fun hlt => ?_
  have hw : 0 < C.cellWidth C.z₀ i.val := sub_pos.mpr (C.cutPoint_lt hq C.z₀ i.val)
  obtain ⟨d, hcd, hd⟩ := exists_between ((lt_div_iff₀' hw).mpr hlt)
  apply hn
  apply C.vanish_of_improvement hm hΓ hmr hk hq i (hc.trans hcd.le) ((lt_div_iff₀' hw).mp hd)
  exact ((C.tendsto_cutPoint i.val).prodMk_nhds (C.tendsto_cutPoint (i.val+1))).eventually
    (hop (C.cutPoint_lt hq C.z₀ i.val) hc hcd hr)
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory
private theorem wx_open_weight {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b : ℝ}
    (hab : a < b) : ∃ t, HalfWeight (sectorWeight Γ a b) t := by
  refine ⟨(∫ x in a..b, diskDensity Γ x) / (b-a), wxHalfWeight hm hab ?_⟩
  exact (mul_div_cancel₀ _ (sub_pos.mpr hab).ne').symm
private theorem wx_sector_fixed {Γ : Set ℝ} (hm : MeasurableSet Γ)
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b) :
    (∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ a b x * g (a + (b-a)/Real.pi*x)) =
      Real.pi / (b-a) * ((∫ y in (0 : ℝ)..b, diskDensity Γ y * g y) -
        (∫ y in (0 : ℝ)..a, diskDensity Γ y * g y)) := by
  let f (y : ℝ) := diskDensity Γ y * g y
  have hi : ∀ u v, IntervalIntegrable f volume u v := diskDensity_mul_integrable hm hg
  have he : (∫ y in (0 : ℝ)..b, f y) - (∫ y in (0 : ℝ)..a, f y) = ∫ y in a..b, f y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b), add_sub_cancel_left]
  change (∫ x in (0 : ℝ)..Real.pi, f (a + (b-a)/Real.pi*x)) =
    Real.pi / (b-a) * ((∫ y in (0 : ℝ)..b, f y) - (∫ y in (0 : ℝ)..a, f y))
  rw [he, intervalIntegral.integral_comp_add_mul f
    (div_pos (sub_pos.mpr hab) Real.pi_pos).ne' a,
    mul_zero, add_zero, div_mul_cancel₀ _ Real.pi_pos.ne', add_comm a (b-a),
    sub_add_cancel, inv_div, smul_eq_mul]
private noncomputable def wxExt {M : ℕ} (v : Fin M → ℝ) (i : ℕ) : ℝ :=
  if hi : i < M then v ⟨i, hi⟩ else 0
private theorem wxExt_cont {M : ℕ} : Continuous (@wxExt M) := by
  apply continuous_pi
  intro i
  by_cases hi : i < M
  · simp only [wxExt, dif_pos hi]
    exact continuous_apply _
  · simp only [wxExt, dif_neg hi]
    exact continuous_const
private theorem wxExt_pos {M : ℕ} {v : Fin M → ℝ} (hv : v ≠ 0) :
    0 < halfCost (wxExt v) M := by
  have hx : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hx
  unfold halfCost
  refine mul_pos Real.pi_div_two_pos (Finset.sum_pos' ?_ ?_)
  · intro j _
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · refine ⟨i.val, Finset.mem_range.mpr i.isLt, ?_⟩
    rw [wxExt, dif_pos i.isLt]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (sq_pos_of_ne_zero hi)
private theorem wx_variation {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..Real.pi, w x * f x) ≤
      (∫ x in (0 : ℝ)..Real.pi, w x * g x) +
        ∫ x in (0 : ℝ)..Real.pi, |f x - g x| := by
  have hi := hw.integrable.mul_continuousOn hg.continuousOn
  have hj : IntervalIntegrable (fun x => |f x - g x|) volume 0 Real.pi :=
    (hf.sub hg).abs.intervalIntegrable (0 : ℝ) Real.pi (μ := volume)
  rw [← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (hw.integrable.mul_continuousOn hf.continuousOn) (hi.add hj) ?_
  intro x hx
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self (f x - g x))
    (hw.bounds x hx).1).trans (mul_le_of_le_one_left (abs_nonneg _) (hw.bounds x hx).2)
  rw [mul_sub] at hh
  exact sub_le_iff_le_add'.mp hh
private theorem wx_cont_int {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
    [LocallyCompactSpace Z] {f : Z → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z : Z => ∫ x in (0 : ℝ)..Real.pi, f z x) := by
  have hc := continuous_parametric_integral_of_continuous (μ := volume)
    (s := Icc (0 : ℝ) Real.pi) (f := f) hf isCompact_Icc
  simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc] using hc
set_option maxHeartbeats 600000 in
private theorem wx_move {Γ : Set ℝ} (hm : MeasurableSet Γ)
    {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] [LocallyCompactSpace Z]
    {P Q B : Z → ℝ} {z₀ : Z} {f : Z → ℝ → ℝ}
    (hp : Continuous P) (hq : Continuous Q) (hB : Continuous B)
    (hf : Continuous (Function.uncurry f)) (hab : P z₀ < Q z₀)
    (h : (∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ (P z₀) (Q z₀) x * f z₀ x) < B z₀) :
    ∀ᶠ z in 𝓝 z₀, (∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ (P z) (Q z) x * f z x) < B z := by
  let R (z : Z) (x : ℝ) := P z + (Q z-P z)/Real.pi*x
  let g (y : ℝ) := f z₀ ((y-P z₀)/((Q z₀-P z₀)/Real.pi))
  have hfc (z : Z) : Continuous (f z) := hf.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous g := (hfc z₀).comp ((continuous_id.sub continuous_const).div_const _)
  let F (y : ℝ) := ∫ t in (0 : ℝ)..y, diskDensity Γ t * g t
  let I (z : Z) := Real.pi / (Q z-P z) * (F (Q z) - F (P z))
  let E (z : Z) (x : ℝ) := |f z x - g (R z x)|
  let J (z : Z) := ∫ x in (0 : ℝ)..Real.pi, E z x
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (diskDensity_mul_integrable hm hg) 0
  have hI : ContinuousAt I z₀ :=
    (continuousAt_const.div (hq.sub hp).continuousAt (sub_pos.mpr hab).ne').mul
      ((hF.comp hq).sub (hF.comp hp)).continuousAt
  have hR : Continuous (Function.uncurry R) :=
    (hp.comp continuous_fst).add ((((hq.sub hp).comp continuous_fst).div_const _).mul
      continuous_snd)
  have hE : Continuous (Function.uncurry E) := (hf.sub (hg.comp hR)).abs
  have hJ : Continuous J := wx_cont_int hE
  have he (x : ℝ) : g (R z₀ x) = f z₀ x := by
    unfold g R
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (div_pos (sub_pos.mpr hab) Real.pi_pos).ne']
  have hi (z : Z) (hz : P z < Q z) :
      I z = ∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ (P z) (Q z) x * g (R z x) :=
    (wx_sector_fixed hm hg hz).symm
  have hbase : I z₀ + J z₀ < B z₀ := by
    rw [hi z₀ hab]
    simp only [J, E, he, sub_self, abs_zero, intervalIntegral.integral_zero, add_zero]
    exact h
  have hnear := (hI.add hJ.continuousAt).tendsto.eventually_lt (hB.tendsto z₀) hbase
  have horder := (hp.tendsto z₀).eventually_lt (hq.tendsto z₀) hab
  filter_upwards [hnear, horder] with z hz hpq
  change I z + J z < B z at hz
  rw [hi z hpq] at hz
  obtain ⟨_, hw⟩ := wx_open_weight hm hpq
  have hr : Continuous (R z) := continuous_const.add (continuous_const.mul continuous_id)
  exact (wx_variation hw (hfc z) (hg.comp hr)).trans_lt hz
set_option maxHeartbeats 1200000 in
private theorem wx_mass_near {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b : ℝ}
    (hab : a < b) {M : ℕ} (v : Fin M → ℝ) (A d : ℝ)
    (h : halfMass (sectorWeight Γ a b) (fun x => halfSeries (wxExt v) M x - d) <
      A * halfCost (wxExt v) M) :
    ∀ᶠ z : (ℝ × ℝ) × (Fin M → ℝ) in 𝓝 ((a,b),v),
      halfMass (sectorWeight Γ z.1.1 z.1.2) (fun x => halfSeries (wxExt z.2) M x - d) <
        A * halfCost (wxExt z.2) M := by
  let Z := (ℝ × ℝ) × (Fin M → ℝ)
  let z₀ : Z := ((a,b),v)
  let P (z : Z) := z.1.1
  let Q (z : Z) := z.1.2
  let f (z : Z) (x : ℝ) := (halfSeries (wxExt z.2) M x - d)^2
  let B (z : Z) := A * halfCost (wxExt z.2) M
  have hp : Continuous P := continuous_fst.comp continuous_fst
  have hq : Continuous Q := continuous_snd.comp continuous_fst
  have hv : Continuous (fun z : Z => wxExt z.2) := wxExt_cont.comp continuous_snd
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f halfSeries
    refine (Continuous.sub (continuous_finsetSum _ ?_) continuous_const).pow 2
    intro i _
    exact ((continuous_apply i).comp (hv.comp continuous_fst)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
  have hB : Continuous B := by
    unfold B halfCost
    exact continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ => continuous_const.mul (((continuous_apply i).comp hv).pow 2)))
  exact wx_move hm (z₀ := z₀) hp hq hB hf hab h
private theorem wx_head_near {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b c A : ℝ}
    (hab : a < b) (hca : c < A) (hr : WXRate (sectorWeight Γ a b) c) (M : ℕ) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), ∀ v : ℕ → ℝ, ∃ d : ℝ,
      halfMass (sectorWeight Γ u.1 u.2) (fun x => halfSeries v M x - d) ≤ A * halfCost v M := by
  let S := Metric.sphere (0 : Fin M → ℝ) 1
  let D : Set ((ℝ × ℝ) × (Fin M → ℝ)) := {z | ∃ d : ℝ,
    halfMass (sectorWeight Γ z.1.1 z.1.2) (fun x => halfSeries (wxExt z.2) M x - d) <
      A * halfCost (wxExt z.2) M}
  have hh : ({(a,b)} : Set (ℝ × ℝ)) ×ˢ S ⊆ interior D := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = (a,b) at hu
    subst u
    have hv₀ : v ≠ 0 := by
      intro he
      change v ∈ Metric.sphere 0 1 at hv
      rw [Metric.mem_sphere, he, dist_self] at hv
      exact zero_ne_one hv
    obtain ⟨d,hd⟩ := hr (wxExt v) M
    have hlt := hd.trans_lt (mul_lt_mul_of_pos_right hca (wxExt_pos hv₀))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [wx_mass_near hm hab v A d hlt] with z hz
    exact ⟨d,hz⟩
  have hs : IsCompact S := isCompact_sphere _ _
  obtain ⟨U, V, hu, _, hu₀, hv, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hh
  filter_upwards [hu.mem_nhds (hu₀ (mem_singleton (a,b)))] with u hU
  intro v
  let y : Fin M → ℝ := fun i => v i.val
  have hf : halfSeries (wxExt y) M = halfSeries v M := by
    funext x
    unfold halfSeries
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [wxExt, dif_pos (Finset.mem_range.mp hi)]
  have he : halfCost (wxExt y) M = halfCost v M := by
    unfold halfCost
    apply congrArg (fun r => Real.pi / 2 * r)
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [wxExt, dif_pos (Finset.mem_range.mp hi)]
  rw [← hf, ← he]
  by_cases hy : y = 0
  · have hy' : wxExt y = fun _ => 0 := by
      funext i
      by_cases hi : i < M <;> simp [wxExt, hy, hi]
    exact ⟨0, by simp [hy', halfSeries, halfCost, halfMass]⟩
  let r := ‖y‖⁻¹
  have hr₀ : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hy)
  have hyS : r • y ∈ S := by
    unfold S
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne'
  have hD : (u,r • y) ∈ D := interior_subset (hUV ⟨hU,hv hyS⟩)
  obtain ⟨d, hd⟩ := hD
  change halfMass (sectorWeight Γ u.1 u.2) (fun x => halfSeries (wxExt (r • y)) M x - d) <
    A * halfCost (wxExt (r • y)) M at hd
  have hscl : wxExt (r • y) = fun i => r * wxExt y i := by
    funext i
    by_cases hi : i < M <;> simp [wxExt, hi, Pi.smul_apply, smul_eq_mul]
  have hid : (fun x => r * halfSeries (wxExt y) M x - d) =
      fun x => r * (halfSeries (wxExt y) M x - d/r) := by
    funext x
    rw [mul_sub, mul_div_cancel₀ _ hr₀.ne']
  rw [hscl, halfSeries_scale, halfCost_scale, hid,
    halfMass_scale _ (fun x => halfSeries (wxExt y) M x - d/r) r, mul_left_comm A] at hd
  exact ⟨d/r, le_of_mul_le_mul_left hd.le (sq_pos_of_pos hr₀)⟩
private theorem wx_head_upto {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b c A : ℝ}
    (hab : a < b) (hca : c < A) (hr : WXRate (sectorWeight Γ a b) c) (M : ℕ) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), ∀ N ≤ M, ∀ v : ℕ → ℝ, ∃ d : ℝ,
      halfMass (sectorWeight Γ u.1 u.2) (fun x => halfSeries v N x - d) ≤ A * halfCost v N := by
  induction M with
  | zero =>
    filter_upwards [wx_head_near hm hab hca hr 0] with u hu
    intro N hN
    rw [Nat.eq_zero_of_le_zero hN]
    exact hu
  | succ M ih =>
    filter_upwards [ih, wx_head_near hm hab hca hr (M+1)] with u hu hu'
    intro N hN
    rcases hN.eq_or_lt with he | hl
    · rw [he]
      exact hu'
    · exact hu N (Nat.le_of_lt_succ hl)
private theorem wx_add_mass {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {s : ℝ} (hs : 0 < s) :
    halfMass w (fun x => f x + g x) ≤ (1+s) * halfMass w f +
      (1+1/s) * (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) := by
  have hi := (hw.sq_int hf).const_mul (1+s)
  have hj := (hw.sq_int hg).const_mul (1+1/s)
  refine le_trans (b := (1+s) * halfMass w f + (1+1/s) * halfMass w g) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw.mass_le hg)
      (add_pos one_pos (one_div_pos.mpr hs)).le))
  unfold halfMass
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (hw.sq_int (hf.add hg)) (hi.add hj) ?_
  intro x hx
  have hsq : (f x + g x)^2 ≤ (1+s) * (f x)^2 + (1+1/s) * (g x)^2 := by
    have he : s * (1 + 1 / s) = s + 1 := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
    apply le_of_mul_le_mul_left _ hs
    rw [mul_add s, ← mul_assoc s (1 + 1 / s), he]
    linarith only [sq_nonneg (s * f x - g x)]
  have h' := mul_le_mul_of_nonneg_left hsq (hw.bounds x hx).1
  rw [mul_add, mul_left_comm (w x) (1+s), mul_left_comm (w x) (1+1/s)] at h'
  exact h'
private theorem wx_tail_rate {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) {d A s : ℝ}
    (hs : 0 < s) (ha : 0 < A)
    (h : halfMass w (fun x => halfSeries v M x - d) ≤ A * halfCost v M)
    (hcut : 1 ≤ A*s*((M+1 : ℕ) : ℝ)) :
    halfMass w (fun x => halfSeries v N x - d) ≤ (1+s)*A * halfCost v N := by
  let u := afterModes v M
  have hn : 0 ≤ halfNormSq u N :=
    mul_nonneg Real.pi_div_two_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : halfNormSq u N ≤ A*s * halfCost u N := by
    refine (le_mul_of_one_le_left hn hcut).trans ?_
    rw [mul_assoc (A*s)]
    exact mul_le_mul_of_nonneg_left (halfNormSq_after v M N) (mul_pos ha hs).le
  have hf : 0 < 1+s := add_pos one_pos hs
  have hg : 0 < 1+1/s := add_pos one_pos (one_div_pos.mpr hs)
  have hh : (fun x => halfSeries v N x - d) =
      fun x => (halfSeries v M x - d) + halfSeries u N x := by
    funext x
    rw [halfSeries_blocks v hm, add_sub_right_comm]
  rw [hh, halfCost_blocks v hm, mul_add ((1+s)*A)]
  refine (wx_add_mass hw ((continuous_halfSeries v M).sub continuous_const)
    (continuous_halfSeries u N) hs).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hf.le
  · rw [halfSeries_sq]
    refine (mul_le_mul_of_nonneg_left he hg.le).trans_eq ?_
    have hi : (1+1/s)*s = 1+s := by rw [add_mul, one_mul, div_mul_cancel₀ _ hs.ne', add_comm]
    change (1+1/s) * (A*s * halfCost u N) = (1+s)*A * halfCost u N
    calc
      _ = ((1+1/s)*s) * A * halfCost u N := by ring
      _ = _ := by rw [hi]
theorem wxRate_open {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b c c' : ℝ}
    (hab : a < b) (hc : 0 ≤ c) (hcc : c < c') (hr : WXRate (sectorWeight Γ a b) c) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), WXRate (sectorWeight Γ u.1 u.2) c' := by
  obtain ⟨A,hca,hAc⟩ := exists_between hcc
  have ha := hc.trans_lt hca
  let s := (c'-A)/A
  have hs : 0 < s := div_pos (sub_pos.mpr hAc) ha
  have hc' : (1+s)*A = c' := by
    unfold s
    rw [add_mul, one_mul, div_mul_cancel₀ _ ha.ne', add_comm A, sub_add_cancel]
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / (A*s))
  have hcut : 1 ≤ A*s*((M+1 : ℕ) : ℝ) := by
    rw [mul_comm (A*s)]
    exact ((div_lt_iff₀ (mul_pos ha hs)).mp
      (hM.trans (Nat.cast_lt.mpr (Nat.lt_succ_self M)))).le
  have ho : ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), u.1 < u.2 :=
    (continuous_fst.tendsto (a,b)).eventually_lt (continuous_snd.tendsto (a,b)) hab
  filter_upwards [ho, wx_head_upto hm hab hca hr M] with u hu h
  obtain ⟨_, hw⟩ := wx_open_weight hm hu
  intro v N
  rcases le_total N M with hn | hn
  · obtain ⟨d, hd⟩ := h N hn v
    exact ⟨d, hd.trans (mul_le_mul_of_nonneg_right hAc.le (halfCost_nonneg v N))⟩
  · obtain ⟨d, hd⟩ := h M le_rfl v
    refine ⟨d, ?_⟩
    rw [← hc']
    exact wx_tail_rate hw v hn hs ha hd hcut
end SteklovOdd

namespace SteklovOdd
open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
private noncomputable def rayTail (a : ℕ → ℝ) (N k : ℕ) (r : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N-k), a (k+n) * r^n
private theorem rayTail_step {a : ℕ → ℝ} {N : ℕ}
    (hz : ∀ n, N ≤ n → a n = 0) (k : ℕ) (r : ℝ) :
    rayTail a N k r = a k + r * rayTail a N (k+1) r := by
  by_cases hk : N ≤ k
  · simp [rayTail, Nat.sub_eq_zero_of_le hk,
      Nat.sub_eq_zero_of_le (hk.trans (Nat.le_succ k)), hz k hk]
  unfold rayTail
  rw [show N-k = N-(k+1)+1 by omega, Finset.sum_range_succ', add_comm _ (a (k+0) * r^0),
    Nat.add_zero, pow_zero, mul_one, Finset.mul_sum]
  refine congrArg (a k + ·) (Finset.sum_congr rfl ?_)
  intro n _
  rw [show k+(n+1) = k+1+n by omega, pow_succ]
  ring
private theorem rayTail_bound {a : ℕ → ℝ} {M r : ℝ} (hM : 0 < M)
    (ha : ∀ n, |a n| ≤ M) (hr : 0 < r) (hr' : r ≤ 1/2) (N k : ℕ) :
    |rayTail a N k r| ≤ 2*M := by
  have aux (m k : ℕ) : |∑ n ∈ Finset.range m, a (k+n) * r^n| ≤ 2*M := by
    induction m generalizing k with
    | zero => simp [hM.le]
    | succ m ih =>
      have he : (∑ n ∈ Finset.range (m+1), a (k+n) * r^n) =
          r * (∑ n ∈ Finset.range m, a (k+1+n) * r^n) + a k := by
        rw [Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, Finset.mul_sum]
        refine congrArg (· + a k) (Finset.sum_congr rfl ?_)
        intro n _
        rw [show k+(n+1) = k+1+n by omega, pow_succ]
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hr]
      exact (add_le_add (mul_le_mul hr' (ih (k+1)) (abs_nonneg _) (by norm_num))
        (ha k)).trans (by linarith)
  exact aux (N-k) k
private theorem rayTail_recovery {a : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {M : ℝ}
    (hM : 0 < M) (hb : ∀ᶠ j in atTop, ∀ n, |a j n| ≤ M)
    (hz : ∀ j n, N j ≤ n → a j n = 0)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      Tendsto (fun j => rayTail (a j) (N j) 0 r) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun j => a j k) atTop (𝓝 0) := by
  have step (l : ℕ) (h : ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      Tendsto (fun j => rayTail (a j) (N j) l r) atTop (𝓝 0)) :
      Tendsto (fun j => a j l) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let r : ℝ := min (1/2) (ε / (4*M))
    have hr : 0 < r := lt_min (by norm_num) (div_pos hε (by positivity))
    have hsmall : r ≤ 1/2 := min_le_left _ _
    have hl : r * (4*M) ≤ ε := (le_div_iff₀ (by positivity : 0 < 4*M)).mp
      (min_le_right _ _)
    filter_upwards [hb, Metric.tendsto_nhds.mp (h r hr hsmall) _ (half_pos hε)] with j hj htj
    rw [Real.dist_eq, sub_zero, rayTail_step (hz j) l r, abs_lt] at htj
    have hu := mul_le_mul_of_nonneg_left (rayTail_bound hM hj hr hsmall (N j) (l+1)) hr.le
    rw [← abs_of_pos hr] at hu
    rw [← abs_mul, abs_of_pos hr] at hu
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith only [htj.1, htj.2, hl, (abs_le.mp hu).1, (abs_le.mp hu).2]
  apply step k
  induction k with
  | zero => exact ht
  | succ k ih =>
    intro r hr hr'
    have h := ((ih r hr hr').sub (step k ih)).div_const r
    rw [sub_zero, zero_div] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    rw [rayTail_step (hz j) k r, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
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
private theorem ray_test {g e : ℝ → ℝ} (hg : Continuous g) (he : Continuous e)
    (hge : ∀ t, 0 ≤ t → t * (g t)^2 ≤ e t)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (s : ℝ) :
    s * (r * ∫ t in r/2..r, g t) ≤ s^2 + ∫ t in (0 : ℝ)..1, e t := by
  have ha := half_pos hr
  have hb := (half_lt_self hr).le
  have hc : r ≤ 1 := by linarith
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ e t :=
    (mul_nonneg ht (sq_nonneg _)).trans (hge t ht)
  have hlo : 0 ≤ ∫ t in (0 : ℝ)..r/2, e t :=
    intervalIntegral.integral_nonneg ha.le fun t ht => hn t ht.1
  have hhi : 0 ≤ ∫ t in r..1, e t :=
    intervalIntegral.integral_nonneg hc fun t ht => hn t (hr.le.trans ht.1)
  have hsub : (∫ t in r/2..r, e t) ≤ ∫ t in (0 : ℝ)..1, e t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (he.intervalIntegrable 0 r) (he.intervalIntegrable r 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (he.intervalIntegrable 0 (r/2)) (he.intervalIntegrable (r/2) r)]
    linarith only [hlo, hhi]
  have hi : (∫ t in r/2..r, s * (r * g t)) ≤
      ∫ t in r/2..r, s^2 + e t := by
    refine intervalIntegral.integral_mono_on hb
      ((continuous_const.mul (continuous_const.mul hg)).intervalIntegrable _ _)
      ((continuous_const.add he).intervalIntegrable _ _) ?_
    intro t ht
    have hu := mul_le_mul_of_nonneg_right ht.1 (sq_nonneg (g t))
    have hv := mul_le_mul_of_nonneg_right hc (sq_nonneg s)
    linarith only [hu, hv, mul_nonneg hr.le (sq_nonneg (s-g t)),
      hge t (ha.le.trans ht.1), sq_nonneg s]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun _ => s^2) intervalIntegrable_const
      (he.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul] at hi
  exact hi.trans (add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by linarith)) hsub)
private theorem ray_test_limit {g e : ℕ → ℝ → ℝ}
    (hg : ∀ j, Continuous (g j)) (he : ∀ j, Continuous (e j))
    (hge : ∀ j t, 0 ≤ t → t * (g j t)^2 ≤ e j t)
    (ht : Tendsto (fun j => ∫ t in (0 : ℝ)..1, e j t) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    Tendsto (fun j => ∫ t in r/2..r, g j t) atTop (𝓝 0) := by
  have ht' : Tendsto (fun j => r * ∫ t in r/2..r, g j t) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [ht.eventually (Iio_mem_nhds (by positivity : 0 < (ε/2)^2))] with j hj
    change (∫ t in (0 : ℝ)..1, e j t) < (ε/2)^2 at hj
    rw [Real.dist_eq, sub_zero, abs_lt]
    have h := ray_test (hg j) (he j) (hge j) hr hr'
    constructor
    · refine lt_of_mul_lt_mul_left ?_ (half_pos hε).le
      linarith only [h (-(ε/2)), hj]
    · refine lt_of_mul_lt_mul_left ?_ (half_pos hε).le
      linarith only [h (ε/2), hj]
  simpa only [zero_div, mul_div_cancel_left₀ _ hr.ne'] using ht'.div_const r
private noncomputable def rayWeight (n : ℕ) : ℝ := 1 - (1/2 : ℝ)^n
private theorem ray_identity (p : TrigPoly) (u : ℕ → ℝ)
    (hu : ∀ n, n ∉ angularSupport p → u n = 0) (r : ℝ) :
    (∫ t in r/2..r, radialComponent (angularSupport p) u t) =
      rayTail (fun n => u n * rayWeight n) (wxDegree p) 0 r := by
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => ∑ n ∈ angularSupport p, y^n * u n)
      (radialComponent (angularSupport p) u t) t :=
    HasDerivAt.fun_sum (u := angularSupport p) (A := fun n y => y^n * u n)
      (A' := fun n => radialMonomial n t * u n)
      (fun n _ => (hasDerivAt_pow n t).mul_const (u n))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((radialComponent_continuous _ u).intervalIntegrable _ _), ← Finset.sum_sub_distrib]
  simp only [rayTail, Nat.sub_zero, zero_add]
  calc
    _ = ∑ n ∈ angularSupport p, u n * rayWeight n * r^n := by
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [show r/2 = r*(1/2) by ring, mul_pow, rayWeight]
      ring
    _ = _ := Finset.sum_subset (wxDegree_sub p) (fun n _ hn => by rw [hu n hn, zero_mul, zero_mul])
private theorem ray_recovery {p : ℕ → TrigPoly} {u : ℕ → ℕ → ℝ} {M : ℝ}
    (hM : 0 < M) (hb : ∀ᶠ j in atTop, ∀ n, 0 < n → (u j n)^2 ≤ M)
    (hu : ∀ j n, n ∉ angularSupport (p j) → u j n = 0)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      Tendsto (fun j => ∫ t in r/2..r, radialComponent (angularSupport (p j)) (u j) t)
        atTop (𝓝 0)) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j => u j n) atTop (𝓝 0) := by
  let a (j n : ℕ) := u j n * rayWeight n
  let N (j : ℕ) := wxDegree (p j)
  have hhalf : (1/2 : ℝ) < 1 := by norm_num
  have hw (m : ℕ) (hm : 0 < m) : 0 < rayWeight m :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) hhalf hm.ne')
  have ha : ∀ᶠ j in atTop, ∀ m, |a j m| ≤ M + 1 := by
    filter_upwards [hb] with j hj
    intro m
    by_cases hm : m = 0
    · subst m
      simp only [a, rayWeight, pow_zero, sub_self, mul_zero, abs_zero]
      exact (add_pos hM one_pos).le
    have hp := Nat.pos_of_ne_zero hm
    unfold a
    rw [abs_mul, abs_of_pos (hw m hp)]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ?_
    · exact sub_le_self _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) m)
    · rw [abs_le]
      constructor <;> linarith only [hj m hp, sq_nonneg (u j m-1), sq_nonneg (u j m+1)]
  have hz : ∀ j m, N j ≤ m → a j m = 0 := by
    intro j m h
    have h' : m ∉ angularSupport (p j) := fun hmem =>
      (not_lt_of_ge h) (Finset.mem_range.mp (wxDegree_sub _ hmem))
    unfold a
    rw [hu j m h', zero_mul]
  have hl := rayTail_recovery (add_pos hM one_pos) ha hz
    (fun r hr hr' => (ht r hr hr').congr'
      (Eventually.of_forall fun j => ray_identity (p j) (u j) (hu j) r)) n
  simpa only [a, mul_div_cancel_right₀ _ (hw n hn).ne', zero_div] using hl.div_const (rayWeight n)
theorem wxMode_tendsto_zero_of_ray {p : ℕ → TrigPoly} {x : ℕ → ℝ} {D : ℝ}
    (hD : 0 < D) (hE : Tendsto (fun j => dirichletEnergy (p j)) atTop (𝓝 D))
    (hray : Tendsto (fun j => angularEnergy (p j) (x j)) atTop (𝓝 0))
    {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j => wxMode (p j) n) atTop (𝓝 0) := by
  let u (j : ℕ) := radialCoeff (p j) (x j)
  let v (j : ℕ) := tangentialCoeff (p j) (x j)
  let g (j : ℕ) := radialComponent (angularSupport (p j)) (u j)
  let f (j : ℕ) := radialComponent (angularSupport (p j)) (v j)
  let e (j : ℕ) (t : ℝ) := t * ((g j t)^2 + (f j t)^2)
  have hg (j : ℕ) : Continuous (g j) := radialComponent_continuous _ _
  have hf (j : ℕ) : Continuous (f j) := radialComponent_continuous _ _
  have he (j : ℕ) : Continuous (e j) :=
    continuous_id.mul (((hg j).pow 2).add ((hf j).pow 2))
  have ht : Tendsto (fun j => ∫ t in (0 : ℝ)..1, e j t) atTop (𝓝 0) :=
    hray.congr' (Eventually.of_forall fun j => angularEnergy_radial (p j) (x j))
  have ht₁ := fun (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) =>
    ray_test_limit hg he (fun j t ht => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg (f j t))) ht) ht hr hr'
  have ht₂ := fun (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) =>
    ray_test_limit hf he (fun j t ht => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg (g j t))) ht) ht hr hr'
  let M := (D + 1) / Real.pi
  have hM : 0 < M := div_pos (add_pos hD one_pos) Real.pi_pos
  have hb : ∀ᶠ j in atTop, ∀ m : ℕ, 0 < m → (u j m)^2 + (v j m)^2 ≤ M := by
    filter_upwards [hE.eventually (Iio_mem_nhds (lt_add_of_pos_right D one_pos))] with j hj
    intro m hm
    exact (wx_rotate_sq (p j) (x j) m).le.trans ((wxMode_le (p j) hm).trans
      (div_le_div_of_nonneg_right (le_of_lt (mem_Iio.mp hj)) Real.pi_pos.le))
  have hu : ∀ j n, n ∉ angularSupport (p j) → u j n = 0 := by
    intro j m h
    obtain ⟨hc, hs⟩ := wx_coeff_zero (p j) m h
    simp [u, radialCoeff, hc, hs]
  have hv : ∀ j n, n ∉ angularSupport (p j) → v j n = 0 := by
    intro j m h
    obtain ⟨hc, hs⟩ := wx_coeff_zero (p j) m h
    simp [v, tangentialCoeff, hc, hs]
  have h₁ := ray_recovery (u := u) hM (hb.mono fun j hj m hm =>
    (le_add_of_nonneg_right (sq_nonneg (v j m))).trans (hj m hm)) hu ht₁ hn
  have h₂ := ray_recovery (u := v) hM (hb.mono fun j hj m hm =>
    (le_add_of_nonneg_left (sq_nonneg (u j m))).trans (hj m hm)) hv ht₂ hn
  have h := (h₁.pow 2).add (h₂.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact h.congr' (Eventually.of_forall fun j => wx_rotate_sq (p j) (x j) n)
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
private theorem full_mean (hm : MeasurableSet Γ) (j : ℕ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * trigEval (C.p j) x) = 0 := by
  rw [← sum_cut_integrals C.period (trialColumn_integrable (diskDensity_integrable hm) (C.p j))
    (trialColumn_periodic (diskDensity_periodic Γ) (C.p j)) (C.z j)]
  exact Finset.sum_eq_zero fun i _ => C.zero j i
private theorem normalized_modes (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (j : ℕ) :
    1 ≤ 2 * Real.pi * ∑ n ∈ (angularSupport (C.p j)).erase 0, wxMode (C.p j) n := by
  let p := C.p j
  let c := p.1 0
  have hc := (analyticOnNhd_trigEval p).continuous
  have hg : Continuous (fun x => (trigEval p x - c)^2) := (hc.sub continuous_const).pow 2
  have hi := diskDensity_mul_integrable hm (hc.pow 2) 0 (2*Real.pi)
  have hj := (trialColumn_integrable (diskDensity_integrable hm) p 0 (2*Real.pi)).const_mul (2*c)
  have h : (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * (trigEval p x)^2) ≤
      ∫ x in (0 : ℝ)..2 * Real.pi,
        (trigEval p x - c)^2 + 2*c * (diskDensity Γ x * trigEval p x) := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hi
      ((hg.intervalIntegrable _ _).add hj) ?_
    intro x _
    obtain ⟨h₀, h₁⟩ := diskDensity_range Γ x
    linarith only [mul_nonneg h₀ (sq_nonneg c),
      mul_le_of_le_one_left (sq_nonneg (trigEval p x - c)) h₁]
  have hmass : bdryL2 Γ p = 1 := C.mass j
  have hz : (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * trigEval p x) = 0 :=
    C.full_mean hm j
  rw [diskDensity_bdryL2 hΓ hm p, hmass, intervalIntegral.integral_add
    (hg.intervalIntegrable _ _) hj, intervalIntegral.integral_const_mul, hz, mul_zero, add_zero] at h
  exact h.trans (wx_trace_bound p)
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
private theorem mode_contradiction (hm : MeasurableSet Γ)
    (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (h : ∀ n : ℕ, 0 < n → Tendsto (fun j => wxMode (C.p j) n) atTop (𝓝 0)) :
    False := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi * ((Real.pi / q) / Real.pi))
  have hs (S : Finset ℕ) (hS : 0 ∉ S) :
      Tendsto (fun j => ∑ n ∈ S, wxMode (C.p j) n) atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | @insert n S hn ih =>
      have hn' : 0 < n := Nat.pos_of_ne_zero fun he => hS (by rw [he]; exact Finset.mem_insert_self _ _)
      have hS' : 0 ∉ S := fun hmem => hS (Finset.mem_insert_of_mem hmem)
      simp only [Finset.sum_insert hn]
      simpa only [add_zero] using (h n hn').add (ih hS')
  have ht := (((hs ((Finset.range N).erase 0) (Finset.notMem_erase _ _)).const_mul (N : ℝ)).add
    (C.tendsto_energy.div_const Real.pi)).const_mul (2 * Real.pi)
  have hl : (N : ℝ) ≤ 2 * Real.pi * ((N : ℝ) * 0 + (Real.pi / q) / Real.pi) := by
    refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
    have hm' := mul_le_mul_of_nonneg_left (C.normalized_modes hm hΓ j)
      (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [mul_one, mul_left_comm] at hm'
    exact hm'.trans (mul_le_mul_of_nonneg_left (cut_off_modes (C.p j) N) Real.two_pi_pos.le)
  rw [mul_zero, zero_add] at hl
  exact hN.not_ge hl
private theorem small_ray (hq : 0 < q) (i : Fin (k+1)) (j : ℕ) :
    ∃ x : ℝ, angularEnergy (C.p j) x ≤ C.cellEnergy j i / C.cellWidth (C.z j) i.val := by
  have hab := C.cutPoint_lt hq (C.z j) i.val
  have hc := continuous_angularEnergy (C.p j)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc.continuousOn
  refine ⟨x, (le_div_iff₀ (sub_pos.mpr hab)).mpr ?_⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (f := fun _ => angularEnergy (C.p j) x) intervalIntegrable_const
    (hc.intervalIntegrable _ _) (fun y hy => hx hy)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hi
  exact hi
theorem cellEnergy_not_tendsto_zero (hm : MeasurableSet Γ)
    (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hq : 0 < q) (i : Fin (k+1)) :
    ¬ Tendsto (fun j => C.cellEnergy j i) atTop (𝓝 0) := by
  intro h
  choose x hx using C.small_ray hq i
  have hw : 0 < C.cellWidth C.z₀ i.val := sub_pos.mpr (C.cutPoint_lt hq C.z₀ i.val)
  have ht := h.div (C.tendsto_cellWidth i.val) hw.ne'
  rw [zero_div] at ht
  have hu : Tendsto (fun j => angularEnergy (C.p j) (x j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => angularEnergy_nonneg (C.p j) (x j)) hx
  exact C.mode_contradiction hm hΓ (fun _ hn =>
    wxMode_tendsto_zero_of_ray (div_pos Real.pi_pos hq) C.tendsto_energy hu hn)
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
def Target : Prop := OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal
def Admissible (α : ℝ) (Γ : Set ℝ) : Prop :=
  Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet Γ ∧
    volume Γ = ENNReal.ofReal (2 * Real.pi * α)
noncomputable def cutStep (k : ℕ) (F : ℝ → ℝ) (α : ℝ) : ℝ :=
  (2 * Real.pi * F α) / ((k : ℝ) + 1)
def ProfileReflection : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
    ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) oddCosRecip p
theorem admissible_symArcs {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) : Admissible α (symArcs α m) :=
  ⟨fun _ hx => hx.1, measurableSet_symArcs _ _, volume_symArcs ha hm⟩
theorem profile_cut_value {k r : ℕ} (hk : k + 1 = 2 * r)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Real.pi / cutStep k oddCosRecip α = (r : ℝ) * oddCosInf α := by
  have he : (k : ℝ) + 1 = 2 * (r : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ℝ)) hk
  rw [cutStep, he, oddCosRecip_interior ha, div_div_eq_mul_div, div_mul_eq_div_div,
    div_inv_eq_mul]
  have h : Real.pi * (2 * (r : ℝ)) / (2 * Real.pi) = r :=
    (div_eq_iff Real.two_pi_pos.ne').mpr (by ring)
  rw [h]
theorem profile_lower {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    (r : ℝ) * oddCosInf α ≤ steklovEig k Γ := by
  obtain ⟨d, s, hd, hs, he, hsup⟩ := affine_support_of_concave hc oddCosRecip_zero ha
    (oddCosRecip_monotone ⟨ha.1.le, ha.2.le⟩ ⟨zero_le_one, le_rfl⟩ ha.2.le)
  rw [← profile_cut_value hk ha]
  exact steklovEig_lower_of_support ho hk ha had.1 had.2.1 had.2.2 hd hs he hsup
    (href α ha Γ had)
theorem profile_comparison_of_concave {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) := by
  have hl := profile_lower ho hk ha had hc href
  have hu := steklovEig_upper_oddCosInf ha (by omega) hk
  exact ⟨hu.trans hl, fun h => le_antisymm (h.le.trans hu) hl⟩
theorem target_of_concaveProfile
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target := by
  intro k hk ho α hα hα' Γ hsub hm hv
  have ha : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα, hα'⟩
  have had : Admissible α Γ := ⟨hsub, hm, hv⟩
  obtain ⟨r, hr⟩ := ho.add_one
  rw [← two_mul] at hr
  obtain ⟨hle, heq⟩ := profile_comparison_of_concave ho hr ha had hc href
  exact ⟨hle, fun h => hrigid k r hk ho hr α ha Γ had (heq h)⟩
theorem profileReflection_of_mirror
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ) :
    ProfileReflection :=
  fun α ha Γ had => reflectedBound_of_mirror had.2.1 (hmirror α ha Γ had)
theorem target_of_mirror
    (hc : ConcaveOn ℝ (Set.Ioo 0 1) oddCosRecip)
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_concaveProfile (oddCosRecip_concaveOn_closed hc)
    (profileReflection_of_mirror hmirror) hrigid
theorem target_of_mirror_and_rigidity
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_mirror oddCosRecip_concave_interior hmirror hrigid
def CX_SUN_1 : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1,
    ∀ Γ, Admissible α Γ →
      steklovEig 1 (symArcs α 2) ≤ steklovEig 1 Γ
theorem mirror_of_sun (h : CX_SUN_1) {Γ : Set ℝ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ) :
    MirrorInequality Γ := by
  apply mirrorInequality_of_halfEstimate hm
  intro a b t _ _ ht hw
  have had : Admissible t (reflectedSector Γ a b) :=
    ⟨reflectedSector_sub Γ a b, reflectedSector_measurable hs hm a b,
      volume_reflectedSector hs hm hw⟩
  exact halfEstimate_of_first_lower hs hm ht hw
    ((oddCosInf_le_symmetric_first ht).trans (h t ht _ had))
def CX_ODD_MOMENT : Prop :=
  ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
    steklovEig k Γ = (r : ℝ) * oddCosInf α →
      ∃ ϕ : ℝ, 2 * Real.sin (Real.pi * α) ≤
        ∫ x in Γ, Real.cos (((k + 1 : ℕ) : ℝ) * (x - ϕ))
theorem target_of_sun_and_moment (hsun : CX_SUN_1) (hmoment : CX_ODD_MOMENT) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal := by
  apply target_of_mirror_and_rigidity (fun _ _ _ had => mirror_of_sun hsun had.1 had.2.1)
  intro k r hk ho hr α ha Γ had heq
  exact rotation_of_fourierSaturation had.1 had.2.1 ha (Nat.succ_pos k)
    ((fourierSaturation_iff had.1 had.2.2 ha (Nat.succ_pos k)).mpr
      (hmoment k r hk ho hr α ha Γ had heq))
def CX_SUN_1_RIGID : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible t E →
    steklovEig 1 E = steklovEig 1 (symArcs t 2) →
      ∃ β : ℝ, volume (E \ rotSet β (symArcs t 2)) = 0 ∧
        volume (rotSet β (symArcs t 2) \ E) = 0
def CX_SUN_1_FULL : Prop := CX_SUN_1 ∧ CX_SUN_1_RIGID
def WXSharp (Γ : Set ℝ) (q a b : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → WXRate (sectorWeight Γ a b) c → q ≤ (b-a)*c
theorem wxRate_profile (hsun : CX_SUN_1) {Γ : Set ℝ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hw : HalfWeight (sectorWeight Γ a b) t) :
    0 ≤ oddCosRecip t ∧ WXRate (sectorWeight Γ a b) (oddCosRecip t) := by
  rcases ht.1.eq_or_lt with h | hp
  · subst t
    rw [oddCosRecip_zero]
    exact ⟨le_rfl, wxRate_zero hw⟩
  rcases ht.2.eq_or_lt with h | hu
  · subst t
    exact ⟨by rw [oddCosRecip_one]; exact zero_le_one, halfEstimate_full hw⟩
  have hi : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp, hu⟩
  have had : Admissible t (reflectedSector Γ a b) :=
    ⟨reflectedSector_sub Γ a b, reflectedSector_measurable hs hm a b,
      volume_reflectedSector hs hm hw⟩
  exact ⟨(hp.trans (lt_oddCosRecip hi)).le, halfEstimate_of_first_lower hs hm hi hw
    ((oddCosInf_le_symmetric_first hi).trans (hsun t hi _ had))⟩
theorem wxSharp_rigid (h : CX_SUN_1_FULL) {Γ : Set ℝ} {a b α q : ℝ} (had : Admissible α Γ)
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hab : a < b) (hw : HalfWeight (sectorWeight Γ a b) α)
    (hcost : (b-a)*oddCosRecip α = q) (hsharp : WXSharp Γ q a b) :
    volume (reflectedSector Γ a b \ symArcs α 2) = 0 ∧
    volume (symArcs α 2 \ reflectedSector Γ a b) = 0 := by
  have hd : Admissible α (reflectedSector Γ a b) :=
    ⟨reflectedSector_sub Γ a b, reflectedSector_measurable had.1 had.2.1 a b,
      volume_reflectedSector had.1 had.2.1 hw⟩
  have hl := h.1 α ha _ hd
  have hp : 0 < steklovEig 1 (symArcs α 2) := by
    rw [symmetric_first_eq_oddCosInf ha]
    exact zero_lt_one.trans_le (one_le_oddCosInf ha)
  have he : steklovEig 1 (reflectedSector Γ a b) = steklovEig 1 (symArcs α 2) := by
    refine le_antisymm (le_of_not_gt fun hlt => ?_) hl
    have hpos := hp.trans hlt
    have hu := hsharp _ (inv_pos.mpr hpos).le
      (wxRate_of_first_lower had.1 had.2.1 ha hw hpos le_rfl)
    rw [← hcost, oddCosRecip_interior ha, ← symmetric_first_eq_oddCosInf ha] at hu
    exact (mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hp hlt) (sub_pos.mpr hab)).not_ge
      (by simpa only [one_div] using hu)
  obtain ⟨β, h₁, h₂⟩ := h.2 α ha _ hd he
  rcases reflectedSector_orientation had.1 had.2.1 ha hw h₁ h₂ with hh | hv
  · exact hh
  · have hu := hsharp α ha.1.le (halfEstimate_vertical_strict ha hv)
    rw [← hcost] at hu
    exact ((mul_lt_mul_of_pos_left (lt_oddCosRecip ha) (sub_pos.mpr hab)).not_ge hu).elim
theorem wx_moment_of_sharp (h : CX_SUN_1_FULL) {k : ℕ} {Γ : Set ℝ} {α q : ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (hq : 0 < q) (hQ : ((k : ℝ)+1) * q = 2 * Real.pi * oddCosRecip α)
    (C : WXCut k Γ α q) (z : ℝ)
    (hsharp : ∀ i : Fin (k+1), WXSharp Γ q (C.cutPoint z i.val) (C.cutPoint z (i.val+1))) :
    (∫ x in Γ, Real.cos (((k+1 : ℕ) : ℝ) * (x - C.cutPoint z 0))) =
      2 * Real.sin (Real.pi * α) := by
  have he (i : Fin (k+1)) :
      C.cellWidth z i.val * oddCosRecip α = q ∧
      HalfWeight (sectorWeight Γ (C.cutPoint z i.val) (C.cutPoint z (i.val+1))) α := by
    obtain ⟨ht, _, hcost⟩ := C.cellFraction_spec hq z i.val
    have hw := C.cell_halfWeight had.2.1 hq z i.val
    obtain ⟨hpos, hu⟩ := wxRate_profile h.1 had.1 had.2.1 ht hw
    have hlo := hsharp i _ hpos hu
    have hwidth : 0 < C.cellWidth z i.val := sub_pos.mpr (C.cutPoint_lt hq z i.val)
    have htouch : oddCosRecip (C.cellFraction z i.val) = C.d + C.s * C.cellFraction z i.val :=
      le_antisymm (C.support _ ht) (le_of_mul_le_mul_left (hcost.le.trans hlo) hwidth)
    have htα := oddCosRecip_contact_unique C.hd C.hs C.support ht
      (Set.Ioo_subset_Icc_self ha) htouch C.touch.symm
    rw [htα, C.touch] at hcost
    rw [htα] at hw
    exact ⟨hcost, hw⟩
  apply odd_moment_of_reflected_cells had.1 had.2.1 ha (Nat.succ_pos k) (C.cutPoint z)
  · intro i
    rw [Nat.cast_succ]
    have hm : 0 < (k : ℝ) + 1 := by positivity
    apply (eq_div_iff hm.ne').mpr
    apply mul_right_cancel₀ (ha.1.trans (lt_oddCosRecip ha)).ne'
    rw [mul_right_comm, ← hQ, mul_comm ((k : ℝ)+1)]
    exact congrArg (· * ((k : ℝ)+1)) (he i).1
  · intro i
    exact wxSharp_rigid h had ha (C.cutPoint_lt hq z i.val) (he i).2 (he i).1 (hsharp i)
def WXSharpCuts : Prop :=
  ∀ {k : ℕ} {Γ : Set ℝ} {α q : ℝ}, 0 < k → α ∈ Set.Ioo (0 : ℝ) 1 →
    Admissible α Γ → 0 < q → ∀ C : WXCut k Γ α q, ∃ z : ℝ,
      ∀ i : Fin (k+1), WXSharp Γ q (C.cutPoint z i.val) (C.cutPoint z (i.val+1))
theorem odd_moment_of_sun_and_sharp (h : CX_SUN_1_FULL) (hcut : WXSharpCuts) : CX_ODD_MOMENT := by
  intro k r hk ho hr α ha Γ had heq
  let q := cutStep k oddCosRecip α
  have hm : 0 < (k : ℝ)+1 := by positivity
  have hq : 0 < q := div_pos (mul_pos Real.two_pi_pos (ha.1.trans (lt_oddCosRecip ha))) hm
  have hQ : ((k : ℝ)+1)*q = 2*Real.pi*oddCosRecip α := mul_div_cancel₀ _ hm.ne'
  obtain ⟨C⟩ := exists_wxCut ho hr ha had.1 had.2.1 had.2.2 hq hQ
    (heq.trans (profile_cut_value hr ha).symm)
    (reflectedBound_of_mirror had.2.1 (mirror_of_sun h.1 had.1 had.2.1))
  obtain ⟨z, hz⟩ := hcut (by omega) ha had hq C
  exact ⟨C.cutPoint z 0, (wx_moment_of_sharp h ha had hq hQ C z hz).ge⟩
theorem sharpCuts_of_sun (h : CX_SUN_1) : WXSharpCuts := by
  intro k Γ α q hk _ha had hq C
  refine ⟨C.z₀, ?_⟩
  intro i
  exact C.sharp_of_nonvanishing had.2.1 had.1 (mirror_of_sun h had.1 had.2.1) hk hq i
    (C.cellEnergy_not_tendsto_zero had.2.1 had.1 hq i)
    (fun {_ _ _ _} hab hc hlt hr => wxRate_open had.2.1 hab hc hlt hr)
theorem odd_moment_of_sun_full (h : CX_SUN_1_FULL) : CX_ODD_MOMENT :=
  odd_moment_of_sun_and_sharp h (sharpCuts_of_sun h.1)
theorem target_of_sun_full (h : CX_SUN_1_FULL) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_and_moment h.1 (odd_moment_of_sun_full h)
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
theorem disk_minimization_odd :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_full sun_first_full
end SteklovOdd

theorem OMA.solution : type_of% @OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.main :=
  SteklovOdd.disk_minimization_odd
