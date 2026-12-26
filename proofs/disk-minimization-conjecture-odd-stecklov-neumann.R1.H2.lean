import OMAReductions.R_disk_minimization_conjecture_odd_stecklov_neumann_R1

/- Odd Steklov–Neumann disk minimization. Formal proof by randogelist with Codex.
Based on the conjecture of Kao, Osting, Tan and Viator (arXiv:2509.15975),
the work of Jihua Sun (arXiv:2612.11040), and the cited Left to Solve statement.
The original statement is copyright 2026 Guillaume Baud and the Left to Solve contributors.
Source development in SteklovOdd at revision 7bbd614ec2b9bf9eba6dba1052bae4b9bf038faf.
Apache-2.0. -/

namespace DiskStep2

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
open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
noncomputable def matrixEnergy {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Real.pi * ∑ i : Fin N, (2 * (i.val : ℝ) + 1) * (v i) ^ 2
private theorem finite_band_sum {N : ℕ} {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ a.support, g i (a i)) = ∑ i : Fin N, g i.val (a i.val) :=
  (Finsupp.sum_of_support_subset a hs g (fun i _ => hg i)).trans
    (Finset.sum_range (n := N) (fun i => g i (a i)))
theorem band_energy_eq_matrixEnergy {N : ℕ} {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N) :
    dirichletEnergy (baseMode 1 a) = matrixEnergy (fun i : Fin N => a i.val) := by
  rw [energy_baseMode_formula Nat.one_pos, matrixEnergy]
  apply congrArg (Real.pi * ·)
  simpa only [modeFreq, Nat.mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    using finite_band_sum hs (fun i u => (modeFreq 1 i : ℝ) * u ^ 2) (by simp)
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
open Set
noncomputable def halfNormSq (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.pi / 2 * ∑ i ∈ Finset.range N, (v i)^2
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
open Set MeasureTheory
noncomputable def halfMean (w f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..Real.pi, w x * f x) / (Real.pi * t)
variable {w f : ℝ → ℝ} {t : ℝ}
end SteklovOdd

namespace SteklovOdd
theorem halfSeries_scale (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    halfSeries (fun i => c * v i) N = fun x => c * halfSeries v N x := by
  funext x
  simp only [halfSeries, Finset.mul_sum, mul_assoc]
theorem halfMass_scale (w f : ℝ → ℝ) (c : ℝ) :
    halfMass w (fun x => c * f x) = c ^ 2 * halfMass w f := by
  have he (x : ℝ) : w x * (c * f x) ^ 2 = c ^ 2 * (w x * f x ^ 2) := by ring
  simp only [halfMass, he, intervalIntegral.integral_const_mul]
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
noncomputable def tailMass (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(Real.pi * t / 2), f x ^ 2) +
    (∫ x in (Real.pi - Real.pi * t / 2)..Real.pi, f x ^ 2)
theorem tailMass_fold {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    tailMass t f = ∫ x in (0 : ℝ)..(Real.pi * t / 2), f x ^ 2 + f (Real.pi - x) ^ 2 := by
  have hc : Continuous (fun x => f (Real.pi - x) ^ 2) :=
    (hf.comp (continuous_const.sub continuous_id)).pow 2
  rw [tailMass, intervalIntegral.integral_add (f := fun x => f x ^ 2)
      (g := fun x => f (Real.pi - x) ^ 2) ((hf.pow 2).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun x => f x ^ 2), sub_zero]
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
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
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
theorem profile_symmetric_value_of_concave {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) = (r : ℝ) * oddCosInf α :=
  (profile_comparison_of_concave ho hk ha (admissible_symArcs ha (Nat.succ_pos k)) hc href).2 rfl
theorem profile_symmetric_scaling_of_concave {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) = (r : ℝ) * steklovEig 1 (symArcs α 2) := by
  have h₁ : steklovEig 1 (symArcs α 2) = oddCosInf α := by
    simpa only [Nat.cast_one, one_mul] using
      profile_symmetric_value_of_concave (k := 1) (r := 1) odd_one rfl ha hc href
  rw [h₁, profile_symmetric_value_of_concave ho hk ha hc href]
theorem profileReflection_of_mirror
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ) :
    ProfileReflection :=
  fun α ha Γ had => reflectedBound_of_mirror had.2.1 (hmirror α ha Γ had)
theorem profile_comparison_of_reflection {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) :=
  profile_comparison_of_concave ho hk ha had oddCosRecip_concave_closed href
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
theorem profileReflection_of_sun (h : CX_SUN_1) : ProfileReflection :=
  profileReflection_of_mirror (fun _ _ _ had => mirror_of_sun h had.1 had.2.1)
theorem odd_comparison_of_sun (h : CX_SUN_1) {k : ℕ} (ho : Odd k)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {Γ : Set ℝ} (had : Admissible α Γ) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ := by
  obtain ⟨r, hr⟩ := ho.add_one
  rw [← two_mul] at hr
  exact (profile_comparison_of_reflection ho hr ha had (profileReflection_of_sun h)).1
def CX_ODD_MOMENT : Prop :=
  ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
    steklovEig k Γ = (r : ℝ) * oddCosInf α →
      ∃ ϕ : ℝ, 2 * Real.sin (Real.pi * α) ≤
        ∫ x in Γ, Real.cos (((k + 1 : ℕ) : ℝ) * (x - ϕ))
theorem sharp_scaling_of_sun (hsun : CX_SUN_1) {k r : ℕ}
    (ho : Odd k) (hr : k + 1 = 2 * r) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    steklovEig k (symArcs α (k + 1)) = (r : ℝ) * steklovEig 1 (symArcs α 2) ∧
    ∀ Γ, Admissible α Γ → (r : ℝ) * steklovEig 1 (symArcs α 2) ≤ steklovEig k Γ := by
  have he := profile_symmetric_scaling_of_concave ho hr ha oddCosRecip_concave_closed
    (profileReflection_of_sun hsun)
  exact ⟨he, fun _ had => he.ge.trans (odd_comparison_of_sun hsun ho ha had)⟩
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
open Filter Topology
end SteklovOdd

end DiskStep2

open DiskStep2.SteklovOdd MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem OMA.solution : OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1.H2 := by
  intro first k r hk ho hr α ha
  have base : CX_SUN_1_FULL := by
    constructor
    · intro t ht E hE
      rcases le_total (steklovEig 1 (symArcs t 2)) (steklovEig 1 E) with h | h
      · exact h
      · exact (first t ht E hE h).1.ge
    · intro t ht E hE he
      exact (first t ht E hE he.le).2
  obtain ⟨scale, lo⟩ := sharp_scaling_of_sun base.1 ho hr ha
  refine ⟨scale, ?_⟩
  intro Γ hΓ
  refine ⟨lo Γ hΓ, ?_⟩
  intro he
  apply odd_moment_of_sun_full base k r hk ho hr α ha Γ hΓ
  rw [symmetric_first_eq_oddCosInf ha] at he
  exact he
