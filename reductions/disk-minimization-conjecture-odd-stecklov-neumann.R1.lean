import OMAStatements.S_disk_minimization_conjecture_odd_stecklov_neumann

/- Odd Steklov–Neumann disk minimization. Formal proof by randogelist with Codex.
Based on the conjecture of Kao, Osting, Tan and Viator (arXiv:2509.15975),
the work of Jihua Sun (arXiv:2612.11040), and the cited Left to Solve statement.
The original statement is copyright 2026 Guillaume Baud and the Left to Solve contributors.
Source development in SteklovOdd at revision 7bbd614ec2b9bf9eba6dba1052bae4b9bf038faf.
Apache-2.0. -/

namespace OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- The first positive eigenvalue is minimized by an antipodal pair.
Equality determines the boundary set up to rotation and null sets. -/
def H1 : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ E : Set ℝ,
    (E ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet E ∧
      volume E = ENNReal.ofReal (2 * Real.pi * t)) →
    steklovEig 1 (symArcs t 2) ≤ steklovEig 1 E ∧
    (steklovEig 1 E = steklovEig 1 (symArcs t 2) →
      ∃ β : ℝ, volume (E \ rotSet β (symArcs t 2)) = 0 ∧
        volume (rotSet β (symArcs t 2) \ E) = 0)

/-- Transfer the sharp first-index comparison to odd indices. At
the scaled first eigenvalue the indicated Fourier moment saturates. -/
def H2 : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ E : Set ℝ,
    (E ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet E ∧
      volume E = ENNReal.ofReal (2 * Real.pi * t)) →
    steklovEig 1 E ≤ steklovEig 1 (symArcs t 2) →
    steklovEig 1 E = steklovEig 1 (symArcs t 2) ∧
      ∃ β : ℝ, volume (E \ rotSet β (symArcs t 2)) = 0 ∧
        volume (rotSet β (symArcs t 2) \ E) = 0) →
  ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      steklovEig k (symArcs α (k + 1)) = (r : ℝ) * steklovEig 1 (symArcs α 2) ∧
      ∀ Γ : Set ℝ, (Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet Γ ∧
        volume Γ = ENNReal.ofReal (2 * Real.pi * α)) →
        (r : ℝ) * steklovEig 1 (symArcs α 2) ≤ steklovEig k Γ ∧
        (steklovEig k Γ = (r : ℝ) * steklovEig 1 (symArcs α 2) →
          ∃ ϕ : ℝ, 2 * Real.sin (Real.pi * α) ≤
            ∫ x in Γ, Real.cos (((k + 1 : ℕ) : ℝ) * (x - ϕ)))

/-- Rigidity at a maximal Fourier moment, for every positive frequency. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ : Set ℝ,
    Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → MeasurableSet Γ →
    volume Γ = ENNReal.ofReal (2 * Real.pi * α) →
    (∃ ϕ : ℝ, 2 * Real.sin (Real.pi * α) ≤
      ∫ x in Γ, Real.cos ((m : ℝ) * (x - ϕ))) →
    ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α m)) = 0 ∧
      volume (rotSet ϕ (symArcs α m) \ Γ) = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.main := by
  intro first liftOdd rigid k hk ho α ha hb Γ hs hm hv
  obtain ⟨r, hr⟩ := ho.add_one
  rw [← two_mul] at hr
  have transfer := liftOdd (fun t ht E hE he => by
    obtain ⟨lo, eq⟩ := first t ht E hE
    exact ⟨le_antisymm he lo, eq (le_antisymm he lo)⟩)
  obtain ⟨scale, bound⟩ := transfer k r hk ho hr α ⟨ha, hb⟩
  obtain ⟨lo, moment⟩ := bound Γ ⟨hs, hm, hv⟩
  exact ⟨scale.le.trans lo, fun he => rigid (k + 1) (Nat.succ_pos k) α
    ⟨ha, hb⟩ Γ hs hm hv (moment (he.trans scale))⟩

end OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1
