-- Prove2me | solution 1 for PI.QuotSetU.UnitaryGroupMassFormula.hpk_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:54:07.936715+00:00
-- url     : https://prove2.me/submissions/b848c7e9-4406-4dda-b242-7b9cc235d071

import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
theorem aux_hpk_key (k r : ℕ) (i l : Fin (2 * r + k + 1)) :
    PI.QuotSetU.Hpk k r i l =
      if (l : ℕ) = (if r ≤ (i : ℕ) ∧ (i : ℕ) ≤ r + k then (i : ℕ) else 2 * r + k - (i : ℕ)) then
        (if (r ≤ (i : ℕ) ∧ (i : ℕ) ≤ r + k ∧ (i : ℕ) = r + k) then (-1 : ℂ) else 1) else 0 := by
  unfold PI.QuotSetU.Hpk
  have hi := i.isLt
  have hl := l.isLt
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all | omega
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU
theorem _root_.solution (k r : ℕ) : Hpk k r ∈ UH (Hpk k r)  := by
  have hsymm : ∀ i j : Fin (2 * r + k + 1), PI.QuotSetU.Hpk k r i j = PI.QuotSetU.Hpk k r j i := by
    intro i j
    rw [aux_hpk_key, aux_hpk_key]
    have hi := i.isLt
    have hj := j.isLt
    split_ifs <;> first | rfl | (exfalso; omega) | simp_all | omega
  have hH : (PI.QuotSetU.Hpk k r)ᴴ = PI.QuotSetU.Hpk k r := by
    ext i j
    rw [Matrix.conjTranspose_apply, ← hsymm]
    rw [aux_hpk_key]
    split_ifs <;> simp
  have hsq : PI.QuotSetU.Hpk k r * PI.QuotSetU.Hpk k r = 1 := by
    let f : ℕ → ℕ := fun x => if r ≤ x ∧ x ≤ r + k then x else 2 * r + k - x
    let s : ℕ → ℂ := fun x => if (r ≤ x ∧ x ≤ r + k ∧ x = r + k) then (-1 : ℂ) else 1
    have key' : ∀ i l : Fin (2 * r + k + 1), PI.QuotSetU.Hpk k r i l = if (l : ℕ) = f (i : ℕ) then s (i : ℕ) else 0 :=
      fun i l => aux_hpk_key k r i l
    have hflt : ∀ x : ℕ, x < 2 * r + k + 1 → f x < 2 * r + k + 1 := by
      intro x hx
      simp only [f]
      split_ifs <;> omega
    have hff : ∀ x : ℕ, x < 2 * r + k + 1 → f (f x) = x := by
      intro x hx
      simp only [f]
      split_ifs <;> omega
    have hsf : ∀ x : ℕ, x < 2 * r + k + 1 → s (f x) = s x := by
      intro x hx
      simp only [s, f]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hss : ∀ x : ℕ, s x * s x = 1 := by
      intro x
      simp only [s]
      split_ifs <;> norm_num
    ext i j
    rw [Matrix.mul_apply]
    have hi := i.isLt
    rw [Finset.sum_eq_single (⟨f i, hflt _ i.isLt⟩ : Fin (2 * r + k + 1))]
    · rw [key' i ⟨f i, hflt _ i.isLt⟩, key' ⟨f i, hflt _ i.isLt⟩ j, Matrix.one_apply]
      simp only [if_true]
      rw [hff _ hi, hsf _ hi]
      by_cases hc : i = j
      · subst hc
        simp [hss]
      · have hc' : ¬ ((j : ℕ) = (i : ℕ)) := fun h => hc (Fin.ext h.symm)
        simp [hc, hc']
    · intro l _ hl
      rw [key' i l, if_neg]
      · simp
      · intro h
        apply hl
        apply Fin.ext
        exact h
    · intro h
      exact absurd (Finset.mem_univ _) h
  show (PI.QuotSetU.Hpk k r)ᴴ * PI.QuotSetU.Hpk k r * PI.QuotSetU.Hpk k r = PI.QuotSetU.Hpk k r
  rw [hH, Matrix.mul_assoc, hsq, Matrix.mul_one]

