-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.UH_left_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:41:21.408219+00:00
-- url     : https://prove2.me/submissions/7be3e51a-3851-47da-a59a-93982c85de08

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r : ℕ)
theorem hpk_sq_aux (k r : ℕ) : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  set c : ℕ := if i.val < r ∨ r + k < i.val then 2 * r + k - i.val else i.val with hc
  have hcl : c < 2 * r + k + 1 := by rw [hc]; split_ifs <;> omega
  have key : ∀ l : Fin (2 * r + k + 1), Hpk k r i l * Hpk k r l j =
      if l.val = c then (if i = j then 1 else 0) else 0 := by
    intro l
    unfold Hpk
    rw [hc]
    simp only [Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  simp_rw [key]
  rw [Finset.sum_eq_single ⟨c, hcl⟩]
  · simp
  · intro l _ hl
    have : l.val ≠ c := fun h => hl (Fin.ext h)
    simp [this]
  · simp

theorem uh_left_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : Hpk k r * gᴴ * Hpk k r * g = 1 := by
  calc Hpk k r * gᴴ * Hpk k r * g = Hpk k r * (gᴴ * Hpk k r * g) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hg, hpk_sq_aux]

theorem uh_inv_eq_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : g⁻¹ = Hpk k r * gᴴ * Hpk k r :=
  Matrix.inv_eq_left_inv (uh_left_aux hg)

theorem uh_right_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : g * (Hpk k r * gᴴ * Hpk k r) = 1 :=
  mul_eq_one_comm.mp (uh_left_aux hg)

theorem solution {g : Mat k r} (hg : g ∈ GV k r) : Hpk k r * gᴴ * Hpk k r * g = 1 := by
  exact uh_left_aux hg

