-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.inv_diag
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:26:41.288159+00:00
-- url     : https://prove2.me/submissions/91f8a078-8e5b-4f3b-93e6-d4e492c8ea09

import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {n : ℕ}
theorem _root_.solution (U : GL (Fin n) ℂ) (hU : U.val.BlockTriangular id) (i : Fin n) :
    (U⁻¹).val i i * U.val i i = 1  := by
  have hu : IsUnit U.val.det := (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit U)
  have : Invertible U.val := Matrix.invertibleOfIsUnitDet _ hu
  have hbt : (U.val⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hU
  have hinv : (U⁻¹).val = U.val⁻¹ := Matrix.coe_units_inv U
  have h1 : (U.val⁻¹ * U.val) i i = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rw [hinv]; exact h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · rw [hbt (show id b < id i from h), zero_mul]
    · rw [hU (show id i < id b from h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

