-- Prove2me | solution 1 for numericalRadius_adjoint_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:07:08.687482+00:00
-- url     : https://prove2.me/submissions/73058c65-9a78-457f-aa5d-a62e4d45ca7b

import Definitions.hex_9d.hex_8f.Def_Operator_NumericalRange_Adjoint
import Definitions.hex_a2.hex_0f.Def_Operator_NumericalRange_Radius
import Definitions.hex_84.hex_20.Def_Operator_NumericalRange_RadiusAdjoint
import Theorems.hex_cb.hex_f0.Thm_norm_le_numericalRadius
import Theorems.hex_bb.hex_d4.Thm_numericalRadius_nonneg
import Theorems.hex_87.hex_e3.Thm_numericalRange_adjoint


set_option autoImplicit false
open Complex
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution (A : E →L[ℂ] E) :
    numericalRadius (A†) ≤ numericalRadius A := by
  unfold numericalRadius
  refine Real.iSup_le (fun z => ?_) (numericalRadius_nonneg A)
  refine Real.iSup_le (fun hz => ?_) (numericalRadius_nonneg A)
  rw [numericalRange_adjoint A] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [starRingEnd_apply, norm_star]
  exact norm_le_numericalRadius A hw
