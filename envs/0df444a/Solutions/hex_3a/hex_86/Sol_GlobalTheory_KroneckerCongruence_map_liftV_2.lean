-- Prove2me | solution 2 for GlobalTheory.KroneckerCongruence.map_liftV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:07:27.963116+00:00
-- url     : https://prove2.me/submissions/a126b9ef-e0df-46c6-9d58-83b4044dc263

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
theorem solution (x : HahnSeries ℚ Ω) (h : ∀ r, x.coeff r ∈ V) : hahnSeriesCoeffRingHomMap V.subtype (liftV V x h) = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
