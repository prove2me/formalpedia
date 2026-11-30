-- Prove2me | solution 1 for GlobalTheory.KroneckerCongruence.map_liftV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:16.729841+00:00
-- url     : https://prove2.me/submissions/ce39e8ff-895f-471a-9288-ce6b79b2071b

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
import Theorems.hex_dc.hex_c5.Thm_GlobalTheory_KroneckerCongruence_hahnSeriesCoeffRingHomMap_coeff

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
namespace GlobalTheory.KroneckerCongruence
theorem _root_.solution (x : HahnSeries ℚ Ω) (h : ∀ r, x.coeff r ∈ V) : hahnSeriesCoeffRingHomMap V.subtype (liftV V x h) = x := by
  ext r; rw [hahnSeriesCoeffRingHomMap_coeff]; rfl
end GlobalTheory.KroneckerCongruence
