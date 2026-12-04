-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.archSize_smul_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:27:26.143422+00:00
-- url     : https://prove2.me/submissions/44aa971c-e546-4d16-a131-b2323bf7ee6e

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Theorems.hex_15.hex_09.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_sum_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField MeasureTheory GlobalTheory.ChowHt GlobalTheory.HeightUnique ReciprocityTheory.MultiplicativeHeights
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
namespace PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
theorem _root_.solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (x : Fin N → ℂ) :
    GlobalTheory.Adelic.archSize (c • A) x ^ 2 = ‖c‖ ^ 2 * GlobalTheory.Adelic.archSize A x ^ 2 := by
  rw [GlobalTheory.Adelic.archSize, GlobalTheory.Adelic.archSize, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), sum_smul]
end PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
