-- Prove2me | solution 1 for GlobalTheory.LineDerWord.two_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:24.010482+00:00
-- url     : https://prove2.me/submissions/c600c858-461f-4347-aa2f-a9f2f844f2d5

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_44.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LineDerWord
namespace GlobalTheory.LineDerWord
theorem _root_.solution : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top
end GlobalTheory.LineDerWord
