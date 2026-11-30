-- Prove2me | solution 1 for GlobalTheory.T.flagGradedPieceSizes_stabiliser_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:50:01.308576+00:00
-- url     : https://prove2.me/submissions/18032905-f74c-4d98-82b1-9217e7c959a0

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGradedPieceSizesStabiliserMul
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_53.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGradedPieceSizesStabiliserMulStatement
import Theorems.hex_03.hex_08.Thm_GlobalTheory_FlagSizeInv_sizesAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (xf : I.Gf) (a : ℕ) (j : Fin a → ℕ) (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)), IsSatFlag I (lamX I (1, xf)) j S → ∀ γ ∈ flagGroup I xf S, ∀ g : I.Ginf, sizesAt I xf S (γ * g) = sizesAt I xf S g := by
  first | exact @GlobalTheory.FlagSizeInv.sizesAt_mul | exact GlobalTheory.FlagSizeInv.sizesAt_mul | (intros; apply GlobalTheory.FlagSizeInv.sizesAt_mul <;> assumption)
end _root_.GlobalTheory.T
