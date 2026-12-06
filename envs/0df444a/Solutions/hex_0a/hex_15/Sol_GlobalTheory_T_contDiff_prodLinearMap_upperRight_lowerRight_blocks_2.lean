-- Prove2me | solution 2 for GlobalTheory.T.contDiff_prodLinearMap_upperRight_lowerRight_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:37.514512+00:00
-- url     : https://prove2.me/submissions/5e5a347f-b014-4612-9c47-8d44a102f386

import Mathlib
import Definitions.hex_f8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffProdLinearMapUpperRightLowerRightBlocks
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffProdLinearMapUpperRightLowerRightBlocksStatement
import Theorems.hex_da.hex_3b.Thm_GlobalTheory_FockFamily_contDiff_blockB_blockD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : ℝ → (V × V) →ₗ[ℝ] (V × V)), (∀ w, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => J t w) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => GlobalTheory.FockFamily.blockB (J t)) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => GlobalTheory.FockFamily.blockD (J t)) := by
  first | exact @GlobalTheory.FockFamily.contDiff_blockB_blockD | exact GlobalTheory.FockFamily.contDiff_blockB_blockD | (intros; apply GlobalTheory.FockFamily.contDiff_blockB_blockD <;> assumption)
end _root_.GlobalTheory.T
