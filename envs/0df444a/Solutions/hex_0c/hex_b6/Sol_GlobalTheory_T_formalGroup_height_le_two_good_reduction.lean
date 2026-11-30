-- Prove2me | solution 1 for GlobalTheory.T.formalGroup_height_le_two_good_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:42.422582+00:00
-- url     : https://prove2.me/submissions/a971b5d7-55b4-407b-921b-acb4468b568d

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReduction
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_54.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReductionStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_7a.hex_cb.Thm_GlobalTheory_HeightTwo_height_le_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : PeriodPair) (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ (ι : ℂ ≃+* ℂ_[l]), ‖ι L.g₂‖ ≤ 1 → ‖ι L.g₃‖ ≤ 1 → ‖ι L.g₂ ^ 3 - 27 * ι L.g₃ ^ 2‖ = 1 → ∃ n, n ≤ l ^ 2 ∧ ‖coeff n (Formalism.L2.Th1.C.mulBy (Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃))) (Formalism.L2.Th1.A.expSer (Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃))) (l : ℂ_[l]))‖ = 1 := by
  first | exact @GlobalTheory.HeightTwo.height_le_two | exact GlobalTheory.HeightTwo.height_le_two | (intros; apply GlobalTheory.HeightTwo.height_le_two <;> assumption)
end _root_.GlobalTheory.T
