-- Prove2me | solution 1 for GlobalTheory.BadShare.FirstRows.InBlock.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:29:32.027897+00:00
-- url     : https://prove2.me/submissions/2aec4648-3748-4da4-b395-3de0b2b57b46

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_94.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependentStatement
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCosetStatement
import Definitions.hex_37.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelevantBruhatCellsLevelDatumStatement
import Definitions.hex_54.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirst
import Theorems.hex_13.hex_89.Thm_GlobalTheory_BadShare_FirstRows_InBlock_mul_right
import Theorems.hex_b2.hex_c8.Thm_GlobalTheory_BadShare_FirstRows_InBlock_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.FirstRows
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.FirstRows
namespace InBlock
theorem _root_.solution {k : ℕ} (h h' : GG g N) (hh : InBlock k h) (hh' : InBlock k h') : InBlock k (h * h') := by
  intro a b hab
  rw [Units.val_mul]
  rcases hab with ha | hb
  · rw [hh.mul_left _ _ _ ha]; exact hh' a b (Or.inl ha)
  · rw [hh'.mul_right _ _ _ hb]; exact hh a b (Or.inr hb)
end InBlock
end GlobalTheory.BadShare.FirstRows
