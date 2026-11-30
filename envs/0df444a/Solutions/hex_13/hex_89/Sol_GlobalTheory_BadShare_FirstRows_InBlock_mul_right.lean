-- Prove2me | solution 1 for GlobalTheory.BadShare.FirstRows.InBlock.mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:21:08.646047+00:00
-- url     : https://prove2.me/submissions/34c4233f-567d-419d-bacb-6e7751fa76cc

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_94.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependentStatement
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCosetStatement
import Definitions.hex_37.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelevantBruhatCellsLevelDatumStatement
import Definitions.hex_54.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirst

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
theorem _root_.solution {k : ℕ} {h : GG g N} (hh : InBlock k h) (A : Matrix (Fin N) (Fin N) (ZMod g))
    (a b : Fin N) (hb : k ≤ (b : ℕ)) : (A * h.val) a b = A a b := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun c _ => by rw [hh c b (Or.inr hb)]]
  simp
end InBlock
end GlobalTheory.BadShare.FirstRows
