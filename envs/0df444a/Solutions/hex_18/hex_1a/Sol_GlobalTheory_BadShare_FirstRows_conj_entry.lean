-- Prove2me | solution 1 for GlobalTheory.BadShare.FirstRows.conj_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:51:22.578204+00:00
-- url     : https://prove2.me/submissions/818d985c-4bba-4fbc-846d-6ee3622612be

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
import Theorems.hex_de.hex_9b.Thm_GlobalTheory_BadShare_FirstRows_InBlock_inv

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
theorem _root_.solution {k : ℕ} {h n : GG g N} (hh : InBlock k h)
    (hn : ∀ a b : Fin N, (b : ℕ) ≤ k → n.val a b = if a = b then 1 else 0)
    (a b : Fin N) (hab : (b : ℕ) ≤ k ∨ k ≤ (a : ℕ)) : (h⁻¹ * (n * h)).val a b = n.val a b := by
  by_cases hb : (b : ℕ) ≤ k
  · have h1 : ∀ a, (n.val * h.val) a b = h.val a b := by
      intro a
      have : ∀ c, n.val a c * h.val c b = (if a = c then 1 else 0) * h.val c b := by
        intro c
        by_cases hc : (c : ℕ) ≤ k
        · rw [hn a c hc]
        · have : c ≠ b := by rintro rfl; exact hc hb
          rw [hh c b (Or.inl (by omega)), if_neg this, mul_zero, mul_zero]
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun c _ => this c]
      simp
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_congr rfl fun c _ => by rw [h1 c],
      ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, hn a b hb]
    simp [Matrix.one_apply]
  · have ha : k ≤ (a : ℕ) := by omega
    rw [Units.val_mul, Units.val_mul, hh.inv.mul_left _ _ _ ha, hh.mul_right _ _ _ (by omega)]
end GlobalTheory.BadShare.FirstRows
