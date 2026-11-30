-- Prove2me | solution 1 for GlobalTheory.BadShare.FirstRows.exists_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:20:28.876266+00:00
-- url     : https://prove2.me/submissions/59e1e7ee-7bc0-4c71-8eed-87acda550f00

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
theorem _root_.solution {k : ℕ} {j : GG g N} (hj : IsUp g N j)
    (hk : ∀ a b : Fin N, (a : ℕ) < k → (b : ℕ) = k → j.val a b = 0) :
    ∃ u : GG g N, IsUp g N u ∧ InBlock k u ∧
      ∀ a b : Fin N, (b : ℕ) ≤ k → (u⁻¹ * j).val a b = if a = b then 1 else 0 := by
  let A : Matrix (Fin N) (Fin N) (ZMod g) := fun a b =>
    if (a : ℕ) < k ∧ (b : ℕ) < k then j.val a b else if a = b then 1 else 0
  have hd : ∀ a, A a a = 1 := by
    intro a; simp [A, hj.1]
  have hl : ∀ a b, b < a → A a b = 0 := by
    intro a b hab; simp [A, hj.2 a b hab, hab.ne']
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular (fun a b hab => hl a b hab)]
    simp [hd]
  let u : GG g N := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet
  have hu : u.val = A := rfl
  refine ⟨u, ⟨hd, hl⟩, ?_, ?_⟩
  · intro a b hab
    rw [hu]
    exact if_neg (by omega)
  · intro a b hb
    have h1 : ∀ c, j.val c b = u.val c b := by
      intro c
      rw [hu]
      simp only [A]
      split_ifs with h1 h2
      · rfl
      · subst h2; exact hj.1 _
      · rcases lt_or_gt_of_ne h2 with h | h
        · have : (c : ℕ) < b := h
          exact hk c b (by omega) (by omega)
        · exact hj.2 _ _ h
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_congr rfl fun c _ => by rw [h1 c],
      ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel]
    simp [Matrix.one_apply]
end GlobalTheory.BadShare.FirstRows
