-- Prove2me | solution 1 for GlobalTheory.BadShare.LevGroup.lev_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:19.930403+00:00
-- url     : https://prove2.me/submissions/d6665277-1110-4473-bd1b-843aa327ee98

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bf.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterProperties
import Theorems.hex_be.hex_1c.Thm_GlobalTheory_BadShare_LevGroup_isNilpotent_of_isUp
import Theorems.hex_6a.hex_ce.Thm_GlobalTheory_BadShare_LevGroup_mem_one
import Theorems.hex_4c.hex_a5.Thm_GlobalTheory_BadShare_LevGroup_mem_mul
import Theorems.hex_13.hex_27.Thm_GlobalTheory_BadShare_LevGroup_chi_one
import Theorems.hex_7d.hex_a3.Thm_GlobalTheory_BadShare_LevGroup_chi_mul
import Theorems.hex_dc.hex_c8.Thm_GlobalTheory_BadShare_Basic_isNilpotent_of_isUp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.LevGroup
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.LevGroup
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ L : Lev g N, L.Mem 1 ∧ (∀ u v, L.Mem u → L.Mem v → L.Mem (u * v)) ∧ L.chi 1 = 1 ∧ (∀ u v, L.Mem u → L.Mem v → L.chi (u * v) = L.chi u * L.chi v) ∧ ∀ u, L.Mem u → IsNilpotent (u.val - 1) :=
  fun _ _ _ L => ⟨mem_one L, fun _ _ => mem_mul L, chi_one L, fun _ _ => chi_mul L, fun _ hu => isNilpotent_of_isUp hu.1⟩
end GlobalTheory.BadShare.LevGroup
