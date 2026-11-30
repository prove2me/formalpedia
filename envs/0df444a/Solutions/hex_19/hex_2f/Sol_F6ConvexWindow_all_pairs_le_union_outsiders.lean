-- Prove2me | solution 1 for F6ConvexWindow.all_pairs_le_union_outsiders
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T11:11:59.776925+00:00
-- url     : https://prove2.me/submissions/9a052818-8031-4650-8ebc-9ff07316c9f2

import Definitions.hex_70.hex_88.Def_StableMarriageF6_F6ConvexWindowFull
import Definitions.hex_4e.hex_5a.Def_StableMarriageF6_F6ConvexWindowN15
import Theorems.hex_a7.hex_c9.Thm_F6ConvexWindow_mem_tripleFamily
import Theorems.hex_e0.hex_3e.Thm_F6ConvexWindow_card_tripleFamily
import Theorems.hex_10.hex_8a.Thm_F6ConvexWindow_mem_tripleUnion
import Theorems.hex_8f.hex_c3.Thm_F6ConvexWindow_mem_inducedPairs
import Theorems.hex_29.hex_2e.Thm_F6ConvexWindow_pairCount_univ
import Theorems.hex_12.hex_89.Thm_F6ConvexWindow_pairCount_le_choose
import Theorems.hex_c7.hex_47.Thm_F6ConvexWindow_card_crossPairs_le
import Theorems.hex_a5.hex_5b.Thm_F6ConvexWindow_crossPairs_mono
import Theorems.hex_9c.hex_a3.Thm_F6ConvexWindow_pairCount_union_le
import Theorems.hex_7a.hex_c1.Thm_F6ConvexWindow_outsider_neighbors_le_two
import Theorems.hex_cc.hex_2b.Thm_F6ConvexWindow_ChainDecomposition_mem_part
import Theorems.hex_f7.hex_cf.Thm_F6ConvexWindow_mem_Inc
import Theorems.hex_b8.hex_18.Thm_F6ConvexWindow_mem_antichains
import Theorems.hex_72.hex_12.Thm_F6ConvexWindow_mem_ideal
attribute [local simp] F6ConvexWindow.ChainDecomposition.mem_part
attribute [local simp] F6ConvexWindow.mem_Inc
attribute [local simp] F6ConvexWindow.mem_antichains
attribute [local simp] F6ConvexWindow.mem_ideal


attribute [local simp] F6ConvexWindow.mem_tripleFamily
attribute [local simp] F6ConvexWindow.card_tripleFamily
attribute [local simp] F6ConvexWindow.mem_tripleUnion
attribute [local simp] F6ConvexWindow.mem_inducedPairs

set_option autoImplicit true
noncomputable section
open F6ConvexWindow
open Finset
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [PartialOrder V]
namespace F6ConvexWindow
theorem _root_.solution (hw : WidthLE (V := V) 3) (hci : CI2 (V := V))
    (F : Finset (Finset V)) (hf : ∀ T ∈ F, IsTriple T) :
    Ak (V := V) 2 ≤ pairCount (tripleUnion F) +
      2 * (univ \ tripleUnion F).card + (univ \ tripleUnion F).card.choose 2 := by
  classical
  let U := tripleUnion F
  let Q := (univ : Finset V) \ U
  have hcover : Q ∪ U = univ := by
    ext x
    by_cases hx : x ∈ U <;> simp [Q, hx]
  have hb := pairCount_union_le Q U
  rw [hcover, pairCount_univ] at hb
  have hQ := pairCount_le_choose Q
  have hcross := (card_le_card (crossPairs_mono (sdiff_subset : Q \ U ⊆ Q)
    (sdiff_subset : U \ Q ⊆ U))).trans (card_crossPairs_le Q U)
  have hrows := sum_le_sum (s := Q) (fun x hx => outsider_neighbors_le_two hw hci F hf
    (show x ∉ tripleUnion F from (mem_sdiff.mp hx).2))
  have hc : crossCount Q U ≤ 2 * Q.card := by
    simpa [crossCount, U, Nat.mul_comm] using hrows
  change Ak (V := V) 2 ≤ pairCount U + 2 * Q.card + Q.card.choose 2
  omega
end F6ConvexWindow
