-- Prove2me | solution 1 for QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_ordinal
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-16T15:50:06.396076+00:00
-- url     : https://prove2.me/submissions/1c81f119-1c79-4c86-bd58-f79b316b0a45

/-
Source adapted from https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean.
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_b1.hex_d5.Def_QSampVerif_CCZTreeAddresses
import Theorems.hex_7d.hex_5c.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_nodup

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem solution {depth : ℕ} (node : CCZTreeNode depth) :
    (cczTreeNodeOrder depth).idxOf node =
      (cczTreeNodeOrder depth).length-(cczTreeNodeOrder (node.1.val+1)).length+node.2.val := by
  let k := depth-node.1.val-1
  let heights := (List.finRange depth).reverse
  let before := (heights.take k).flatMap cczTreeLevel
  let after := (heights.drop (k+1)).flatMap cczTreeLevel
  have hk : k < heights.length := by
    have := node.1.isLt
    simp only [heights,List.length_reverse,List.length_finRange,k]
    omega
  have hAt : heights[k] = node.1 := by
    simp only [heights,List.getElem_reverse,List.length_finRange]
    apply Fin.ext
    simp only [List.finRange,List.getElem_ofFn]
    have := node.1.isLt
    dsimp only [k]
    omega
  have hDrop : heights.drop k = node.1 :: heights.drop (k+1) :=
    (List.drop_eq_getElem_cons hk).trans (congrArg (· :: heights.drop (k+1)) hAt)
  have hOrder : cczTreeNodeOrder depth = before ++ (cczTreeLevel node.1 ++ after) := by
    change heights.flatMap cczTreeLevel = _
    nth_rewrite 1 [← List.take_append_drop k heights]
    rw [List.flatMap_append,hDrop,List.flatMap_cons]
  have hSpan : (cczTreeLevel node.1).length = 14^node.1.val := by
    simp only [cczTreeLevel,List.length_map,List.length_finRange]
  have hSuffix : ((heights.drop k).flatMap cczTreeLevel).length =
      (cczTreeNodeOrder (node.1.val+1)).length := by
    have hDepth : depth-k = node.1.val+1 := by have := node.1.isLt; dsimp only [k]; omega
    have hLength (d : ℕ) (u : List (Fin d)) : (u.flatMap cczTreeLevel).length =
        (u.map fun h => 14^h.val).sum := by
      simp only [List.length_flatMap,cczTreeLevel,List.length_map,List.length_finRange]
    rw [hLength]
    unfold cczTreeNodeOrder
    rw [hLength]
    simp only [heights,List.drop_reverse,List.length_finRange,hDepth,List.map_reverse,List.sum_reverse]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp only [List.length_map,List.length_take,List.length_finRange,Nat.min_eq_left (Nat.succ_le_of_lt node.1.isLt)]
    · intro j hj hp
      simp only [List.getElem_map,List.getElem_take,List.finRange,List.getElem_ofFn]
  have hBefore : before.length = (cczTreeNodeOrder depth).length-(cczTreeNodeOrder (node.1.val+1)).length := by
    rw [hDrop,List.flatMap_cons,List.length_append] at hSuffix
    change (cczTreeLevel node.1).length+after.length = _ at hSuffix
    rw [hOrder,List.length_append,List.length_append,← hSuffix]
    omega
  have hPos : before.length+node.2.val < (cczTreeNodeOrder depth).length := by
    rw [hOrder,List.length_append,List.length_append,hSpan]
    have := node.2.isLt
    omega
  have hNode : (cczTreeNodeOrder depth)[before.length+node.2.val] = node := by
    apply (List.getElem_eq_iff _).mpr
    rw [hOrder,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    have hj : node.2.val < (cczTreeLevel node.1).length := node.2.isLt.trans_eq hSpan.symm
    rw [List.getElem?_append_left hj,List.getElem?_eq_getElem hj]
    simp only [cczTreeLevel,List.getElem_map,List.finRange,List.getElem_ofFn,Fin.eta]
  have hOrd := congrArg ((cczTreeNodeOrder depth).idxOf) hNode
  rw [(cczTreeNodeOrder_nodup depth).idxOf_getElem _ hPos] at hOrd
  rw [← hOrd,hBefore]
