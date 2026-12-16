-- Prove2me | Definitions.hex_b1.hex_d5.Def_QSampVerif_CCZTreeAddresses
-- name    : QSampVerif_CCZTreeAddresses
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T15:27:26.6008+00:00
-- url     : https://prove2.me/theorems/b1d50b09-b77b-5780-90f3-370c4ae432cc
-- title:
--   Addresses and public schedule for CCZ distillation
-- statement:
--   For depth $d$, each internal address of the complete 14-ary tree consists of its level $h<d$ and a lexicographic word index $0\le i<14^h$. Child index $j<14$ extends the word to index $14i+j$. The schedule lists all internal addresses in decreasing order of level, with lexicographic order within each level.
--
--   These addresses index distillation blocks and their children in the CCZ distillation analysis of Chung, Cojocaru, Lee and Lin, Section 10.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean#L9-L181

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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

/-- Internal nodes of the public 14-ary tree. The first index is the
distance from the root; the second enumerates all words at that level. -/
abbrev CCZTreeNode (depth : ℕ) := Σ h : Fin depth, Fin (14^h.val)

/-- Append the next child digit to the original public tree address. -/
def CCZTreeNode.childPosition {depth : ℕ} (p : CCZTreeNode depth) : Fin 14 ↪ Fin (14^(p.1.val+1)) where
  toFun i := Fin.cast (pow_succ 14 p.1.val).symm (finProdFinEquiv (p.2,i))
  inj' _ _ e := congrArg Prod.snd (finProdFinEquiv.injective (Fin.cast_injective _ e))

theorem CCZTreeNode.childPosition_val {depth : ℕ} (p : CCZTreeNode depth) (i : Fin 14) :
    (p.childPosition i).val = p.2.val*14 + i.val := by
  change i.val + 14*p.2.val = p.2.val*14 + i.val
  omega

/-- The child's original node when it has an internal distillation block. -/
def CCZTreeNode.childNode {depth : ℕ} (p : CCZTreeNode depth) (i : Fin 14) (h : p.1.val+1 < depth) :
    CCZTreeNode depth := ⟨⟨p.1.val+1,h⟩,p.childPosition i⟩

/-- The child's original source position in the selected leaf bank when
there is no internal block at its level. -/
def CCZTreeNode.childLeaf {depth : ℕ} (p : CCZTreeNode depth) (i : Fin 14) (h : p.1.val+1 = depth) :
    Fin (14^depth) := Fin.cast (congrArg (14^·) h) (p.childPosition i)

theorem CCZTreeNode.childNode_injective {depth : ℕ} (p : CCZTreeNode depth) (h : p.1.val+1 < depth) :
    Function.Injective (fun i => p.childNode i h) := by
  intro i j e
  apply p.childPosition.injective
  apply Fin.ext
  exact congrArg (fun x : CCZTreeNode depth => x.2.val) e

theorem CCZTreeNode.childLeaf_injective {depth : ℕ} (p : CCZTreeNode depth) (h : p.1.val+1 = depth) :
    Function.Injective (fun i => p.childLeaf i h) := fun _ _ e => p.childPosition.injective (Fin.cast_injective _ e)

/-- Every nonroot word is the unique child of its truncated prefix. -/
def cczTreeChildLevel (h : ℕ) : Fin (14^h) × Fin 14 ≃ Fin (14^(h+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 14 h).symm)

theorem cczTreeChildLevel_apply {depth : ℕ} (p : CCZTreeNode depth) (i : Fin 14) :
    cczTreeChildLevel p.1.val (p.2,i) = p.childPosition i := rfl

def cczTreeLevel {depth : ℕ} (h : Fin depth) : List (CCZTreeNode depth) :=
  (List.finRange (14^h.val)).map (fun i => ⟨h,i⟩)

/-- The literal bottom-up public schedule, processing nodes at the
same level in straight lexicographic order. -/
def cczTreeNodeOrder (depth : ℕ) : List (CCZTreeNode depth) :=
  (List.finRange depth).reverse.flatMap cczTreeLevel

theorem cczTreeLevel_mem_height {depth : ℕ} {h : Fin depth} {p : CCZTreeNode depth}
    (hp : p ∈ cczTreeLevel h) : p.1 = h := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rfl

theorem cczTreeNodeOrder_mem {depth : ℕ} (p : CCZTreeNode depth) : p ∈ cczTreeNodeOrder depth := by
  obtain ⟨h,i⟩ := p
  exact List.mem_flatMap.mpr ⟨h,List.mem_reverse.mpr (List.mem_finRange h),
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩





theorem cczTreeNodeOrder_length_sum (depth : ℕ) :
    (cczTreeNodeOrder depth).length = ∑ i : Fin depth, 14^i.val := by
  simp only [cczTreeNodeOrder,List.length_flatMap,cczTreeLevel,List.length_map,List.length_finRange,List.map_reverse,
    List.sum_reverse]
  rw [← List.ofFn_eq_map,List.sum_ofFn]









/-- The unique original public root at positive depth. -/
def cczTreeRoot {depth : ℕ} (h : 0 < depth) : CCZTreeNode depth := ⟨⟨0,h⟩,0⟩

end QSampVerif.TriorthogonalCCZ


