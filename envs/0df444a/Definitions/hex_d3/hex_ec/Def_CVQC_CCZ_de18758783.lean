-- Prove2me | Definitions.hex_d3.hex_ec.Def_CVQC_CCZ_de18758783
-- name    : CVQC_CCZ_de18758783
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:05:51.365478+00:00
-- url     : https://prove2.me/theorems/d3ec05b0-0ce1-545c-bffb-4f923b049c9e
-- title:
--   CCZ Literal Forest Table
-- statement:
--   - **CCZ Literal Forest Table.** The original child-first node order identifies each node with its literal row in the verifier's CCZ ledger.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZLiteralForestTable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralForestTable.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralForestTable.lean

/-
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

import Definitions.hex_31.hex_4a.Def_CVQC_CCZ_200aeb7296
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab



set_option autoImplicit false
set_option maxHeartbeats 500000

namespace QSampVerif.TriorthogonalCCZ

open HonestSourceEval

noncomputable section

/-- The original child-first node order identifies each node with its
literal row in the verifier's CCZ ledger. -/
def cczTreeNodeOrdinalEquiv (depth : ℕ) : CCZTreeNode depth ≃ Fin (cczDistillationNodes depth) :=
  Equiv.ofBijective cczTreeNodeOrdinal
    ⟨cczTreeNodeOrdinal_injective depth,cczTreeNodeOrdinal_surjective depth⟩

theorem cczTreeNodeOrder_eq_finRange (depth : ℕ) :
    cczTreeNodeOrder depth = (List.finRange (cczDistillationNodes depth)).map (cczTreeNodeOrdinalEquiv depth).symm := by
  let e := cczTreeNodeOrdinalEquiv depth
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,cczDistillationNodes,cczTreeNodeOrder_length]
  · intro i hLeft hRight
    let j : Fin (cczDistillationNodes depth) := ⟨i,hLeft.trans_eq (cczTreeNodeOrder_length depth)⟩
    have hOrdinal : cczTreeNodeOrdinal (e.symm j) = j := e.apply_symm_apply j
    change (cczTreeNodeOrder depth)[i] = ((List.finRange (cczDistillationNodes depth)).map e.symm)[i]
    rw [List.getElem_map,List.getElem_finRange]
    change (cczTreeNodeOrder depth)[i] = e.symm j
    simpa only [hOrdinal] using cczTreeNodeOrdinal_at (e.symm j)

namespace NativeCCZRun

/-- Reindex the original verifier's CCZ ledger in root-major order. -/
def literalForestNodeEquiv {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :
    Fin (cczRootJobIndices R.jobs).length × CCZTreeNode depth ≃ Fin R.nodes :=
  (Equiv.prodCongr (Equiv.refl _) (cczTreeNodeOrdinalEquiv depth)).trans finProdFinEquiv

@[simp] theorem literalForestNodeEquiv_apply {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (i : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) :
    R.literalForestNodeEquiv (i,node) = finProdFinEquiv (i,cczTreeNodeOrdinal node) := rfl

/-- The original CCZ node ledger orders roots first and each tree in its
published bottom-up node order. -/
def literalForestReportTable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (A : Type*) :
    (Fin R.nodes → A) ≃ (Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → A) :=
  (Equiv.arrowCongr R.literalForestNodeEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ A)

@[simp] theorem literalForestReportTable_apply {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    {A : Type*} (f : Fin R.nodes → A) (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) :
    R.literalForestReportTable A f j node = f (R.literalForestNodeEquiv (j,node)) := rfl

end NativeCCZRun

end

end QSampVerif.TriorthogonalCCZ


