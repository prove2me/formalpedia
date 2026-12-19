-- Prove2me | Definitions.hex_89.hex_02.Def_CVQC_CCZ_7adf56ab41
-- name    : CVQC_CCZ_7adf56ab41
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:41:31.061744+00:00
-- url     : https://prove2.me/theorems/8902f6d5-7919-5852-9339-02622a909e73
-- title:
--   CCZ Original Forest Clear Invariant
-- statement:
--   - **CCZ Original Forest Clear Invariant.** The positive clear forest keeps unit mass on every live source. Every live origin whose propagated fault is false supplies exactly the original ideal magic column.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalForestClearInvariant](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestClearInvariant.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestClearInvariant.lean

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

import Definitions.hex_bd.hex_27.Def_CVQC_CCZ_325adc7b0a
import Definitions.hex_68.hex_4c.Def_CVQC_CCZ_e99986e5dd



set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8500

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaves := R.Roots → Fin (14^depth) → Bool
private abbrev Columns := R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ

/-- The positive clear forest keeps unit mass on every live source.
Every live origin whose propagated fault is false supplies exactly
the original ideal magic column. -/
def OriginalCCZForestClearInvariant (leaf : R.Leaves) (past : ℕ) (clear : R.Columns) : Prop :=
  ∀ j a, a ∈ cczLiveSources (R.originalCCZTreePrefix past j) →
    nativePlainMass (clear j a) = 1 ∧
    (Sum.elim (leaf j) (originalCCZPropagatedFault (leaf j)) a = false →
      clear j a = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))

/-- Replacing the consumed children by their normalized original
parent preserves the clean-frontier invariant. A clean parent is
supplied by the checked low branch and a flagged parent is arbitrary. -/
theorem originalCCZForestClearInvariant_next
    (leaf : R.Leaves) (clear : R.Columns) (j : R.Roots) (node : CCZTreeNode depth)
    (parent : RegisterBasis v 3 → ℂ) (hMass : nativePlainMass parent = 1)
    (hIdeal : originalCCZPropagatedFault (leaf j) node = false →
      parent = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) :
    let past := (R.literalForestNodeEquiv (j,node)).val
    R.OriginalCCZForestClearInvariant leaf past clear →
    R.OriginalCCZForestClearInvariant leaf (past+1)
      (Function.update clear j (Function.update (clear j) (.inr node) parent)) := by
  intro past hOld i a ha
  by_cases h : i = j
  · subst i
    obtain ⟨hOrder,hNext⟩ := R.originalCCZTreePrefix_next node (j := j)
    rw [hNext,cczLiveSources_next hOrder] at ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simpa only [Function.update_self,Sum.elim_inr] using And.intro hMass hIdeal
    · have hMem := (Finset.mem_sdiff.mp ha).1
      have hne : a ≠ .inr node := by
        intro he
        subst a
        have hPast := (mem_cczLiveSources.mp hMem).1
        have hPair := List.pairwise_append.mp (hOrder ▸ cczTreeNodeOrder_pairwise)
        exact (hPair.2.2 node hPast node List.mem_cons_self).1 rfl
      simpa only [Function.update_self,Function.update_of_ne hne] using hOld j a hMem
  · rw [R.originalCCZTreePrefix_other h node] at ha
    simpa only [Function.update_of_ne h] using hOld i a ha

theorem originalCCZForestClearInvariant_child
    (leaf : R.Leaves) (clear : R.Columns) (j : R.Roots) (node : CCZTreeNode depth)
    (h : R.OriginalCCZForestClearInvariant leaf (R.literalForestNodeEquiv (j,node)).val clear)
    (i : Fin 14) :
    nativePlainMass (clear j (node.childSource i)) = 1 ∧
    (originalCCZChildFault (leaf j) (originalCCZPropagatedFault (leaf j)) node i = false →
      clear j (node.childSource i) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) := by
  have hOrder := (R.originalCCZTreePrefix_next node (j := j)).1
  exact h j (node.childSource i)
    (cczLiveSources_contains_children hOrder (CCZTreeNode.mem_childSources.mpr ⟨i,rfl⟩))

/-- Once every original CCZ node was processed in ledger order, the
strict original leaf-support bound makes every physically retained
root an ideal authenticated magic triple. -/
theorem originalCCZForestClearInvariant_root
    (leaf : R.Leaves) (clear : R.Columns) (hDepth : 0 < depth)
    (hLeaf : ∀ j, (Finset.univ.filter (fun i => leaf j i = true)).card < 2^depth)
    (h : R.OriginalCCZForestClearInvariant leaf R.nodes clear) (j : R.Roots) :
    clear j (.inr (cczTreeRoot hDepth)) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) := by
  let source : MagicSource depth := .inr (cczTreeRoot hDepth)
  have hLength : (cczTreeNodeOrder depth).length ≤ R.nodes-j.val*cczDistillationNodes depth := by
    have hEnd := Nat.mul_le_mul_right (cczDistillationNodes depth) j.isLt
    rw [Nat.succ_mul] at hEnd
    change j.val*cczDistillationNodes depth+cczDistillationNodes depth ≤ R.nodes at hEnd
    rw [cczTreeNodeOrder_length]
    change cczDistillationNodes depth ≤ _
    omega
  have hSource : source ∈ cczLiveSources (cczTreeNodeOrder depth) := by
    rw [cczLiveSources_root hDepth]
    exact Finset.mem_singleton_self _
  have hLive : source ∈ cczLiveSources (R.originalCCZTreePrefix R.nodes j) := by
    unfold originalCCZTreePrefix
    rwa [List.take_of_length_le hLength]
  apply (h j source hLive).2
  cases he : Sum.elim (leaf j) (originalCCZPropagatedFault (leaf j)) source
  · rfl
  · have hIn : source ∈ originalCCZBadSources (leaf j) (originalCCZPropagatedFault (leaf j)) (cczTreeNodeOrder depth) :=
      Finset.mem_filter.mpr ⟨hSource,he⟩
    rw [originalCCZPropagatedFault_terminal hDepth (leaf j) (hLeaf j)] at hIn
    exact False.elim (Finset.notMem_empty _ hIn)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


