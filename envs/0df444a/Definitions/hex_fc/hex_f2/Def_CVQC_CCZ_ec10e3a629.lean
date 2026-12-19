-- Prove2me | Definitions.hex_fc.hex_f2.Def_CVQC_CCZ_ec10e3a629
-- name    : CVQC_CCZ_ec10e3a629
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:13:19.876605+00:00
-- url     : https://prove2.me/theorems/fcf27d6e-2ce3-52fd-92fd-1f6d895246ab
-- title:
--   CCZ Forest Node Inputs
-- statement:
--   - **CCZ Forest Node Inputs.** The original state at a literal node boundary provides that node's child inputs, fresh auxiliaries, and earlier control decisions.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZForestNodeInputs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZForestNodeInputs.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZForestNodeInputs.lean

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

import Definitions.hex_1f.hex_c9.Def_CVQC_CCZ_2e87b9e8a0



set_option autoImplicit false
set_option maxHeartbeats 750000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

/-- The original state at a literal node boundary provides that
node's child inputs, fresh auxiliaries, and earlier control decisions. -/
theorem originalCCZForestFrontier_nodeInputs {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (s : NativeCCZKeyState v) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    R.OriginalCCZForestFrontier B hJobs member keys k s →
    first+(cczTreeNodeOrdinal node).val < R.nodes ∧
    (∀ i r, P.liveTreePad B.keyDigits s (node.childPacket (member j) i r) = keys j (node.childSource i) r) ∧
    (∀ a, P.liveTreePad B.keyDigits s (.inr (node,a)) = P.originalPacketPad (.inr (node,a)) B.keyDigits) ∧
    (∀ i g, s.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some []) ∧
    (∀ n, (cczTreeNodeOrdinal n).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first s.verifierState n = member j n) := by
  intro k first P h
  have hRank : k = first+(cczTreeNodeOrdinal node).val := R.literalForestNodeEquiv_val j node
  refine ⟨hRank ▸ (R.literalForestNodeEquiv (j,node)).isLt,?_,h.freshPads j node le_rfl,?_,?_⟩
  · exact P.originalNode_childPads_of_frontier node (member j) B.keyDigits s (keys j)
      (R.originalCCZTreePrefix_next node (j := j)).1 (h.livePads j)
  · rw [← hRank]
    exact h.unusedControl j node le_rfl
  · intro n hn
    apply h.usedMembers
    rw [R.literalForestNodeEquiv_val,hRank]
    exact Nat.add_lt_add_left hn _

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


