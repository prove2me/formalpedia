-- Prove2me | Definitions.hex_64.hex_16.Def_CVQC_CCZ_904263431f
-- name    : CVQC_CCZ_904263431f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:32:32.242095+00:00
-- url     : https://prove2.me/theorems/6416ed47-99bb-5b12-91a3-16163c920cad
-- title:
--   CCZ Original Node Next Frontier
-- statement:
--   - **CCZ Original Node Next Frontier.** A genuine passing node advances the original live ledger, keeping every other live physical pad and installing exactly its retained key.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalNodeNextFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeNextFrontier.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeNextFrontier.lean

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

import Definitions.hex_cb.hex_ef.Def_CVQC_CCZ_84128f6f88



set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

/-- A genuine passing node advances the original live ledger, keeping
every other live physical pad and installing exactly its retained key. -/
theorem originalNodeAcceptedFrontier_next {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start cap : ℕ)
    (tr : Transcript) (j : Roots R) (node : CCZTreeNode depth)
    (member : Roots R → CCZPublicMembers depth)
    (keys : Roots R → MagicSource depth → RegisterKeys v 3)
    (seed last : NativeCCZKeyState v) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let live := P.liveTreePad B.keyDigits last ∘ node.retainedPacket (member j)
    let newKeys := Function.update keys j (Function.update (keys j) (.inr node) live)
    start+(rank+1)*Rounds ≤ tr.length →
    R.stateAt split tracks start cap (tr.take (start+rank*Rounds)) = some seed →
    R.stateAt split tracks start cap (tr.take (start+(rank+1)*Rounds)) = some last →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    cczStateMembers first last.verifierState node = member j node →
    R.OriginalCCZForestFrontier B hJobs member newKeys (rank+1) last := by
  intro rank first P live newKeys hLength hAt hFinal hFrontier hMember
  have hUnseen : node ∉ R.originalCCZTreePrefix rank j := by
    have hall := cczTreeNodeOrder_nodup depth
    rw [(R.originalCCZTreePrefix_next (j := j) node).1,List.nodup_append] at hall
    exact fun hm => hall.2.2 node hm node (by simp) rfl
  have hState : R.OriginalCCZForestFrontier B hJobs member newKeys rank seed := by
    refine ⟨hFrontier.valid,hFrontier.usedMembers,hFrontier.unusedControl,hFrontier.freshPads,?_⟩
    intro i s hs r
    refine (hFrontier.livePads i s hs r).trans ?_
    by_cases hi : i = j
    · subst i
      have he : s ≠ .inr node := by
        rintro rfl
        exact hUnseen (mem_cczLiveSources.mp hs).1
      simp only [newKeys,Function.update_self,Function.update_of_ne he]
    · simp only [newKeys,Function.update_of_ne hi]
  let count := (rank+1)*Rounds
  have hCount : count ≤ R.horizon := Nat.mul_le_mul_right _ (R.literalForestNodeEquiv (j,node)).isLt
  obtain ⟨trace,_,hLast,hTrace,hStep⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap count tr
    hLength hCount last hFinal
  let st (k : Fin (Rounds+1)) := trace (rank*Rounds+k.val)
  let raw := R.acceptedNodeClippedReplies start cap tr j node
  have hPrev : st 0 = seed := by
    have ht := hTrace (rank*Rounds) (by unfold count; rw [Nat.succ_mul]; omega)
    exact Option.some.inj (ht.symm.trans hAt)
  have hEnd : st 154 = last := by
    change trace (rank*Rounds+Rounds) = last
    rw [← Nat.succ_mul]
    exact hLast
  have hLocal (k : Fin Rounds) : P.roundAdvance split tracks node first R.π R.orders B.keyDigits k
      (raw k) (st k.castSucc) = some (st k.succ) := by
    let clock := rank*Rounds+k.val
    let r : Fin R.horizon := finProdFinEquiv (R.literalForestNodeEquiv (j,node),k)
    have hr : r.val = clock := by
      change k.val+Rounds*rank = _
      unfold clock
      ac_rfl
    have hInner : clock < count := by unfold clock count; rw [Nat.succ_mul]; exact Nat.add_lt_add_left k.isLt _
    have hNative := (R.literalPreparedNodeRound B hJobs hRoster split tracks j node k (raw k) (st k.castSucc) B.keyDigits).1
    change R.advance split tracks r.val (raw k) (st k.castSucc) = _ at hNative
    rw [hr] at hNative
    exact hNative.symm.trans (hStep clock hInner).1
  obtain ⟨hNode,hChild,hFresh,hCells,hEarlier⟩ := R.originalCCZForestFrontier_nodeInputs B hJobs member keys j node seed hFrontier
  obtain ⟨_,_,_,hValid,hPad,hControl,hAway,_⟩ := P.literalNode_recoverOriginal split tracks node (member j) first hNode
    R.π R.orders B.keyDigits raw st (fun i => keys j (node.childSource i))
    (hPrev.symm ▸ hFrontier.valid) (hPrev.symm ▸ hChild) (hPrev.symm ▸ hFresh)
    (hPrev.symm ▸ hCells) (hPrev.symm ▸ hEarlier) (hEnd.symm ▸ hMember) hLocal
  have hRank : rank = first+(cczTreeNodeOrdinal node).val := R.literalForestNodeEquiv_val j node
  apply R.originalCCZForestFrontier_step B hJobs member newKeys hRoster j node seed last hState (hEnd ▸ hValid) hMember
  · intro r
    simp only [newKeys,Function.update_self]
    rfl
  · simpa only [hPrev,hEnd] using hAway
  · simpa only [hPrev,hEnd] using hPad
  · simpa only [hPrev,hEnd,← hRank] using hControl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


