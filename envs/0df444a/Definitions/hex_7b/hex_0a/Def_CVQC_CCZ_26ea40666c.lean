-- Prove2me | Definitions.hex_7b.hex_0a.Def_CVQC_CCZ_26ea40666c
-- name    : CVQC_CCZ_26ea40666c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:29:18.600511+00:00
-- url     : https://prove2.me/theorems/7b0a9c32-b9ed-5e59-9be8-a65127b9b44d
-- title:
--   CCZ Original Local Boundary
-- statement:
--   - **CCZ Original Local Boundary.** Install the strict original local path at any already admitted Section 10 boundary. The retained controller reads the same original complete transcript.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalLocalBoundary](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalLocalBoundary.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalLocalBoundary.lean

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

import Definitions.hex_fc.hex_ec.Def_CVQC_CCZ_ce819a4c4d
import Definitions.hex_3b.hex_86.Def_CVQC_CCZ_71546fb589



set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

private abbrev Rounds := cczDistillationNodeRounds

/-- Install the strict original local path at any already admitted Section 10
boundary. The retained controller reads the same original complete transcript. -/
theorem stateAt_literalPreparedNodePath {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start cap : ℕ)
    (tr : Transcript) (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (seed : NativeCCZKeyState v) (final : RegisterKeys v 42) :
    let rank := R.literalForestNodeEquiv (j,node)
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let raw := R.acceptedNodeClippedReplies start cap tr j node
    start+(rank.val+1)*Rounds ≤ tr.length →
    R.stateAt split tracks start cap (tr.take (start+rank.val*Rounds)) = some seed →
    ∀ path : P.HonestCCZNodeLiteralPath node member first B.keyDigits
      (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final,
      ∀ k : Fin (Rounds+1), R.stateAt split tracks start cap (tr.take (start+rank.val*Rounds+k.val)) = some (path.state k) := by
  intro rank first P raw hLength hSeed path k
  induction k using Fin.induction with
  | zero =>
    rw [path.start_eq]
    exact hSeed
  | succ k ih =>
    let clock := rank.val*Rounds+k.val
    let r : Fin R.horizon := finProdFinEquiv (rank,k)
    have hr : r.val = clock := by
      change k.val+Rounds*rank.val = _
      unfold clock
      ac_rfl
    have hf : clock < R.horizon := hr ▸ r.isLt
    have hTime : start+clock+1 ≤ tr.length := by
      have hFit := Nat.succ_le_of_lt k.isLt
      rw [Nat.succ_mul] at hLength
      unfold clock
      omega
    have hLocal := (R.literalPreparedNodeRound B hJobs hRoster split tracks j node k (raw k) (path.state k.castSucc) B.keyDigits).1
    change R.advance split tracks r.val (raw k) (path.state k.castSucc) =
      P.roundAdvance split tracks node first R.π R.orders B.keyDigits k (raw k) (path.state k.castSucc) at hLocal
    rw [hr] at hLocal
    have hRaw : ((((tr[start+clock]?).map Prod.snd).getD []).take cap) = raw k := rfl
    have hAt : R.stateAt split tracks start cap (tr.take (start+clock+1)) = some (path.state k.succ) := by
      rw [R.stateAt_literal_next split tracks start cap clock tr hTime hf]
      have hPrev : R.stateAt split tracks start cap (tr.take (start+clock)) = some (path.state k.castSucc) := by
        change R.stateAt split tracks start cap (tr.take (start+(rank.val*Rounds+k.val))) = _
        rw [← Nat.add_assoc]
        exact ih
      rw [hPrev,Option.bind_some,hRaw,hLocal]
      exact path.step k
    rw [show start+rank.val*Rounds+(k.succ).val = start+clock+1 by
      change start+rank.val*Rounds+(k.val+1) = start+(rank.val*Rounds+k.val)+1
      omega]
    exact hAt

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


