-- Prove2me | Definitions.hex_1f.hex_c9.Def_CVQC_CCZ_2e87b9e8a0
-- name    : CVQC_CCZ_2e87b9e8a0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:11:58.463387+00:00
-- url     : https://prove2.me/theorems/1fc97fe4-1724-59e4-b878-b63b4544226a
-- title:
--   CCZ Forest Frontier
-- statement:
--   - **CCZ Forest Frontier.** The replay processes the same accepted chart for each original root that supplied its initial Four packets.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZForestFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZForestFrontier.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZForestFrontier.lean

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

import Definitions.hex_98.hex_d1.Def_CVQC_CCZ_8a0178ec54
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_d3.hex_ec.Def_CVQC_CCZ_de18758783
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_a5.hex_7e.Def_CVQC_TargetCircuit_2b92a64753
import Definitions.hex_7d.hex_20.Def_CVQC_CCZ_d5a2bc74b8



set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

noncomputable section

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

/-- The replay processes the same accepted chart for each original root
that supplied its initial Four packets. -/
def originalCCZReplayBlock (j : Fin (cczRootJobIndices R.jobs).length) :
    CCZGlobalPreparationLayout v depth ambient (R.rootAt j).before (R.rootAt j).after :=
  B.originalCCZBlock (hJobs.symm.trans (R.rootAt j).jobsEq)

theorem originalCCZReplayBlock_disjoint (hRoster : B.roster = R.roster)
    {j k : Fin (cczRootJobIndices R.jobs).length} (hNe : j ≠ k) :
    Disjoint (Set.range (R.originalCCZReplayBlock B hJobs j).place)
      (Set.range (R.originalCCZReplayBlock B hJobs k).place) := by
  have placement (i : Fin (cczRootJobIndices R.jobs).length) :
      (R.originalCCZReplayBlock B hJobs i).place = (R.rootAt i).layout.place :=
    (R.originalCCZReplayBlock B hJobs i).place_eq_of_roster (R.rootAt i).layout
      ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt i).jobsEq)).trans (hRoster.trans (R.rootAt i).rosterEq.symm))
  rw [placement j,placement k]
  exact R.rootAt_disjoint j k hNe

theorem literalForestNodeEquiv_val (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) :
    (R.literalForestNodeEquiv (j,n)).val = j.val*cczDistillationNodes depth+(cczTreeNodeOrdinal n).val := by
  change (cczTreeNodeOrdinal n).val+cczDistillationNodes depth*j.val = _
  ac_rfl

/-- Nodes already completed in one root at the indicated global
ledger boundary. -/
def originalCCZTreePrefix (k : ℕ) (j : Fin (cczRootJobIndices R.jobs).length) : List (CCZTreeNode depth) :=
  (cczTreeNodeOrder depth).take (k-j.val*cczDistillationNodes depth)

/-- The original pad store at a node boundary. Earlier private controls
are resolved, all later node resources are fresh, and each root carries
the live keys of exactly its own completed child-first prefix. -/
structure OriginalCCZForestFrontier
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (k : ℕ) (s : NativeCCZKeyState v) : Prop where
  valid : s.Valid ambient R.nodes
  usedMembers : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < k →
    cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState n = member j n
  unusedControl : ∀ j n, k ≤ (R.literalForestNodeEquiv (j,n)).val → ∀ i g,
    s.controls[NativeCCZVerifierState.controlIndex (R.literalForestNodeEquiv (j,n)).val i g]? = some []
  freshPads : ∀ j n, k ≤ (R.literalForestNodeEquiv (j,n)).val → ∀ a : CCZNodeAuxPacket,
    let P := R.originalCCZReplayBlock B hJobs j
    P.liveTreePad B.keyDigits s (.inr (n,a)) = P.originalPacketPad (.inr (n,a)) B.keyDigits
  livePads : ∀ j source, source ∈ cczLiveSources (R.originalCCZTreePrefix k j) → ∀ r : Fin 3,
    (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits s (source.packet (member j) r) = keys j source r

theorem originalCCZForestFrontier_initial
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (hLeaf : ∀ j l r, keys j (.inl l) r = (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits) :
    R.OriginalCCZForestFrontier B hJobs member keys 0 (NativeCCZKeyState.initial ambient R.nodes) := by
  refine ⟨NativeCCZKeyState.initial_valid ambient R.nodes,?_,?_,?_,?_⟩
  · intro j n h
    exact (Nat.not_lt_zero _ h).elim
  · intro j n _ i g
    exact originalNode_initialControl ambient R.nodes _ (R.literalForestNodeEquiv (j,n)).isLt i g
  · intro j n _ a
    exact (R.originalCCZReplayBlock B hJobs j).originalTree_initialLivePad B.keyDigits R.nodes _
  · intro j source hLive r
    have hNil : R.originalCCZTreePrefix 0 j = [] := by simp [originalCCZTreePrefix]
    rw [hNil,cczLiveSources_nil] at hLive
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hLive
    change (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits
      (NativeCCZKeyState.initial ambient R.nodes) (.inl (l,r)) = keys j (.inl l) r
    exact ((R.originalCCZReplayBlock B hJobs j).originalTree_initialLivePad B.keyDigits R.nodes _).trans (hLeaf j l r).symm

/-- The current original tree advances by precisely its current node
when the global ledger moves to the next boundary. -/
theorem originalCCZTreePrefix_next {j : Fin (cczRootJobIndices R.jobs).length} (n : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,n)).val
    let done := R.originalCCZTreePrefix k j
    cczTreeNodeOrder depth = done ++ n :: (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal n).val+1) ∧
      R.originalCCZTreePrefix (k+1) j = done ++ [n] := by
  intro k done
  let i := (cczTreeNodeOrdinal n).val
  have hFit : i < (cczTreeNodeOrder depth).length := by
    rw [cczTreeNodeOrder_length]
    exact (cczTreeNodeOrdinal n).isLt
  have hAt : k = j.val*cczDistillationNodes depth+i := R.literalForestNodeEquiv_val j n
  have hBefore : done = (cczTreeNodeOrder depth).take i := by
    change (cczTreeNodeOrder depth).take (k-j.val*cczDistillationNodes depth) = _
    rw [hAt,Nat.add_sub_cancel_left]
  rw [hBefore]
  constructor
  · calc
      cczTreeNodeOrder depth = (cczTreeNodeOrder depth).take i ++ (cczTreeNodeOrder depth).drop i :=
        (List.take_append_drop i _).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hFit,cczTreeNodeOrdinal_at n]
  · unfold originalCCZTreePrefix
    rw [hAt,Nat.add_assoc,Nat.add_sub_cancel_left,List.take_succ_eq_append_getElem hFit,cczTreeNodeOrdinal_at]

/-- Root blocks other than the active one keep their current
completed-node prefixes. -/
theorem originalCCZTreePrefix_other {j q : Fin (cczRootJobIndices R.jobs).length}
    (hNe : q ≠ j) (n : CCZTreeNode depth) :
    let k := (R.literalForestNodeEquiv (j,n)).val
    R.originalCCZTreePrefix (k+1) q = R.originalCCZTreePrefix k q := by
  intro k
  let d := cczDistillationNodes depth
  have hk : k = j.val*d+(cczTreeNodeOrdinal n).val := R.literalForestNodeEquiv_val j n
  have hi : (cczTreeNodeOrdinal n).val < d := (cczTreeNodeOrdinal n).isLt
  change (cczTreeNodeOrder depth).take (k+1-q.val*d) = (cczTreeNodeOrder depth).take (k-q.val*d)
  rcases lt_or_gt_of_ne (fun h : q.val = j.val => hNe (Fin.ext h)) with hEarly | hLate
  · have hEnd : q.val*d+d ≤ j.val*d := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right d hEarly
    have hLen : (cczTreeNodeOrder depth).length = d := by rw [cczTreeNodeOrder_length]; rfl
    rw [List.take_of_length_le (by rw [hLen]; omega),List.take_of_length_le (by rw [hLen]; omega)]
  · have hStart : j.val*d+d ≤ q.val*d := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right d hLate
    rw [Nat.sub_eq_zero_of_le (show k+1 ≤ q.val*d by omega),Nat.sub_eq_zero_of_le (show k ≤ q.val*d by omega)]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


