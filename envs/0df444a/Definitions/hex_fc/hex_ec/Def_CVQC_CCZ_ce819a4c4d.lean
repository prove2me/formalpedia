-- Prove2me | Definitions.hex_fc.hex_ec.Def_CVQC_CCZ_ce819a4c4d
-- name    : CVQC_CCZ_ce819a4c4d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:23:04.134723+00:00
-- url     : https://prove2.me/theorems/fcec60ec-3a18-5d72-a447-d082ff834f09
-- title:
--   CCZ Accepted Forest
-- statement:
--   - **CCZ Accepted Forest.** The original authenticated reply table at one physical node of the root-major, child-first CCZ schedule.
--   - **CCZ Forest Input Pads.** The auxiliary pads from the authenticated Four chart at the original CCZ root and node addresses.
--   - **CCZ Native Original Ambient Reference Split.** Read the future live packet word and final outside word from the complement of one original node. Zero fill affects only the node's own wire coordinates.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZAcceptedForest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZAcceptedForest.lean), [Lem_QSampVerif_ProtocolCCZForestInputPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZForestInputPads.lean), [Lem_QSampVerif_CCZNativeOriginalAmbientReferenceSplit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAmbientReferenceSplit.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZAcceptedForest.lean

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

import Definitions.hex_c0.hex_75.Def_CVQC_CCZ_14aa5aeb80
import Definitions.hex_fc.hex_f2.Def_CVQC_CCZ_ec10e3a629
import Definitions.hex_bd.hex_27.Def_CVQC_CCZ_325adc7b0a
import Definitions.hex_9d.hex_08.Def_CVQC_CCZ_f2bdc1e53f
import Definitions.hex_1f.hex_c9.Def_CVQC_CCZ_2e87b9e8a0
import Definitions.hex_11.hex_d2.Def_CVQC_TargetCircuit_dfeff27f3d
import Definitions.hex_6e.hex_60.Def_CVQC_CCZ_4ac5ec77d4
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZAcceptedForest


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds

/-- The original authenticated reply table at one physical node of the
root-major, child-first CCZ schedule. -/
noncomputable def acceptedNodeClippedReplies {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (start cap : ℕ) (tr : Transcript) (j : Fin (cczRootJobIndices R.jobs).length)
    (node : CCZTreeNode depth) (k : Fin cvqcPrivate1_Rounds) : Str :=
  (((tr[start+((R.literalForestNodeEquiv (j,node)).val*cvqcPrivate1_Rounds+k.val)]?).map Prod.snd).getD []).take cap

/-- Every accepted original CCZ forest has the strict mathematical
records from the very same clipped verifier replies. Each node uses
its actual children and installs its retained output pad in the
original ledger. -/
theorem acceptedForest_recoverOriginal {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ) (tr : Transcript) (hTime : start+R.horizon ≤ tr.length) (last : NativeCCZKeyState v)
    (hAccept : R.stateAt split tracks start cap (tr.take (start+R.horizon)) = some last) :
    let member (j : Fin (cczRootJobIndices R.jobs).length) : CCZPublicMembers depth :=
      cczStateMembers (j.val*cczDistillationNodes depth) last.verifierState
    ∃ (trace : ℕ → NativeCCZKeyState v)
      (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3),
      trace R.horizon = last ∧
      (∀ k ≤ R.horizon, R.stateAt split tracks start cap (tr.take (start+k)) = some (trace k)) ∧
      (∀ k ≤ R.nodes, R.OriginalCCZForestFrontier B hJobs member keys k (trace (k*cvqcPrivate1_Rounds))) ∧
      (∀ j l r, keys j (.inl l) r = (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits) ∧
      ∀ j node,
        let P := R.originalCCZReplayBlock B hJobs j
        let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
        let order (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
        let raw := originalNodeClippedRecord v (R.acceptedNodeClippedReplies start cap tr j node)
        ∃ (decoded : Fin 14 → UseDecodedRecord) (z : RegisterKeys v 42 × ℂ),
          Nonempty (OriginalNodeLiteralInputs node (member j) split tracks R.π order K (fun i => keys j (node.childSource i))
            raw z.1 z.2 decoded) ∧
          ∀ r : Fin 3, keys j (.inr node) r = z.1 (firstCandidateAddress r) := by
  intro member
  obtain ⟨trace,hInit,hLast,hAt,hStep⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap R.horizon tr
    hTime le_rfl last hAccept
  let rank (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) := R.literalForestNodeEquiv (j,node)
  let first (j : Fin (cczRootJobIndices R.jobs).length) := j.val*cczDistillationNodes depth
  let state (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (k : Fin (cvqcPrivate1_Rounds+1)) :=
    trace ((rank j node).val*cvqcPrivate1_Rounds+k.val)
  let keys (j : Fin (cczRootJobIndices R.jobs).length) (source : MagicSource depth) : RegisterKeys v 3 :=
    let P := R.originalCCZReplayBlock B hJobs j
    match source with
    | .inl l => fun r => P.originalPacketPad (.inl (l,r)) B.keyDigits
    | .inr n => fun r => P.liveTreePad B.keyDigits (state j n 154) (n.retainedPacket (member j) r)
  have hLeaf (j) (l) (r : Fin 3) : keys j (.inl l) r =
    (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits := rfl
  have hEnd (j) (n) : state j n 154 = trace (((rank j n).val+1)*cvqcPrivate1_Rounds) := by
    change trace ((rank j n).val*cvqcPrivate1_Rounds+cvqcPrivate1_Rounds) = _
    rw [Nat.succ_mul]
  have hRank (j) (n) : (rank j n).val = first j+(cczTreeNodeOrdinal n).val := R.literalForestNodeEquiv_val j n
  have hFinished (j) (n) : cczStateMembers (first j) (state j n 154).verifierState n = member j n := by
    let t := ((rank j n).val+1)*cvqcPrivate1_Rounds
    have ht : t ≤ R.horizon := Nat.mul_le_mul_right _ (rank j n).isLt
    funext i g
    have hArrived : cczControlSignalAt (rank j n).val i g < t := by
      rw [cczControlSignalAt,show t = (rank j n).val*cvqcPrivate1_Rounds+cvqcPrivate1_Rounds by dsimp [t]; rw [Nat.succ_mul]]
      apply Nat.add_lt_add_left
      have hi := i.isLt
      have hg := (nativeCCZControlReportIndex g).isLt
      unfold cczMemberSignalRound
      change 1+10*i.val+(nativeCCZControlReportIndex g).val < 154
      omega
    have h := R.stateAt_member_of_final split tracks start cap R.horizon t tr hTime le_rfl ht
      (trace t) last (hAt t ht) hAccept (rank j n).val i g
    rw [if_pos hArrived,hRank j n] at h
    rw [show state j n 154 = trace t from hEnd j n]
    exact h
  let frontier (k : ℕ) := R.OriginalCCZForestFrontier B hJobs member keys k (trace (k*cvqcPrivate1_Rounds))
  let recovered (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) :=
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (n,p)) B.keyDigits
    let order (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
    let raw := originalNodeClippedRecord v (R.acceptedNodeClippedReplies start cap tr j n)
    ∃ (decoded : Fin 14 → UseDecodedRecord) (z : RegisterKeys v 42 × ℂ),
      Nonempty (OriginalNodeLiteralInputs n (member j) split tracks R.π order K (fun i => keys j (n.childSource i))
        raw z.1 z.2 decoded) ∧
      ∀ r : Fin 3, keys j (.inr n) r = z.1 (firstCandidateAddress r)
  have next (j) (n) (hFrontier : frontier (rank j n).val) : frontier ((rank j n).val+1) ∧ recovered j n := by
    let P := R.originalCCZReplayBlock B hJobs j
    let raw := R.acceptedNodeClippedReplies start cap tr j n
    obtain ⟨hBound,hChild,hFresh,hCells,hEarlier⟩ := R.originalCCZForestFrontier_nodeInputs B hJobs member keys j n
      (state j n 0) hFrontier
    have hLocal (k : Fin cvqcPrivate1_Rounds) : P.roundAdvance split tracks n (first j) R.π R.orders B.keyDigits k
        (raw k) (state j n k.castSucc) = some (state j n k.succ) := by
      let clock := (rank j n).val*cvqcPrivate1_Rounds+k.val
      let r : Fin R.horizon := finProdFinEquiv (rank j n,k)
      have hr : r.val = clock := by
        change k.val+cvqcPrivate1_Rounds*(rank j n).val = _
        unfold clock
        ac_rfl
      have hf : clock < R.horizon := hr ▸ r.isLt
      have he := (R.literalPreparedNodeRound B hJobs hRoster split tracks j n k (raw k) (state j n k.castSucc) B.keyDigits).1
      have hActual := (hStep clock hf).1
      change R.advance split tracks r.val (raw k) (state j n k.castSucc) =
        P.roundAdvance split tracks n (first j) R.π R.orders B.keyDigits k (raw k) (state j n k.castSucc) at he
      rw [hr] at he
      change R.advance split tracks clock (raw k) (state j n k.castSucc) = some (trace (clock+1)) at hActual
      exact he.symm.trans hActual
    obtain ⟨_,_,_,hValid,hPad,hControl,hAway,decoded,z,hRecords,hKept⟩ :=
      P.literalNode_recoverOriginal split tracks n (member j) (first j) hBound R.π R.orders B.keyDigits raw (state j n)
        (fun i => keys j (n.childSource i)) hFrontier.valid hChild hFresh hCells hEarlier (hFinished j n) hLocal
    have hRetained : ∀ r : Fin 3, P.liveTreePad B.keyDigits (state j n 154) (n.retainedPacket (member j) r) = keys j (.inr n) r := by
      intro r
      rfl
    have hControl' (a : ℕ) (ha : ∀ i g, a ≠ NativeCCZVerifierState.controlIndex (rank j n).val i g) :
        (state j n 154).controls[a]? = (state j n 0).controls[a]? :=
      hControl a (fun i g => hRank j n ▸ ha i g)
    have hNext := R.originalCCZForestFrontier_step B hJobs member keys hRoster j n (state j n 0) (state j n 154)
      hFrontier hValid (hFinished j n) hRetained hAway hPad hControl'
    rw [hEnd] at hNext
    exact ⟨hNext,decoded,z,hRecords,hKept⟩
  have hAll (k : ℕ) (hk : k ≤ R.nodes) : frontier k := by
    induction k with
    | zero =>
      change R.OriginalCCZForestFrontier B hJobs member keys 0 (trace 0)
      rw [hInit]
      exact R.originalCCZForestFrontier_initial B hJobs member keys hLeaf
    | succ k ih =>
      obtain ⟨⟨j,n⟩,he⟩ := R.literalForestNodeEquiv.surjective ⟨k,hk⟩
      have hr : (rank j n).val = k := congrArg Fin.val he
      exact hr ▸ (next j n (hr.symm ▸ ih (Nat.le_of_succ_le hk))).1
  exact ⟨trace,keys,hLast,hAt,hAll,hLeaf,fun j n => (next j n (hAll _ (rank j n).isLt.le)).2⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZForestInputPads


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

/-- The auxiliary pads from the authenticated Four chart at the
original CCZ root and node addresses. -/
noncomputable def originalCCZForestAux (j : Fin (cczRootJobIndices R.jobs).length)
    (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) : Pad (Positions v) :=
  (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inr (n,a)) B.keyDigits

/-- The private gadget order from the actual CCZ controller's tape. -/
noncomputable def originalCCZForestOrder (j : Fin (cczRootJobIndices R.jobs).length)
    (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) : Bool :=
  R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false

/-- The original prepared leaf keys at each root of the native ledger. -/
noncomputable def originalCCZForestLeaf (j : Fin (cczRootJobIndices R.jobs).length)
    (l : Fin (14^depth)) : RegisterKeys v 3 :=
  fun r => (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms.Complexity HonestSourceEval HNTest.NativeMeasurement

/-- Identifying the chart with the original Four replay fixes its
serialized preparation data, including the original terminal key bytes. -/
theorem matchesFourData_of_eq
    {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (h : B = F.targetAcceptedLayout) :
    B.MatchesFourData bits base sourceRounds π tapes keys := by
  subst B
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end QSampVerif.TargetAcceptedLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalAmbientReferenceSplit


set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7700

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate3_Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

private theorem cvqcPrivate3_packetBit_inj_local : Function.Injective packetBit := by
  intro a b h
  cases a <;> cases b <;> simp [packetBit] at *

theorem originalPlacedBankWord_eq_iff {v roles ambient : ℕ}
    (p : cvqcPrivate3_Placed v roles ambient) (x y : Qubits ambient) :
    (ambientPacketBasis p x).1 = (ambientPacketBasis p y).1 ↔ ∀ j ∈ Set.range p, x j = y j := by
  constructor
  · intro h j hj
    obtain ⟨⟨r,t⟩,rfl⟩ := hj
    let i : Positions v := finProdFinEquiv.symm t
    have e := congrFun (congrFun h r) i
    simp only [ambientPacketBasis_used,finProdFinEquiv.apply_symm_apply,i] at e
    exact cvqcPrivate3_packetBit_inj_local e
  · intro h
    funext r a
    rw [ambientPacketBasis_used,ambientPacketBasis_used,h _ ⟨_,rfl⟩]

private theorem cvqcPrivate3_placedBankCard_union {v n k l ambient : ℕ}
    (p : cvqcPrivate3_Placed v k ambient) (q : cvqcPrivate3_Placed v l ambient) (all : cvqcPrivate3_Placed v n ambient)
    (hApart : Disjoint (Set.range p) (Set.range q)) (hAll : Set.range all = Set.range p ∪ Set.range q) :
    Fintype.card (RegisterBasis v n) = Fintype.card (RegisterBasis v k) * Fintype.card (RegisterBasis v l) := by
  have hSize := Fintype.card_congr ((Equiv.setCongr hAll).trans (Equiv.Set.union hApart))
  simp only [Fintype.card_sum,Fintype.card_range,Fintype.card_prod,Fintype.card_fin,← Nat.add_mul] at hSize
  have hRoles : n = k+l := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3*7^v) hSize
  simp only [RegisterBasis,hRoles,Fintype.card_fun,Fintype.card_fin,pow_add]

/-- Read the future live packet word and final outside word from the
complement of one original node. Zero fill affects only the node's
own wire coordinates. -/
noncomputable def originalCCZOutsideReferenceChart {v n k l ambient : ℕ}
    (p : cvqcPrivate3_Placed v k ambient) (q : cvqcPrivate3_Placed v l ambient) (all : cvqcPrivate3_Placed v n ambient)
    (x : AmbientPacketReference p) : RegisterBasis v l × AmbientPacketReference all :=
  let y := (ambientPacketBasis p).symm (0,x)
  ((ambientPacketBasis q y).1,(ambientPacketBasis all y).2)

theorem originalPlacedBankOutside_fill {v roles ambient : ℕ} (p : cvqcPrivate3_Placed v roles ambient) (x : Qubits ambient)
    (j : Fin ambient) (hj : j ∉ Set.range p) :
    (ambientPacketBasis p).symm (0,(ambientPacketBasis p x).2) j = x j := by
  let B := ambientPacketBasis p
  let y := B.symm (0,(B x).2)
  have h := congrArg Prod.snd (B.apply_symm_apply (0,(B x).2))
  exact congrFun h ⟨j,hj⟩

theorem originalCCZOutsideReferenceChart_at {v n k l ambient : ℕ}
    (p : cvqcPrivate3_Placed v k ambient) (q : cvqcPrivate3_Placed v l ambient) (all : cvqcPrivate3_Placed v n ambient)
    (hApart : Disjoint (Set.range p) (Set.range q))
    (hAll : Set.range all = Set.range p ∪ Set.range q) (x : Qubits ambient) :
    originalCCZOutsideReferenceChart p q all (ambientPacketBasis p x).2 =
      ((ambientPacketBasis q x).1,(ambientPacketBasis all x).2) := by
  apply Prod.ext
  · apply (originalPlacedBankWord_eq_iff q _ x).mpr
    intro j hj
    exact originalPlacedBankOutside_fill p x j (fun h => (Set.disjoint_left.mp hApart) h hj)
  · funext j
    have hMem (h : j.1 ∈ Set.range p) : j.1 ∈ Set.range all :=
      (Set.ext_iff.mp hAll j.1).mpr (Or.inl h)
    exact originalPlacedBankOutside_fill p x j.1 (fun h => j.2 (hMem h))

/-- Tensoring the normalized packet references of two disjoint live
banks gives exactly the normalized reference on their original
physical union, preserving an arbitrary joint outside matrix. -/
theorem originalCCZPlacedLiveReference_split {v n k l ambient : ℕ}
    (p : cvqcPrivate3_Placed v k ambient) (q : cvqcPrivate3_Placed v l ambient) (all : cvqcPrivate3_Placed v n ambient)
    (hApart : Disjoint (Set.range p) (Set.range q))
    (hAll : Set.range all = Set.range p ∪ Set.range q)
    (Ω : Matrix (AmbientPacketReference all) (AmbientPacketReference all) ℂ) :
    let B := ambientPacketBasis p
    let A := ambientPacketBasis all
    let D := originalCCZOutsideReferenceChart p q all
    (liveReference (RegisterBasis v k) ((liveReference (RegisterBasis v l) Ω).submatrix D D)).submatrix B B =
      (liveReference (RegisterBasis v n) Ω).submatrix A A := by
  intro B A D
  have hWords (x : Qubits ambient) : D (B x).2 = ((ambientPacketBasis q x).1,(A x).2) :=
    originalCCZOutsideReferenceChart_at p q all hApart hAll x
  have hAgree (x y : Qubits ambient) : (A x).1 = (A y).1 ↔
      (B x).1 = (B y).1 ∧ (ambientPacketBasis q x).1 = (ambientPacketBasis q y).1 := by
    rw [originalPlacedBankWord_eq_iff,originalPlacedBankWord_eq_iff,originalPlacedBankWord_eq_iff,hAll]
    constructor
    · intro h
      exact ⟨fun j hj => h j (Or.inl hj),fun j hj => h j (Or.inr hj)⟩
    · rintro ⟨hp,hq⟩ j (hj|hj)
      · exact hp j hj
      · exact hq j hj
  ext x y
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hWords,hAgree,cvqcPrivate3_placedBankCard_union p q all hApart hAll,
    Nat.cast_mul,mul_inv_rev]
  by_cases hp : (B x).1 = (B y).1 <;> by_cases hq : (ambientPacketBasis q x).1 = (ambientPacketBasis q y).1 <;>
    simp only [hp,hq,if_true,if_false,true_and,false_and,mul_zero,zero_mul,mul_one]
  ring

end QSampVerif.TriorthogonalCCZ

end


