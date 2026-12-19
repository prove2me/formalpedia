-- Prove2me | Definitions.hex_05.hex_d6.Def_CVQC_CCZ_e029e75e6c
-- name    : CVQC_CCZ_e029e75e6c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:13:43.332807+00:00
-- url     : https://prove2.me/theorems/05d6afcb-1b8d-5be2-a06e-a0cf452d8d60
-- title:
--   CCZ Native Original Use Tail Reference Chart
-- statement:
--   - **CCZ Native Original Use Tail Reference Chart.** Rechart the compressed use reference into its original syndrome check and decoder supplies, keeping the other live wires in place.
--   - **CCZ Public Commands.** An ordered disclosed selection fixes every original prepared packet location, regardless of the encrypted terminal key table.
--   - **CCZ Native Original Lower Clear Budget.** Averaging the original carried lower pads separates the complete squared clear coefficient from the true lower ciphertext reference. The remaining coherent state is carried on the actual outside wires.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalUseTailReferenceChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseTailReferenceChart.lean), [Lem_QSampVerif_ProtocolCCZPublicCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZPublicCommands.lean), [Lem_QSampVerif_CCZNativeOriginalLowerClearBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLowerClearBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseTailReferenceChart.lean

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

import Definitions.hex_65.hex_72.Def_CVQC_CCZ_2616d90ab7
import Definitions.hex_d0.hex_1b.Def_CVQC_CCZ_c436a63082
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_af.hex_9e.Def_CVQC_CCZ_045fc34999
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_3d.hex_ad.Def_CVQC_CCZ_8894990383
import Definitions.hex_d4.hex_38.Def_CVQC_CCZ_47baa1a343
import Definitions.hex_b7.hex_45.Def_CVQC_CCZ_fb74ae7957


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalUseTailReferenceChart


set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate1_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate1_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate1_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate1_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate1_Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate1_Fresh (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev cvqcPrivate1_Check (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)

/-- Rechart the compressed use reference into its original syndrome
check and decoder supplies, keeping the other live wires in place. -/
noncomputable def originalNodeLoadedFreshBasis :
    P.cvqcPrivate1_Load node member ≃ (cvqcPrivate1_Check v × cvqcPrivate1_Fresh v) × P.cvqcPrivate1_Passive node member :=
  let S := P.originalNodeLoadedSyndromeSplit node member
  let D := decoderFreshPairBasis v
  let E : P.OriginalNodeSyndromeSpectators node member ≃ cvqcPrivate1_Fresh v × P.cvqcPrivate1_Passive node member :=
    ⟨fun r => (D r.2.1,r.1,r.2.2),fun r => (r.2.1,D.symm r.1,r.2.2),
      fun r => by simp only [Equiv.symm_apply_apply,Prod.eta],
      fun r => by simp only [Equiv.apply_symm_apply,Prod.eta]⟩
  S.trans (((Equiv.refl _).prodCongr E).trans (Equiv.prodAssoc _ _ _).symm)

/-- The two physical stage charts agree on the carried lower reports,
untouched reference qubits and both decoder supply endpoints. -/
theorem originalNodeUseTailReferenceChart_at
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let F := P.originalNodeLoadedFreshBasis node member
    let N := nativeUseLayerSyndromeBankEquiv (Ref := P.cvqcPrivate1_Load node member) v split tr
    let C := ambientPacketBasis (P.syndromePlace node member)
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let L := P.originalDecoderLowerBasis node member
    let A := P.originalNodeParentReferenceEquiv node member split tr
    let D := syndromeRegisterBasis (Report v) (C x).1
    let B := (F (E x).1.2).1
    ((N (E x).1).1,B.1,(N (E x).1).2.1,B.2,(E x).2,(F (E x).1.2).2) =
      (D.1,D.2,(L (J (C x).2).2).1,(J (C x).2).1,(A (L (J (C x).2).2).2).1,
        (A (L (J (C x).2).2).2).2) := by
  intro E F N C J L A D B
  let r := (C x).2
  let y := P.syndromeFiberBase node member r
  have hy : (C y).2 = r := by
    change (C (C.symm (0,r))).2 = r
    rw [C.apply_symm_apply]
  have hData : (N (E x).1).1 = D.1 :=
    P.originalNodeUseTerminalBasis_syndromeData node member split tr x
  have hCheck : B.1 = D.2 := by
    apply Prod.ext
    · funext j k
      exact P.originalNodeUseTerminalBasis_checkX node member split tr x j k
    · funext j k
      exact P.originalNodeUseTerminalBasis_checkZ node member split tr x j k
  have hLower : (N (E x).1).2.1 = (L (J r).2).1 := by
    exact (P.originalNodeCompressedSyndromeBasis_lower node member split tr x).trans
      (P.originalDecoderLowerBasis_syndrome node member 0 r).symm
  have hLoaded := P.originalNodeLoadedSpectators_syndromeFiber node member split tr x
  dsimp only at hLoaded
  have hFresh : B.2 = (J r).1 := by
    change decoderFreshPairBasis v (P.originalNodeLoadedSpectators node member (E x).1.2).2.1 = _
    rw [hLoaded]
    apply Prod.ext
    · funext g p
      change ((E y).1).2.2.1 (.inr (.inr (g,0))) p = (J r).1.1 g p
      rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
      let j := P.originalDecoderFirstFreshPlace node member (g,finProdFinEquiv p)
      have hu : (J r).1.1 g p = packetBit (r j) := relativePacketBasis_placed _ _ _ _
      rw [hu,← hy,ambientPacketBasis_unused]
      rfl
    · funext g p
      change ((E y).1).2.2.1 (.inr (.inr (g,1))) p = (J r).1.2 g p
      rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
      let j := P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv p)
      have hu : (J r).1.2 g p = packetBit (r j.val) := relativePacketBasis_placed _ _ _ _
      rw [hu,← hy,ambientPacketBasis_unused]
      rfl
  have hA := P.originalNodeParentReferenceEquiv_at node member split tr r
  dsimp only at hA
  have hRaw : (E x).2 = (A (L (J r).2).2).1 :=
    (P.originalNodeUseTerminalBasis_rawFiber node member split tr x).trans (congrArg Prod.fst hA).symm
  have hPassive : (F (E x).1.2).2 = (A (L (J r).2).2).2 := by
    have hh := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
    dsimp only at hh
    change ((P.originalNodeLoadedSpectators node member (E x).1.2).1,
      (P.originalNodeLoadedSpectators node member (E x).1.2).2.2) = _
    rw [hLoaded]
    exact hh.trans (congrArg Prod.snd hA).symm
  exact Prod.ext hData (Prod.ext hCheck (Prod.ext hLower (Prod.ext hFresh (Prod.ext hRaw hPassive))))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZPublicCommands


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open TriorthogonalCCZ Distillation TrapCode CCZInjection
open scoped Classical

/-- An ordered disclosed selection fixes every original prepared
packet location, regardless of the encrypted terminal key table. -/
theorem preparationRosterWirePlacement_eq_of_publicSelection
    (v depth base ambient : ℕ) (jobs : List PreparationTreeKind)
    (bits₁ rounds₁ bits₂ rounds₂ : ℕ) (π₁ π₂ : Equiv.Perm (Fin (3*7^v)))
    (tapes₁ keys₁ tapes₂ keys₂ : List Str)
    (hLen₁ : jobs.length = tapes₁.length) (hLen₂ : jobs.length = tapes₂.length)
    (hData₁ : base+mbqcPlanVertices (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁) ≤ ambient)
    (hData₂ : base+mbqcPlanVertices (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂) ≤ ambient)
    (hKeys₁ : ((mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₁.length)
    (hKeys₂ : ((mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₂.length)
    (hSelected : ∀ j : Fin jobs.length, ((preparationRosterRevealRows v depth bits₁ π₁ jobs tapes₁).getD j.val ([],[])).2 =
      ((preparationRosterRevealRows v depth bits₂ π₂ jobs tapes₂).getD j.val ([],[])).2) :
    preparationRosterWirePlacement v depth bits₁ base ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ =
      preparationRosterWirePlacement v depth bits₂ base ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ := by
  ext ⟨j,l,row⟩
  let L := preparationRosterLeafPlacement v depth bits₁ base ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ j
  let R := preparationRosterLeafPlacement v depth bits₂ base ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ j
  have hL : L.selected.length = jobs[j].realCopies depth :=
    preparationRosterLeafPlacement_count v depth bits₁ base ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ j
  have hR : R.selected.length = jobs[j].realCopies depth :=
    preparationRosterLeafPlacement_count v depth bits₂ base ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ j
  let ll := Fin.cast hL.symm l
  let rr := Fin.cast hR.symm l
  change (L.wire ll row).val = (R.wire rr row).val
  have hFirst : L.first = R.first :=
    (preparationRevealCopyOffset_eq v depth bits₁ π₁ jobs tapes₁ hLen₁ j).trans
      (preparationRevealCopyOffset_eq v depth bits₂ π₂ jobs tapes₂ hLen₂ j).symm
  have hGeometry := (preparationRosterPlans_geometry v depth bits₁ π₁ jobs tapes₁ hLen₁).trans
    (preparationRosterPlans_geometry v depth bits₂ π₂ jobs tapes₂ hLen₂).symm
  have hLeaf : L.selected[ll] = R.selected[rr] := by
    have h : L.selected = R.selected := hSelected j
    have hw := congrArg (fun s : List ℕ => s.getD l.val 0) h
    have hll : l.val < L.selected.length := ll.isLt
    have hrr : l.val < R.selected.length := rr.isLt
    rw [List.getD_eq_getElem _ _ hll,List.getD_eq_getElem _ _ hrr] at hw
    exact hw
  rw [L.wire_publicValue,R.wire_publicValue,hFirst,hLeaf]
  unfold mbqcPlanVertices
  simp only [List.map_take,hGeometry]

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

/-- The same original job decomposition and disclosed selections give
one physical layout across all private CCZ keys and permutations. -/
theorem place_eq_of_publicSelection {v depth ambient : ℕ} {before after otherBefore otherAfter : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient otherBefore otherAfter)
    (hJobs : cczGlobalJobs depth before after = cczGlobalJobs depth otherBefore otherAfter)
    (hPosition : before.length = otherBefore.length) (hBase : P.base = Q.base)
    (hSelected : ∀ j : Fin (cczGlobalJobs depth before after).length,
      (P.reveals.getD j.val ([],[])).2 = (Q.reveals.getD j.val ([],[])).2) : P.place = Q.place := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJobs hPosition
  have hWire (B : ℕ) (hP : B = P.base) (hQ : B = Q.base) : P.place = Q.place := by
    unfold CCZGlobalPreparationLayout.place
    let J := cczGlobalJobs depth before after
    let first : CCZTreePacket depth × Fin (3*7^v) ↪ PreparedRosterAddress v depth J :=
      ⟨cczTreePreparedAddress v depth before after,cczTreePreparedAddress_injective v depth before after⟩
    have h := preparationRosterWirePlacement_eq_of_publicSelection v depth B ambient J
      P.bits P.sourceRounds Q.bits Q.sourceRounds P.π Q.π P.tapes P.keys Q.tapes Q.keys
      P.tapes_length Q.tapes_length (hP.symm ▸ P.dataFits) (hQ.symm ▸ Q.dataFits) P.keysFit Q.keysFit hSelected
    have hLeft : preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π J P.tapes P.keys
        P.tapes_length P.dataFits P.keysFit =
        preparationRosterWirePlacement v depth P.bits B ambient P.sourceRounds P.π J P.tapes P.keys
          P.tapes_length (hP.symm ▸ P.dataFits) P.keysFit := by cases hP; rfl
    have hRight : preparationRosterWirePlacement v depth Q.bits Q.base ambient Q.sourceRounds Q.π J Q.tapes Q.keys
        Q.tapes_length Q.dataFits Q.keysFit =
        preparationRosterWirePlacement v depth Q.bits B ambient Q.sourceRounds Q.π J Q.tapes Q.keys
          Q.tapes_length (hQ.symm ▸ Q.dataFits) Q.keysFit := by cases hQ; rfl
    exact congrArg first.trans (hLeft.trans (h.trans hRight.symm))
  exact hWire P.base rfl hBase

theorem roundEval_eq_of_publicSelection {v depth ambient : ℕ}
    {before after otherBefore otherAfter : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient otherBefore otherAfter)
    (hJobs : cczGlobalJobs depth before after = cczGlobalJobs depth otherBefore otherAfter)
    (hPosition : before.length = otherBefore.length) (hBase : P.base = Q.base)
    (hSelected : ∀ j : Fin (cczGlobalJobs depth before after).length,
      (P.reveals.getD j.val ([],[])).2 = (Q.reveals.getD j.val ([],[])).2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) :
    P.roundEval split tracks node member k = Q.roundEval split tracks node member k := by
  have hPlaces := P.place_eq_of_publicSelection Q hJobs hPosition hBase hSelected
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJobs hPosition
  exact P.roundEval_eq_of_place Q hPlaces split tracks node member k

end TriorthogonalCCZ.CCZGlobalPreparationLayout

/-- For any fixed decoded history of the original CCZ tree, replacing
its private pair orders with the physically selected members is a
coordinatewise permutation. The original order average can therefore
keep the selected physical commands fixed inside the decoded sum. -/
def cczOriginalControlOrdersEquiv {depth : ℕ}
    (decoded : CCZTreeNode depth → Fin 14 → UseDecodedRecord) :
    Equiv.Perm (CCZPublicMembers depth) where
  toFun o n i := orderedNativeUseMembers (useDecodedBit (decoded n i).2.2) (o n i)
  invFun o n i := orderedNativeUseMembers (useDecodedBit (decoded n i).2.2) (o n i)
  left_inv o := by
    funext n i g
    change xor (useDecodedBit (decoded n i).2.2 g)
      (xor (useDecodedBit (decoded n i).2.2 g) (o n i g)) = o n i g
    cases useDecodedBit (decoded n i).2.2 g <;> cases o n i g <;> rfl
  right_inv o := by
    funext n i g
    change xor (useDecodedBit (decoded n i).2.2 g)
      (xor (useDecodedBit (decoded n i).2.2 g) (o n i g)) = o n i g
    cases useDecodedBit (decoded n i).2.2 g <;> cases o n i g <;> rfl

theorem cczOriginalControlOrdersEquiv_selected {depth : ℕ}
    (decoded : CCZTreeNode depth → Fin 14 → UseDecodedRecord) (selected : CCZPublicMembers depth)
    (node : CCZTreeNode depth) (i : Fin 14) :
    orderedNativeUseMembers (useDecodedBit (decoded node i).2.2)
      ((cczOriginalControlOrdersEquiv decoded).symm selected node i) = selected node i :=
  congrFun (congrFun ((cczOriginalControlOrdersEquiv decoded).apply_symm_apply selected) node) i

namespace TriorthogonalCCZ.NativeCCZRun

/-- Across private CCZ preparations with the same disclosed placements
and the same arrived member choices, all five classes of original
encoder, use, syndrome and decoder instructions coincide exactly. -/
theorem command_eq_of_publicSelection {v depth ambient : ℕ} (R S : NativeCCZRun v depth ambient)
    (hJobs : R.jobs = S.jobs)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j gates reports : ℕ) (hR : j < R.horizon) (hS : j < S.horizon) (s t : NativeCCZKeyState v) :
    let a := cczDistillationRoundAddress depth j
    let A := R.rootAt ⟨a.1,(R.address_bounds j hR).1⟩
    let B := S.rootAt ⟨a.1,(S.address_bounds j hS).1⟩
    A.layout.base = B.layout.base →
    (∀ k : Fin R.jobs.length, (A.layout.reveals.getD k.val ([],[])).2 = (B.layout.reveals.getD k.val ([],[])).2) →
    cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) s.verifierState =
      cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState →
    R.command split tracks j gates reports hR s = S.command split tracks j gates reports hS t := by
  intro a A B hBase hSelected hMember
  have hLists := A.jobsEq.symm.trans (hJobs.trans B.jobsEq)
  have hAt : A.before.length = B.before.length := by
    rw [A.prefixLength,B.prefixLength]
    exact Option.some.inj ((List.getElem?_eq_getElem (R.address_bounds j hR).1).symm.trans
      ((congrArg (fun jobs => (cczRootJobIndices jobs)[a.1]?) hJobs).trans
        (List.getElem?_eq_getElem (S.address_bounds j hS).1)))
  have hNode : R.nodeAt j hR = S.nodeAt j hS := rfl
  have hLocal : R.localRound j hR = S.localRound j hS := rfl
  let member := cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) s.verifierState
  let E := A.layout.roundEval split tracks (R.nodeAt j hR) member (R.localRound j hR)
  let F := B.layout.roundEval split tracks (S.nodeAt j hS)
    (cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState) (S.localRound j hS)
  have hEF : E = F := by
    change A.layout.roundEval split tracks (R.nodeAt j hR) member (R.localRound j hR) =
      B.layout.roundEval split tracks (S.nodeAt j hS)
        (cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState) (S.localRound j hS)
    rw [← hNode,← hLocal,← hMember]
    exact A.layout.roundEval_eq_of_publicSelection B.layout hLists hAt hBase
      (fun k => hSelected (Fin.cast (congrArg List.length A.jobsEq).symm k)) split tracks _ _ _
  change NativeProgramEncoding.evalProgram ambient gates reports E _ =
    NativeProgramEncoding.evalProgram ambient gates reports F _
  have hEncode {U W : EvalCircuit} (he : U = W) (hU : U.N ≤ ambient) (hW : W.N ≤ ambient) :
      NativeProgramEncoding.evalProgram ambient gates reports U hU =
        NativeProgramEncoding.evalProgram ambient gates reports W hW := by
    subst W
    rfl
  exact hEncode hEF _ _

end TriorthogonalCCZ.NativeCCZRun

/-- On two admitted original CCZ prefixes, the actual clipped
announcement is identical once their disclosed geometry and arrived
member choices agree. The retained decoded key states may differ. -/
theorem protocolCCZLiteralNext_eq_of_publicSelection {v depth ambient : ℕ}
    (R S : NativeCCZRun v depth ambient) (hJobs : R.jobs = S.jobs)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x leftTape rightTape : Str) (left right : Transcript)
    (start j gates reports : ℕ) (hR : j < R.horizon) (hS : j < S.horizon)
    (s t : NativeCCZKeyState v) :
    let cap := V.msgBound x
    let a := cczDistillationRoundAddress depth j
    let A := R.rootAt ⟨a.1,(R.address_bounds j hR).1⟩
    let B := S.rootAt ⟨a.1,(S.address_bounds j hS).1⟩
    A.layout.base = B.layout.base →
    (∀ k : Fin R.jobs.length, (A.layout.reveals.getD k.val ([],[])).2 = (B.layout.reveals.getD k.val ([],[])).2) →
    cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) s.verifierState =
      cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState →
    left.length = start+j → right.length = start+j →
    R.stateAt split tracks start cap left = some s → S.stateAt split tracks start cap right = some t →
    (∀ h : left.length-start < R.horizon, V.next (V.view x leftTape left) =
      ((R.stateAt split tracks start cap left).map (R.command split tracks (left.length-start) gates reports h)).getD []) →
    (∀ h : right.length-start < S.horizon, V.next (V.view x rightTape right) =
      ((S.stateAt split tracks start cap right).map (S.command split tracks (right.length-start) gates reports h)).getD []) →
    (V.next (V.view x leftTape left)).take cap = (V.next (V.view x rightTape right)).take cap := by
  intro cap a A B hBase hSelect hMember hLeft hRight hStateR hStateS hRouteR hRouteS
  have eL : left.length-start = j := hLeft ▸ Nat.add_sub_cancel_left start j
  have eR : right.length-start = j := hRight ▸ Nat.add_sub_cancel_left start j
  have hSendR := hRouteR (eL.symm ▸ hR)
  have hSendS := hRouteS (eR.symm ▸ hS)
  rw [hStateR,Option.map_some,Option.getD_some] at hSendR
  rw [hStateS,Option.map_some,Option.getD_some] at hSendS
  have hAt (T : NativeCCZRun v depth ambient) (u : NativeCCZKeyState v) {i k : ℕ}
      (hi : i < T.horizon) (hk : k < T.horizon) (e : i = k) :
      T.command split tracks i gates reports hi u = T.command split tracks k gates reports hk u := by
    cases e
    rfl
  exact congrArg (List.take cap) (hSendR.trans ((hAt R s _ hR eL).trans
    ((R.command_eq_of_publicSelection S hJobs split tracks j gates reports hR hS s t hBase hSelect hMember).trans
      ((hAt S t _ hS eR).symm.trans hSendS.symm))))


end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalLowerClearBudget


set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate3_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate3_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate3_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev cvqcPrivate3_Bank (v : ℕ) := OriginalDecoderRetainedPacket → Report v

/-- Averaging the original carried lower pads separates the complete
squared clear coefficient from the true lower ciphertext reference.
The remaining coherent state is carried on the actual outside wires. -/
theorem originalDecoderExternalLowerAmplitude_average
    (π : Equiv.Perm (Positions v)) (f : SyndromeRetiredBank v → ℂ) (η : P.cvqcPrivate3_Rest node member → ℂ) :
    let E := P.originalDecoderLowerBasis node member
    let U (l : cvqcPrivate3_Lower v) := P.originalDecoderExternalLowerPad node member π l
    let ξ (a : P.cvqcPrivate3_Ext node member) := f (E a).1 * η (E a).2
    (Fintype.card (cvqcPrivate3_Lower v) : ℂ)⁻¹ •
      ∑ l : cvqcPrivate3_Lower v, U l * amplitudeDensity ξ * (U l)ᴴ =
      ((nativePlainMass f : ℝ) : ℂ) • (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix E E := by
  intro E U ξ
  let ρ := amplitudeDensity ξ
  have h := packetBankPadMatrix_indexed_average_on π E (originalUseRetiredKeyEquiv v) ρ
  dsimp only at h
  have hρ : ρ.submatrix E.symm E.symm = amplitudeDensity (fun a : SyndromeRetiredBank v × P.cvqcPrivate3_Rest node member =>
      f a.1 * η a.2) := by
    ext x y
    simp only [ρ,ξ,amplitudeDensity,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,Equiv.apply_symm_apply]
  rw [hρ,traceExtracted_tensorAmplitude] at h
  refine h.trans ?_
  ext x y
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem cvqcPrivate3_retainedLiveReference_external {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (ρ : Matrix R R ℂ) :
    (liveReference B ρ).submatrix (e.prodCongr (Equiv.refl R)) (e.prodCongr (Equiv.refl R)) =
      liveReference A ρ := by
  ext x y
  simp only [liveReference,Fintype.card_congr e,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Matrix.smul_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_eq_iff_eq]

private abbrev cvqcPrivate3_Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate3_Fresh (v : ℕ) := RegisterBasis v 11

private theorem cvqcPrivate3_retainedReport_liveReference {v : ℕ} {R : Type*}
    (ρ : Matrix R R ℂ) :
    let E := originalDecoderRetainedReportEquiv v R
    (liveReference (cvqcPrivate3_Bank v) ρ).submatrix E E = liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) ρ) := by
  intro E
  let e : cvqcPrivate3_Old v × cvqcPrivate3_Fresh v ≃ cvqcPrivate3_Bank v := (Equiv.sumArrowEquivProdArrow _ _ _).symm
  let A := (Equiv.prodAssoc (cvqcPrivate3_Old v) (cvqcPrivate3_Fresh v) R).symm
  have h := cvqcPrivate3_retainedLiveReference_external e ρ
  change (liveReference (cvqcPrivate3_Bank v) ρ).submatrix (A.trans (e.prodCongr (Equiv.refl R)))
    (A.trans (e.prodCongr (Equiv.refl R))) = _
  rw [← show ((liveReference (cvqcPrivate3_Bank v) ρ).submatrix (e.prodCongr (Equiv.refl R))
    (e.prodCongr (Equiv.refl R))).submatrix A A =
    (liveReference (cvqcPrivate3_Bank v) ρ).submatrix (A.trans (e.prodCongr (Equiv.refl R)))
      (A.trans (e.prodCongr (Equiv.refl R))) from rfl,h]
  ext x y
  simp only [liveReference,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,A,Equiv.prodAssoc_symm_apply,Prod.mk.injEq,smul_eq_mul]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2.1 = y.2.1 <;>
    simp only [h₁,h₂,true_and,false_and,if_true,if_false,mul_one,mul_zero,zero_mul]
  ring

private theorem cvqcPrivate3_decoderLiveReference_conjugateExternal {A R : Type*} [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R] (U ρ : Matrix R R ℂ) :
    let V := (1 : Matrix A A ℂ) ⊗ₖ U
    V * liveReference A ρ * Vᴴ = liveReference A (U*ρ*Uᴴ) := by
  intro V
  unfold V liveReference
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem cvqcPrivate3_decoderNestedRef_refMass {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B] (U ρ : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    refMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) ρ)) (originalDecoderWithExternalReference G U) =
      refMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) (U*ρ*Uᴴ))) G := by
  let V := (1 : Matrix (cvqcPrivate3_Fresh v) (cvqcPrivate3_Fresh v) ℂ) ⊗ₖ U
  let W := (1 : Matrix (cvqcPrivate3_Old v) (cvqcPrivate3_Old v) ℂ) ⊗ₖ V
  have hW : W * liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) ρ) * Wᴴ =
      liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) (U*ρ*Uᴴ)) :=
    (cvqcPrivate3_decoderLiveReference_conjugateExternal V (liveReference (cvqcPrivate3_Fresh v) ρ)).trans
      (congrArg (liveReference (cvqcPrivate3_Old v)) (cvqcPrivate3_decoderLiveReference_conjugateExternal U ρ))
  change refMass _ (G*W) = _
  unfold refMass
  rw [← hW,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem cvqcPrivate3_decoderNestedRef_sum {v : ℕ} {R B I : Type*}
    [DecidableEq R] [Fintype R] [Fintype B] [Fintype I] (r : ℝ)
    (ρ : I → Matrix R R ℂ) (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    r * (∑ i, refMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) (ρ i))) G) =
      refMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) ((r : ℂ) • ∑ i, ρ i))) G := by
  rw [← refMass_sum,← refMass_realScale]
  apply congrArg (fun X => refMass X G)
  ext x y
  simp only [liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Reference mass on the decoder's paired physical packet coordinates. -/
noncomputable def originalDecoderReferenceMass {v : ℕ} {R B : Type*}
    [Fintype R] [Fintype B]
    (ρ : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) : ℝ :=
  refMass ρ G

/-- The uniform original lower key and the uniform retained Bell keys
charge the same original joint reference as the full adaptive tail.
The squared continuous clear lower factors enter only as one scalar. -/
theorem originalDecoderLowerRetained_referenceMass {B : Type*} [Fintype B]
    (π : Equiv.Perm (Positions v)) (f : SyndromeRetiredBank v → ℂ) (η : P.cvqcPrivate3_Rest node member → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v (P.cvqcPrivate3_Ext node member)) ℂ) :
    let E := originalDecoderRetainedReportEquiv v (P.cvqcPrivate3_Ext node member)
    let L := P.originalDecoderLowerBasis node member
    let U (l : cvqcPrivate3_Lower v) := P.originalDecoderExternalLowerPad node member π l
    let ξ (a : P.cvqcPrivate3_Ext node member) := f (L a).1 * η (L a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix L L
    (Fintype.card (cvqcPrivate3_Lower v) : ℝ)⁻¹ *
      ∑ l : cvqcPrivate3_Lower v, originalDecoderReferenceMass ((liveReference (cvqcPrivate3_Bank v) (amplitudeDensity ξ)).submatrix E E)
        (originalDecoderWithExternalReference G (U l)) =
      nativePlainMass f * originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω)) G := by
  intro E L U ξ Ω
  let c := (Fintype.card (cvqcPrivate3_Lower v) : ℝ)⁻¹
  let ρ := amplitudeDensity ξ
  have hRef : (liveReference (cvqcPrivate3_Bank v) ρ).submatrix E E = liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) ρ) :=
    cvqcPrivate3_retainedReport_liveReference ρ
  have hLower : (c : ℂ) • (∑ l : cvqcPrivate3_Lower v, U l * ρ * (U l)ᴴ) = ((nativePlainMass f : ℝ) : ℂ) • Ω := by
    simpa only [c,Complex.ofReal_inv,Complex.ofReal_natCast] using
      P.originalDecoderExternalLowerAmplitude_average node member π f η
  change c * (∑ l : cvqcPrivate3_Lower v, originalDecoderReferenceMass ((liveReference (cvqcPrivate3_Bank v) ρ).submatrix E E)
    (originalDecoderWithExternalReference G (U l))) = _
  rw [hRef]
  have hPoint (l : cvqcPrivate3_Lower v) : originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) ρ))
      (originalDecoderWithExternalReference G (U l)) =
      originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) (U l * ρ * (U l)ᴴ))) G :=
    cvqcPrivate3_decoderNestedRef_refMass (R := P.cvqcPrivate3_Ext node member) (U l) ρ G
  rw [show (∑ l : cvqcPrivate3_Lower v, originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) ρ))
      (originalDecoderWithExternalReference G (U l))) =
      ∑ l : cvqcPrivate3_Lower v, originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) (U l * ρ * (U l)ᴴ))) G
    from Finset.sum_congr rfl (fun l _ => hPoint l)]
  unfold originalDecoderReferenceMass
  rw [cvqcPrivate3_decoderNestedRef_sum]
  rw [hLower]
  simp only [← refMass_realScale,liveReference,Matrix.kronecker_smul]

private abbrev cvqcPrivate3_UseTape (v : ℕ) := ∀ k : Fin (14*10),
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The accepted original decoder trace for a prescribed retained key. -/
noncomputable def originalDecoderRetainedTrace {v n : ℕ} {R : Type} {B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (o : OriginalDecoderOutsidePads v) : ℝ :=
  let W := G * originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
  (originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape d)
    φ W).trace.re

private theorem cvqcPrivate3_originalDecoderLowerRetained_sum_le {B : Type*} [Fintype B]
    (π : Equiv.Perm (Positions v)) (f : SyndromeRetiredBank v → ℂ) (η : P.cvqcPrivate3_Rest node member → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v (P.cvqcPrivate3_Ext node member)) ℂ)
    (r : cvqcPrivate3_Lower v → OriginalDecoderOutsidePads v → ℝ) (test : Prop) [Decidable test]
    (hPoint : ∀ l : cvqcPrivate3_Lower v,
      let E := originalDecoderRetainedReportEquiv v (P.cvqcPrivate3_Ext node member)
      let L := P.originalDecoderLowerBasis node member
      let U := P.originalDecoderExternalLowerPad node member π l
      let ξ (a : P.cvqcPrivate3_Ext node member) := f (L a).1 * η (L a).2
      let C := (liveReference (cvqcPrivate3_Bank v) (amplitudeDensity ξ)).submatrix E E
      (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ * (∑ o, r l o) ≤
        if test then originalDecoderReferenceMass C (originalDecoderWithExternalReference G U) else 0) :
    let L := P.originalDecoderLowerBasis node member
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix L L
    (Fintype.card (cvqcPrivate3_Lower v) : ℝ)⁻¹ *
      ∑ l : cvqcPrivate3_Lower v, (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
        ∑ o : OriginalDecoderOutsidePads v, r l o ≤
      if test then nativePlainMass f * originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω)) G
      else 0 := by
  intro L Ω
  let U (l : cvqcPrivate3_Lower v) := P.originalDecoderExternalLowerPad node member π l
  let ξ (a : P.cvqcPrivate3_Ext node member) := f (L a).1 * η (L a).2
  let E := originalDecoderRetainedReportEquiv v (P.cvqcPrivate3_Ext node member)
  let C := (liveReference (cvqcPrivate3_Bank v) (amplitudeDensity ξ)).submatrix E E
  let c := (Fintype.card (cvqcPrivate3_Lower v) : ℝ)⁻¹
  let a := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  change c * (∑ l : cvqcPrivate3_Lower v, a * ∑ o, r l o) ≤ if test then _ else 0
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  by_cases h : test
  · rw [if_pos h]
    have hSum : (∑ l : cvqcPrivate3_Lower v, a * ∑ o, r l o) ≤
        ∑ l : cvqcPrivate3_Lower v, originalDecoderReferenceMass C (originalDecoderWithExternalReference G (U l)) :=
      Finset.sum_le_sum fun l _ => by simpa only [if_pos h] using hPoint l
    have he := P.originalDecoderLowerRetained_referenceMass node member π f η G
    exact (mul_le_mul_of_nonneg_left hSum hc).trans_eq he
  · rw [if_neg h,← mul_zero c]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [← Finset.sum_const_zero]
    exact Finset.sum_le_sum fun l _ => by simpa only [if_neg h] using hPoint l

/-- Both independent original key averages at a reconstructed Bell cut
give a trap-filtered charge to the precisely normalized surviving
ciphertext reference, including every arbitrary coherent outside wire. -/
theorem originalDecoderLowerRetained_uniformBound {n : ℕ} {B : Type*} [Fintype B]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (q : cvqcPrivate3_UseTape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (f : SyndromeRetiredBank v → ℂ)
    (η : P.cvqcPrivate3_Rest node member → ℂ) (G : Matrix B (OriginalDecoderPadReference v (P.cvqcPrivate3_Ext node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2) :
    let L := P.originalDecoderLowerBasis node member
    let U (l : cvqcPrivate3_Lower v) := P.originalDecoderExternalLowerPad node member π l
    let ξ (a : P.cvqcPrivate3_Ext node member) := f (L a).1 * η (L a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix L L
    let r (l : cvqcPrivate3_Lower v) (o : OriginalDecoderOutsidePads v) :=
      originalDecoderRetainedTrace π cap F decoded d (originalDecoderReconstructedRows π bad syn ξ)
        (originalDecoderWithExternalReference G (U l)) o
    (Fintype.card (cvqcPrivate3_Lower v) : ℝ)⁻¹ *
      ∑ l : cvqcPrivate3_Lower v, (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
        ∑ o : OriginalDecoderOutsidePads v, r l o ≤
      if (oneBadReadSupport v split bad q syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))
          (.inr j)).map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
      then nativePlainMass f * originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω)) G
      else 0 := by
  intro L U ξ Ω r
  apply P.cvqcPrivate3_originalDecoderLowerRetained_sum_le node member π f η G r
  intro l
  exact originalDecoderReconstructed_uniformBound (R := P.cvqcPrivate3_Ext node member) π cap F decoded d split bad q syn ξ
    (originalDecoderWithExternalReference G (U l)) hWidth j

/-- The original lower and retained Bell key averages charge one joint
ciphertext reference across every compatible decoded Bell label. -/
theorem originalDecoderLowerRetained_allLabels_uniformBound {n : ℕ} {B : Type*} [Fintype B]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (d : OriginalDecoderPauliTape v)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (q : cvqcPrivate3_UseTape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (f : SyndromeRetiredBank v → ℂ)
    (η : P.cvqcPrivate3_Rest node member → ℂ) (G : Matrix B (OriginalDecoderPadReference v (P.cvqcPrivate3_Ext node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2) :
    let L := P.originalDecoderLowerBasis node member
    let U (l : cvqcPrivate3_Lower v) := P.originalDecoderExternalLowerPad node member π l
    let ξ (a : P.cvqcPrivate3_Ext node member) := f (L a).1 * η (L a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix L L
    let r (l : cvqcPrivate3_Lower v) (o : OriginalDecoderOutsidePads v) :=
      ∑ decoded : Fin 11 → BellLabel, originalDecoderRetainedTrace π cap F decoded d (originalDecoderReconstructedRows π bad syn ξ)
        (originalDecoderWithExternalReference G (U l)) o
    (Fintype.card (cvqcPrivate3_Lower v) : ℝ)⁻¹ *
      ∑ l : cvqcPrivate3_Lower v, (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
        ∑ o : OriginalDecoderOutsidePads v, r l o ≤
      if (oneBadReadSupport v split bad q syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))
          (.inr j)).map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
      then nativePlainMass f * originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω)) G
      else 0 := by
  intro L U ξ Ω r
  apply P.cvqcPrivate3_originalDecoderLowerRetained_sum_le node member π f η G r
  intro l
  exact originalDecoderReconstructed_allLabels_uniformBound (R := P.cvqcPrivate3_Ext node member) π cap F d split bad q syn ξ
    (originalDecoderWithExternalReference G (U l)) hWidth j

private theorem cvqcPrivate3_liveReference_placedExternal_conjugate {A R S : Type*}
    [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (L : S ≃ A × R) (X ρ : Matrix R R ℂ) :
    let V := ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix L L
    V * (liveReference A ρ).submatrix L L * Vᴴ = (liveReference A (X*ρ*Xᴴ)).submatrix L L := by
  intro V
  rw [Matrix.conjTranspose_submatrix]
  calc
    _ = (((1 : Matrix A A ℂ) ⊗ₖ X) * liveReference A ρ * ((1 : Matrix A A ℂ) ⊗ₖ X)ᴴ).submatrix L L := by
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    _ = _ := congrArg (fun M : Matrix (A × R) (A × R) ℂ => M.submatrix L L)
      (cvqcPrivate3_decoderLiveReference_conjugateExternal X ρ)

/-- The coherent remainder may be projected onto the one completed
original native use reply already fixed in the outer ciphertext map.
This inserts exactly the raw basis register in the node reference. -/
theorem originalDecoderLowerRetained_fixedReference {B : Type*} [Fintype B]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v)
    (η : P.OriginalNodePassiveSpectators node member → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v (P.cvqcPrivate3_Ext node member)) ℂ)
    (hG : originalDecoderWithExternalReference G
      (P.originalNodeDecoderFixedUseRecord node member split tr raw) = G) :
    let L := P.originalDecoderLowerBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let ξ : P.cvqcPrivate3_Rest node member → ℂ := fun a => η (D a).2
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = raw ∧ b = raw then 1 else 0)
    let Ω₀ := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
    let Ω₁ := (liveReference (SyndromeRetiredBank v) ((δ ⊗ₖ amplitudeDensity η).submatrix D D)).submatrix L L
    originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω₀)) G =
      originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω₁)) G := by
  intro L D ξ δ Ω₀ Ω₁
  let V := P.originalNodeDecoderFixedUseRecord node member split tr raw
  let U := P.originalNodeRetiredFixedUseRecord node member split tr raw
  have hRet : U * amplitudeDensity ξ * Uᴴ = (δ ⊗ₖ amplitudeDensity η).submatrix D D := by
    have hKet (a : P.cvqcPrivate3_Rest node member) : (U *ᵥ ξ) a = if (D a).1 = raw then ξ a else 0 := by
      change (Matrix.diagonal (fun z : P.cvqcPrivate3_Rest node member => if (D z).1 = raw then (1 : ℂ) else 0) *ᵥ ξ) a = _
      rw [Matrix.mulVec_diagonal]
      split <;> simp
    rw [← syndromeDecoderDensity_mulVec]
    ext a b
    simp only [amplitudeDensity,Matrix.vecMulVec_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Pi.star_apply,
      δ,Matrix.of_apply,hKet,ξ]
    by_cases ha : (D a).1 = raw <;> by_cases hb : (D b).1 = raw <;>
      simp [ha,hb]
  have hV : V * Ω₀ * Vᴴ = Ω₁ := by
    have he := P.originalNodeDecoderFixedUseRecord_lower node member split tr raw
    dsimp only at he
    rw [show V = ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ U).submatrix L L from he]
    exact (cvqcPrivate3_liveReference_placedExternal_conjugate L U (amplitudeDensity ξ)).trans
      (congrArg (fun M => (liveReference (SyndromeRetiredBank v) M).submatrix L L) hRet)
  have h := cvqcPrivate3_decoderNestedRef_refMass (R := P.cvqcPrivate3_Ext node member) V Ω₀ G
  change originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω₀))
      (originalDecoderWithExternalReference G V) =
    originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) (V * Ω₀ * Vᴴ))) G at h
  rw [show originalDecoderWithExternalReference G V = G from hG,hV] at h
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


