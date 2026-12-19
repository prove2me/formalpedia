-- Prove2me | Definitions.hex_fb.hex_81.Def_CVQC_ProtocolPreparationGadget
-- name    : CVQC_ProtocolPreparationGadget
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:29:09.901393+00:00
-- url     : https://prove2.me/theorems/fb8174f0-fedc-5d21-8172-be430b2edd8c
-- title:
--   Gadget Terminal Pair
-- statement:
--   - **Gadget Terminal Pair.** The disclosure and four-ary stage sends literal commands on each earlier accepted continuation of the original preparation.
--   - **Preparation Encoding.** The physical encoders prepare the joint Steane-encoded logical state, including its coherent cross-block amplitudes and the untouched traps.
--   - **Preparation Bank Coordinates.** The original wire order consists of the data, zero traps and plus traps of each logical block, followed by one common swap control.
--   - **Preparation Trap Encoding.** The full original private preparation slots produce the trap-code encoding on its literal resource wires, with a separable common control.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolGadgetTerminalPair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGadgetTerminalPair.lean), [Lem_QSampVerif_ProtocolPreparationEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationEncoding.lean), [Lem_QSampVerif_ProtocolPreparationBankCoordinates](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationBankCoordinates.lean), [Lem_QSampVerif_ProtocolPreparationTrapEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationTrapEncoding.lean), [Lem_QSampVerif_ProtocolPreparationTerminalBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationTerminalBank.lean), [Lem_QSampVerif_ProtocolPreparationResourceMarginal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationResourceMarginal.lean), [Lem_QSampVerif_ProtocolPreparationLogicalSeeds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationLogicalSeeds.lean), [Lem_QSampVerif_ProtocolOriginalFourSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourSuffix.lean), [Lem_QSampVerif_ProtocolPreparationBasicSeeds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationBasicSeeds.lean), [Lem_QSampVerif_ProtocolPreparationCNOTSeed](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationCNOTSeed.lean), [Lem_QSampVerif_ProtocolGadgetTerminalHonest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGadgetTerminalHonest.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGadgetTerminalPair.lean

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

import Definitions.hex_9d.hex_a6.Def_CVQC_FourState_7cca915d2a
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_e6.hex_30.Def_CVQC_FourState_006f45d844
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_55.hex_80.Def_CVQC_QuantumCircuits_0c4a2a1f24
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_b1.hex_62.Def_CVQC_GraphState_f82d5645bd
import Definitions.hex_00.hex_b5.Def_CVQC_GraphState_db19dbc7b5
import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_67.hex_73.Def_CVQC_QuantumCircuits_0e2eed3029
import Definitions.hex_6c.hex_f3.Def_CVQC_Protocol_d5478aff05
import Definitions.hex_4c.hex_ac.Def_CVQC_Protocol_b36030d4de
import Definitions.hex_0a.hex_d8.Def_CVQC_StatePreparation_da3dba040f
import Definitions.hex_1f.hex_9a.Def_CVQC_StatePreparation_9523ccd997
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_8f.hex_66.Def_CVQC_StatePreparation_92f6f44c01


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGadgetTerminalPair


set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram UnaryTupleArithmetic
open Distillation TriorthogonalCCZ NativeRoundSerializer

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- The disclosure and four-ary stage sends literal commands on each
earlier accepted continuation of the original preparation. -/
def ProtocolFourGadgetPathSpec (front V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) : Prop :=
  ∀ lam C tape (tr : List (Str × Str)) k,
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    front.rounds x+1 ≤ k → k < V.rounds x → k ≤ tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand (Pprep lam C).n gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        NativeProgramEncoding.evalProgram (Pprep lam C).n gates reports cmd.circuit cmd.dataFits

/-- Placement of an original physical command in the preparation interval
allocated from the actual input and private tape. -/
def ProtocolPreparationPlaced {core gates : ℕ} (offset physicalBase : Str → Str) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (cmd : SharedEvalCommand core gates) : Prop :=
  let x := commonInput lam C
  let base := (physicalBase x).length
  let width := mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape)
  ∃ hFit : base+width ≤ core, cmd.PlacedOn (wireOffset base hFit)

def ProtocolFourGadgetActivePathSpec (front V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset physicalBase : Str → Str) : Prop :=
  ∀ lam C tape (tr : List (Str × Str)) k,
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    front.rounds x+1 ≤ k → k < V.rounds x → k ≤ tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand (Pprep lam C).n gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        NativeProgramEncoding.evalProgram (Pprep lam C).n gates reports cmd.circuit cmd.dataFits ∧
      ProtocolPreparationPlaced offset physicalBase lam C tape cmd

theorem ProtocolFourGadgetActivePathSpec.toPath {front V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {offset physicalBase : Str → Str} (h : ProtocolFourGadgetActivePathSpec front V Pprep offset physicalBase) :
    ProtocolFourGadgetPathSpec front V Pprep := by
  intro lam C tape tr k _ _ _ hStart hEnd hLen hPass
  obtain ⟨cmd,hRead,hSend,_⟩ := h lam C tape tr k hStart hEnd hLen hPass
  exact ⟨cmd,hRead,hSend⟩

/-- Once preparation completes, the disclosure, four-ary distillation,
and gadget decoration callbacks use the accepted bank, decoded reveal
and order data, and clipped raw reports of their own rounds. -/
def ProtocolFourGadgetSuffixQuotient (front V : ClassicalVerifier) (offset bank : Str → Str) : Prop :=
  ∀ lam C leftTape rightTape (left right : List (Str × Str)),
    let x := commonInput lam C
    let cut := front.rounds x
    let boundary := (offset x).length
    let acceptL := (front.output (front.view x leftTape (left.take cut))).isSome
    let acceptR := (front.output (front.view x rightTape (right.take cut))).isSome
    cut ≤ left.length → left.length = right.length →
    (protocolPreparationReveal lam C boundary leftTape = protocolPreparationReveal lam C boundary rightTape ∧
      protocolDistillationOrderTable lam C boundary leftTape = protocolDistillationOrderTable lam C boundary rightTape) →
    acceptL = acceptR →
    (acceptL = true → ∃ perm roster, roster.length = (protocolPreparationJobs lam C).length ∧
      bank (V.view x leftTape left) = tup [perm,tup roster] ∧
      bank (V.view x rightTape right) = tup [perm,tup roster]) →
    (∀ j, cut+1 ≤ j → (left.getD j ([],[])).2.take (V.msgBound x) =
      (right.getD j ([],[])).2.take (V.msgBound x)) →
    V.next (V.view x leftTape left) = V.next (V.view x rightTape right) ∧
    V.output (V.view x leftTape left) = V.output (V.view x rightTape right)

/-- The actual native controller callbacks are certified against the
selected Four tree wires, original terminal pad records and exact raw
reply at the post-disclosure clock. -/
def ProtocolFourTypedCallbacks (front : ClassicalVerifier) (context bounds fourSend fourCheck : Str → Str) : Prop :=
  ∃ command reply verdict : Str → Str,
    FourRosterCommandSpec command ∧ FourRosterVerdictSpec verdict ∧ FourRosterReplySpec verdict reply ∧
    FourRosterSendSpec context bounds command fourSend ∧
    FourRosterCheckSpec context reply fourCheck (fun x => front.rounds x+1)

/-- At the original post-preparation clock, the monitor reads exactly the
checks of the completed Four and terminal gadget rounds. -/
def ProtocolFourStageState (front V : ClassicalVerifier) (reveal send check : Str → Str) : Prop :=
  ∀ lam C (tape : Str) (tr : List (Str × Str)) (accept : ℕ → Bool),
    let x := commonInput lam C
    let view := V.view x tape tr
    let root := front.rounds x+1
    let localRound := tr.length-root
    let completed := min localRound (protocolFourAndGadgetRounds lam C)
    let accepted := (front.output (front.view x tape (tr.take (front.rounds x)))).isSome
    (∀ i < completed, check (tup [view,unary i]) = [accept i]) →
    V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
      else if accepted then
        if tr.length = front.rounds x then reveal (tup [x,tape])
        else if root ≤ tr.length ∧ localRound < protocolFourAndGadgetRounds lam C ∧
          ((List.range completed).map accept).all id = true then send (tup [view,unary localRound])
        else []
      else []) ∧
    V.output view = if accepted && ((List.range completed).map accept).all id then some [] else none

/-- The actual preparation, disclosure, four-ary tree nodes, and terminal
gadget decorations share one uniform prover core and verifier transcript. -/
theorem protocolFourAndGadgetPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ) :
    ∃ (front V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (setup offset config source suffix geometry physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
      (reveal bank context bounds fourSend terminalSend terminalCommand send fourCheck check decode : Str → Str)
      (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      front.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config source family ∧
      PolyTimeComputable bank ∧ PolyTimeComputable context ∧ PolyTimeComputable bounds ∧
      PolyTimeComputable geometry ∧ PolyTimeComputable physicalBase ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
      PolyTimeComputable terminalSend ∧ PolyTimeComputable terminalCommand ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
        decode (NativeProgramEncoding.evalProgram n g r E hFit) = NativeProgramEncoding.rawEvalProgram n g r E hFit) ∧
      (∀ lam C, P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
        (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
        (protocolFourAndGadgetRounds lam C)) ∧
      (∀ lam C tape, let x := commonInput lam C
        reveal (tup [x,tape]) = protocolPreparationReveal lam C (offset x).length tape) ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C ∧
        (Pprep lam C).steps.length = front.rounds x ∧
        (P lam C).steps.length = V.rounds x ∧
        bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)] ∧
        geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) ∧
        physicalBase x = unary (physicalBase x).length ∧
        ∀ tape, (physicalBase x).length+
          mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape) ≤ (Pprep lam C).n) ∧
      ProtocolFourStageState front V reveal send check ∧
      (∀ lam C tape tr i, let x := commonInput lam C
        let view := V.view x tape tr
        let r := protocolFourDistillationRounds lam C
        send (tup [view,unary i]) =
          (if i < r then fourSend (tup [view,unary i]) else terminalSend (tup [view,unary (i-r)])) ∧
        check (tup [view,unary i]) = (if i < r then fourCheck (tup [view,unary i]) else [true])) ∧
      (∀ lam C tape tr (perm : Str) (roster : List Str),
        let x := commonInput lam C
        let μ := protocolScale lam C.encode.length
        let v := Nat.clog 3 (μ^3)
        let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
        let first := (offset x).length
        let view := V.view x tape tr
        offset x = unary first → bank view = tup [perm,tup roster] →
        context view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
          tup roster,perm,tup ((protocolDistillationOrderTable lam C first tape).map fun bit => [bit])]) ∧
      (∀ (W : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str))
        (depth v ambient gates reports : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str)
        (i : Fin (gadgetTerminalJobIndices jobs).length),
        let view := W.view x tape tr
        let job := (gadgetTerminalJobIndices jobs)[i]
        ∀ h : job < roster.length,
          context view = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
          bounds x = tup [unary ambient,unary gates,unary reports] →
          terminalSend (tup [view,unary i.val]) =
            terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),roster[job]'h])) ∧
      (∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
        (L : PreparationLeafPlacement .cnotPair v base ambient sourceRounds plans)
        (keys : List Str) (hFirst : 0 < L.selected.length) (gates reports : ℕ),
        2*(3*7^v) ≤ gates →
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let selected := preparationSelectedRunBank .cnotPair v base L.first copies keys L.selected
        terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),tup selected]) =
          gadgetTerminalProgram v (gadgetTerminalFirstLeaf L hFirst) gates reports) ∧
      (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
        S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
        ProtocolPreparationCompleteBound front Pprep lam C ε) ∧ ProtocolSharedEvalFits V Pprep ∧
      (∀ x tape (tr : List (Str × Str)),
        front.output (front.view x tape (tr.take (front.rounds x))) = none → V.output (V.view x tape tr) = none) ∧
      ProtocolFourGadgetActivePathSpec front V Pprep offset physicalBase ∧ ProtocolHonestPreparationImplementation S family Pprep physicalBase ∧
      ProtocolFourGadgetSuffixQuotient front V offset bank ∧
      ProtocolFourTypedCallbacks front context bounds fourSend fourCheck := by
  obtain ⟨⟨front,prep,setup,offset,config,source,suffix,geo,base,sizes,reveal,bank,context,bounds,family,
    hFront,hPrep,hFrontSpec,hPrepComplete,hFits,hGeo,hBase,hSizes,hReveal,hBank,hContext,hBounds,hAuth,hPublicPrep,hRevealAt,hCtx,hImpl⟩⟩ :=
    protocolFourDistillationBase hS b
  let core (lam : ℕ) (C : TargetCircuit) := (prep lam C).n
  have hPrepRounds (lam : ℕ) (C : TargetCircuit) : (prep lam C).steps.length = front.rounds (commonInput lam C) :=
    (hPublicPrep lam C).1
  have hSizesAt (lam : ℕ) (C : TargetCircuit) : sizes (commonInput lam C) =
      input (![core lam C,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
        protocolFourDistillationRounds lam C] : Fin 4 → ℕ) := (hPublicPrep lam C).2.1
  obtain ⟨command,hCommand,hCommandExact,hCommandAt⟩ := fourDistillationRosterCircuit_compact_polytime
  obtain ⟨verdict,hVerdict,hVerdictAt⟩ := fourDistillationVerdict_polytime
  obtain ⟨verify,hVerify,hVerifyAt⟩ := fourDistillationReply_polytime hVerdict
  choose dim hDim hD using (fun j : Fin 4 => tupField_polytime j)
  let first (x : Str) := front.rounds x+1
  have hOne : PolyTimeComputable (fun _ : Str => unary 1) := by
    have h : StringTransducers.rewriteBits (unary 1) [] (fun _ => []) = fun _ => unary 1 := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_eq_nil_iff]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hFirst : PolyTimeComputable (fun x => unary (first x)) := by
    have h : (fun x => unary (first x)) = fun x => unary (front.rounds x) ++ unary 1 :=
      funext fun x => List.replicate_add (front.rounds x) 1 true
    rw [h]
    exact hFront.2.2.1.append hOne
  obtain ⟨fourSend,hFourSend,hFourSendAt⟩ := fourDistillationSendFromView_polytime hContext hBounds hCommand
  obtain ⟨fourCheck,hFourCheck,hFourCheckAt⟩ := fourDistillationCheckFromView_polytime hContext hVerify hFirst
  obtain ⟨terminalCommand,hTerminalCommand,hTerm⟩ := gadgetTerminalFirstLeafProgram_polytime
  obtain ⟨terminalSend,hTerminalSend,hTerminalAt⟩ := gadgetTerminalSendFromView_polytime hContext hBounds hTerminalCommand
  obtain ⟨fourCount,hFourCount,hCount⟩ := protocolFourDistillationRounds_polytime
  have hTrivial : PolyTimeComputable (fun _ : Str => [true]) := hOne
  obtain ⟨send,hSend,hSendAt⟩ := switchVerifierStage_polytime hFourCount hFourSend hTerminalSend
  obtain ⟨check,hCheck,hCheckAt⟩ := switchVerifierStage_polytime hFourCount hFourCheck hTrivial
  obtain ⟨total,hTotal,hTotalAt⟩ := protocolFourAndGadgetRounds_polytime
  let rounds (x : Str) := (total x).length
  have hRounds : PolyTimeComputable (fun x => unary (rounds x)) := unaryLength_polytime.comp hTotal
  have hRoundsAt (lam : ℕ) (C : TargetCircuit) : rounds (commonInput lam C) = protocolFourAndGadgetRounds lam C := by
    change (total (commonInput lam C)).length = _
    rw [hTotalAt]
    exact List.length_replicate
  obtain ⟨V,pass,hV,hPass,hMsg,hCoin,hRound,hReject,hReplay⟩ :=
    verifierPreparationMonitored_polytime hFront hRounds hReveal hSend hCheck
  let sizesWithTerminal (w : Str) := tup [dim 0 (sizes w),dim 1 (sizes w),dim 2 (sizes w),total w]
  have hPublic : PolyTimeComputable sizesWithTerminal := by
    apply tuple_polytime [dim 0 ∘ sizes,dim 1 ∘ sizes,dim 2 ∘ sizes,total]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    all_goals first | exact (hDim _).comp hSizes | exact hTotal
  have hPublicAt (lam : ℕ) (C : TargetCircuit) : sizesWithTerminal (commonInput lam C) =
      input (![core lam C,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
        protocolFourAndGadgetRounds lam C] : Fin 4 → ℕ) := by
    let a : Fin 4 → ℕ := ![core lam C,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
      protocolFourDistillationRounds lam C]
    change tup [dim 0 (sizes (commonInput lam C)),dim 1 (sizes (commonInput lam C)),
      dim 2 (sizes (commonInput lam C)),total (commonInput lam C)] = _
    rw [hSizesAt,hTotalAt,show dim 0 (input a) = unary (a 0) from hD 0 (unary ∘ a),
      show dim 1 (input a) = unary (a 1) from hD 1 (unary ∘ a),
      show dim 2 (input a) = unary (a 2) from hD 2 (unary ∘ a)]
    rfl
  obtain ⟨decode,M,hAlphabet,hDecode⟩ := evalProgramDecoder_normalized
  obtain ⟨alphabet⟩ := hAlphabet
  let _ : ∀ k, Fintype (M.tm.Γ k) := alphabet
  let disclosed := fun lam C => (prep lam C).appendDisclosure
  have hDisclosed : IsQPTProver disclosed := Prover.appendDisclosure_qpt prep hPrep
  let Q := fun lam C => appendSharedPipeline M.toTM2ComputableAux (disclosed lam C)
    (sharedEvalBounds M (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
    (protocolFourAndGadgetRounds lam C)
  have hQ : IsQPTProver Q :=
    appendSharedEvalPipeline_qpt M disclosed hDisclosed protocolFourGateSlots protocolFourReportSlots
      protocolFourAndGadgetRounds ⟨sizesWithTerminal,hPublic,hPublicAt⟩
  have hFitsV : ProtocolSharedEvalFits V prep := by
    unfold ProtocolSharedEvalFits at hFits ⊢
    rw [hMsg]
    exact hFits
  refine ⟨front,V,prep,Q,setup,offset,config,source,suffix,geo,base,family,reveal,bank,context,bounds,
    fourSend,terminalSend,terminalCommand,send,fourCheck,check,decode,M,alphabet,
    hFront,hV,hPrep,hQ,hFrontSpec,hBank,hContext,hBounds,hGeo,hBase,hAuth,hTerminalSend,hTerminalCommand,
    hMsg,hCoin,hDecode,fun _ _ => rfl,hRevealAt,?_,?_,?_,?_,hTerminalAt,hTerm,hPrepComplete,hFitsV,hReject,?_,hImpl,?_,
    ⟨command,verify,verdict,hCommandExact,hVerdictAt,hVerifyAt,hFourSendAt,hFourCheckAt⟩⟩
  · intro lam C x
    have hR : V.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C :=
      (hRound x).trans (congrArg (fun n => front.rounds x+1+n) (hRoundsAt lam C))
    have hP := hPublicPrep lam C
    refine ⟨hR,hP.1,?_,hP.2.2⟩
    · let d := sharedEvalBounds M (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      calc
        _ = (disclosed lam C).steps.length+protocolFourAndGadgetRounds lam C :=
          appendSharedPipeline_rounds M.toTM2ComputableAux (disclosed lam C) d rfl _
        _ = front.rounds x+1+protocolFourAndGadgetRounds lam C := by
          change (prep lam C).appendDisclosure.steps.length+protocolFourAndGadgetRounds lam C = _
          rw [Prover.appendDisclosure_rounds,hPrepRounds]
        _ = _ := hR.symm
  · intro lam C tape tr accept x view root localRound completed accepted hAt
    have h := hReplay x tape tr
    dsimp only at h
    rw [hRoundsAt lam C] at h
    have hWord := verifierCheckWords_eq completed (fun i => check (tup [view,unary i])) accept hAt
    change (List.range (min (tr.length-(front.rounds x+1)) (protocolFourAndGadgetRounds lam C))).flatMap
      (fun i => check (tup [V.view x tape tr,unary i])) = _ at hWord
    rw [hWord] at h
    exact h.2
  · intro lam C tape tr i x view r
    exact ⟨hSendAt V x tape tr r i (hCount lam C),hCheckAt V x tape tr r i (hCount lam C)⟩
  · intro lam C tape tr perm roster x μ v depth first view hOff hBank'
    exact hCtx V lam C tape tr perm roster hOff hBank'
  · intro lam C tape tr k x gates reports hStart hBefore hEnd hAccepted
    let root := front.rounds x+1
    let q := tr.take k
    let pos := k-root
    let allRounds := protocolFourAndGadgetRounds lam C
    let fourRounds := protocolFourDistillationRounds lam C
    let passed (u : List (Str × Str)) (n : ℕ) :=
      ((List.range n).flatMap fun i => check (tup [V.view x tape u,unary i])).all id
    have hRoundV : V.rounds x = root+allRounds :=
      (hRound x).trans (congrArg (fun n => root+n) (hRoundsAt lam C))
    have hPos : pos < allRounds := by omega
    have hQLen : q.length = k := by
      change (tr.take k).length = k
      rw [List.length_take,Nat.min_eq_left hEnd]
    let cut := front.rounds x
    have hQTake : q.take cut = tr.take cut := by
      change (tr.take k).take cut = _
      rw [List.take_take,Nat.min_eq_left (by omega)]
    let accepted := (front.output (front.view x tape (tr.take cut))).isSome
    let completed := min (tr.length-root) allRounds
    obtain ⟨_,_,hOut⟩ := hReplay x tape tr
    rw [hRoundsAt lam C] at hOut
    change V.output (V.view x tape tr) = (if accepted && passed tr completed then some [] else none) at hOut
    have hPass : accepted = true ∧ passed tr completed = true := by
      rw [hOut] at hAccepted
      cases ha : accepted <;> simp [ha] at hAccepted ⊢
      exact hAccepted
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let location := (base x).length
    let jobs := protocolPreparationJobs lam C
    let π := protocolPrivatePermutation lam C boundary tape
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let keys := protocolCCZRecordedKeys S V lam C boundary tape tr p
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let reveals := protocolPreparationRevealRows lam C boundary tape
    let roster := preparationSelectedRosterBank v location jobs reveals copies keys
    let perm := wireList (List.ofFn π)
    let order := tup ((protocolDistillationOrderTable lam C boundary tape).map fun bit => [bit])
    let ctx := tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
    have hPub := hPublicPrep lam C
    have hGeoAt : geo x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) := hPub.2.2.2.1
    have hBaseAt : base x = unary location := hPub.2.2.2.2.1
    have hWires : location+mbqcPlanVertices plans ≤ core lam C := hPub.2.2.2.2.2 tape
    have hLimits : bounds x = tup [unary (core lam C),unary gates,unary reports] := hPub.2.2.1
    have hCut : cut ≤ tr.length := by omega
    obtain ⟨hOffset,hWholeBank⟩ := protocolCCZBank_fromAcceptedFront hFrontSpec hAuth hMsg lam C tape tr location (core lam C)
      hGeoAt hBaseAt hWires hCut hPass.1
    have hBankQ : bank (V.view x tape q) = bank (V.view x tape tr) := by
      have h₁ := protocolCCZBank_takeFront hFrontSpec hAuth hMsg lam C tape tr location (core lam C) hGeoAt hBaseAt hWires hCut hPass.1
      have hLenQ : cut ≤ q.length := by rw [hQLen]; omega
      have hPassQ : (front.output (front.view x tape (q.take cut))).isSome = true := by rw [hQTake]; exact hPass.1
      have h₂ := protocolCCZBank_takeFront hFrontSpec hAuth hMsg lam C tape q location (core lam C) hGeoAt hBaseAt hWires hLenQ hPassQ
      change bank (V.view x tape (q.take cut)) = bank (V.view x tape q) at h₂
      rw [hQTake] at h₂
      exact h₂.symm.trans h₁
    have hCtxFull : context (V.view x tape tr) = ctx := hCtx V lam C tape tr perm roster hOffset hWholeBank
    have hCtxQ : context (V.view x tape q) = ctx :=
      hCtx V lam C tape q perm roster hOffset (hBankQ.trans hWholeBank)
    have hChecks (i : ℕ) (hi : i < pos) :
        check (tup [V.view x tape q,unary i]) = check (tup [V.view x tape tr,unary i]) := by
      rw [hCheckAt V x tape q fourRounds i (hCount lam C),hCheckAt V x tape tr fourRounds i (hCount lam C)]
      by_cases hEarly : i < fourRounds
      · rw [if_pos hEarly,if_pos hEarly]
        have hAtQ : first x+i < q.length := by rw [hQLen]; change root+i < k; omega
        have hAtTr : first x+i < tr.length := by rw [hQLen] at hAtQ; omega
        rw [hFourCheckAt V x tape q i hAtQ,hFourCheckAt V x tape tr i hAtTr,hCtxQ,hCtxFull]
        change verify (tup [ctx,unary i,((tr.take k)[first x+i]'hAtQ).2.take (V.msgBound x)]) = _
        rw [List.getElem_take]
      · rw [if_neg hEarly,if_neg hEarly]
    have hFold : passed q pos = true := by
      apply List.all_eq_true.mpr
      intro digit hd
      obtain ⟨i,hi,hd⟩ := List.mem_flatMap.mp hd
      have hi' : i < pos := List.mem_range.mp hi
      rw [hChecks i hi'] at hd
      have hDone : i < completed := by dsimp only [completed]; omega
      exact List.all_eq_true.mp hPass.2 digit (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hDone,hd⟩)
    obtain ⟨_,hNext,_⟩ := hReplay x tape q
    rw [hRoundsAt lam C] at hNext
    change V.next (V.view x tape q) =
      (if q.length < cut then _ else if (front.output (front.view x tape (q.take cut))).isSome then
        if q.length = cut then _ else if root ≤ q.length ∧ q.length-root < allRounds ∧
          passed q (min (q.length-root) allRounds) = true then send (tup [V.view x tape q,unary (q.length-root)]) else [] else []) at hNext
    rw [hQTake,hQLen,if_neg (by omega),if_pos hPass.1,if_neg (by omega),show k-root = pos from rfl,
      Nat.min_eq_left hPos.le,if_pos ⟨hStart,hPos,hFold⟩] at hNext
    have hSend : V.next (V.view x tape q) = send (tup [V.view x tape q,unary pos]) := hNext
    rw [hSendAt V x tape q fourRounds pos (hCount lam C)] at hSend
    have hLen : jobs.length = tapes.length := (protocolPreparationRunTapes_length lam C boundary tape).symm
    have hKeyFit : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length :=
      (protocolCCZRecordedKeys_length S V lam C boundary tape tr p).ge
    have hFit (kind : PreparationTreeKind) : 6*kind.resourceRows v ≤ gates ∧ 3*kind.resourceRows v ≤ reports :=
      protocolFourSlots_fit lam C kind
    have hCert : ∃ cmd : SharedEvalCommand (core lam C) gates, cmd.circuit.outW.length ≤ reports ∧
        V.next (V.view x tape q) = NativeProgramEncoding.evalProgram (core lam C) gates reports cmd.circuit cmd.dataFits ∧
        cmd.PlacedOn (wireOffset location hWires) := by
      by_cases hIn : pos < fourRounds
      · rw [if_pos hIn,hFourSendAt V x tape q pos depth v (core lam C) gates reports jobs roster perm order hCtxQ hLimits] at hSend
        have hRange : pos < (fourPreparationJobIndices jobs).length*distillationRounds depth := by
          rw [fourPreparationJobIndices_length]
          exact hIn
        obtain ⟨cmd,hRead,hActual,hPlaced⟩ := hCommandAt v depth bits location (core lam C) sourceRounds gates reports pos π jobs tapes keys
          hLen hWires hKeyFit hRange (fun kind _ => hFit kind)
        exact ⟨cmd,hRead,hSend.trans hActual,hPlaced⟩
      · rw [if_neg hIn] at hSend
        have hTerminal : pos-fourRounds < (gadgetTerminalJobIndices jobs).length := by
          have h : allRounds = fourRounds+(gadgetTerminalJobIndices jobs).length := rfl
          omega
        let i : Fin (gadgetTerminalJobIndices jobs).length := ⟨pos-fourRounds,hTerminal⟩
        let job := (gadgetTerminalJobIndices jobs)[i]
        let L := preparationRosterGadgetPlacement v depth bits location (core lam C) sourceRounds π jobs tapes keys hLen hWires hKeyFit i
        obtain ⟨hLeaves,hRecord⟩ := preparationRosterGadgetPlacement_record v depth bits location (core lam C) sourceRounds π jobs tapes keys
          hLen hWires hKeyFit i
        have hSelected : 0 < L.selected.length := by rw [show L.selected.length = 4^depth from hLeaves]; positivity
        have hSlot : job < roster.length := by
          change job < (preparationSelectedRosterBank v location jobs reveals copies keys).length
          simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
          exact (gadgetTerminalJobIndices_valid jobs job (List.getElem_mem i.isLt)).1
        have hRecordAt : roster[job]'hSlot = tup (preparationSelectedRunBank .cnotPair v location L.first copies keys L.selected) :=
          Option.some.inj ((List.getElem?_eq_getElem hSlot).symm.trans hRecord)
        have hGate : 2*(3*7^v) ≤ gates := Nat.mul_le_mul_right _ (by decide : 2 ≤ 195)
        change V.next (V.view x tape q) = terminalSend (tup [V.view x tape q,unary i.val]) at hSend
        rw [hTerminalAt V x tape q depth v (core lam C) gates reports jobs roster perm order i hSlot hCtxQ hLimits,hRecordAt] at hSend
        let E := gadgetTerminalEval v (gadgetTerminalFirstLeaf L hSelected)
        let cmd : SharedEvalCommand (core lam C) gates :=
          ⟨E,le_rfl,(gadgetTerminalCircuit_gateCount v _).trans_le hGate⟩
        obtain ⟨small,hSmall⟩ := gadgetTerminalEval_compact L hWires hSelected
        have hCompact : cmd.PlacedOn (wireOffset location hWires) :=
          ⟨⟨gadgetTerminalEval v small,le_rfl,(gadgetTerminalCircuit_gateCount v _).trans_le hGate⟩,hSmall⟩
        exact ⟨cmd,Nat.zero_le _,hSend.trans (hTerm L keys hSelected gates reports hGate),hCompact⟩
    obtain ⟨cmd,hRead,hActual,hPlaced⟩ := hCert
    exact ⟨cmd,hRead,by rw [hActual]; exact hFitsV.takeProgram lam C cmd.circuit cmd.dataFits, hWires,hPlaced⟩

  · intro lam C leftTape rightTape left right x cut boundary acceptL acceptR hCut hLen hPrivate hAccepted hBanks hRaw
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    let root := cut+1
    let rel := left.length-root
    let total := protocolFourAndGadgetRounds lam C
    let done := min rel total
    let pass (view : Str) := ((List.range done).flatMap (fun i => check (tup [view,unary i]))).all id
    obtain ⟨_,hNextL,hOutL⟩ := hReplay x leftTape left
    obtain ⟨_,hNextR,hOutR⟩ := hReplay x rightTape right
    rw [hRoundsAt lam C] at hNextL hOutL hNextR hOutR
    have hEarlyL : ¬ left.length < cut := Nat.not_lt_of_ge hCut
    have hEarlyR : ¬ right.length < cut := by omega
    simp only [show ¬ left.length < front.rounds x from hEarlyL,show ¬ right.length < front.rounds x from hEarlyR,
      if_false] at hNextL hNextR
    have hCutEq : (left.length = cut) = (right.length = cut) := by rw [hLen]
    have hRel : right.length-(front.rounds x+1) = rel := by rw [← hLen]
    change _ = (if acceptL then _ else []) at hNextL
    change _ = (if acceptR then _ else []) at hNextR
    change _ = (if acceptL && pass viewL then some [] else none) at hOutL
    change _ = (if acceptR && ((List.range (min (right.length-(front.rounds x+1)) total)).flatMap
      (fun i => check (tup [viewR,unary i]))).all id then some [] else none) at hOutR
    rw [hRel] at hOutR
    change _ = (if acceptR && pass viewR then some [] else none) at hOutR
    by_cases hPass : acceptL = true
    · have hPassR : acceptR = true := hAccepted.symm.trans hPass
      obtain ⟨perm,roster,hRoster,hBankL,hBankR⟩ := hBanks hPass
      let μ := protocolScale lam C.encode.length
      let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
      let v := Nat.clog 3 (μ^3)
      let jobs := protocolPreparationJobs lam C
      let order := tup ((protocolDistillationOrderTable lam C boundary leftTape).map fun bit => [bit])
      let ctx := tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
      let gates := protocolFourGateSlots lam C
      let reports := protocolFourReportSlots lam C
      let four := protocolFourDistillationRounds lam C
      have hOffset : offset x = unary boundary := by
        have h := (hFrontSpec lam C leftTape).2.2.2.2.1
        change offset x = unary _ at h
        dsimp only [boundary]
        rw [h]
        simp [unary]
      obtain ⟨hRevealEq,hOrderEq⟩ := hPrivate
      have hCtxL : context viewL = ctx := hCtx V lam C leftTape left perm roster hOffset hBankL
      have hCtxR : context viewR = ctx := by
        have h := hCtx V lam C rightTape right perm roster hOffset hBankR
        rw [← hOrderEq] at h
        exact h
      have hRevealSame : reveal (tup [x,leftTape]) = reveal (tup [x,rightTape]) := by
        rw [hRevealAt,hRevealAt]
        exact hRevealEq
      have hChecks (i : ℕ) (hi : i < done) : check (tup [viewL,unary i]) = check (tup [viewR,unary i]) := by
        rw [hCheckAt V x leftTape left four i (hCount lam C),hCheckAt V x rightTape right four i (hCount lam C)]
        by_cases he : i < four
        · rw [if_pos he,if_pos he]
          have hAtL : first x+i < left.length := by
            have := Nat.min_le_left rel total
            change root+i < left.length
            dsimp only [rel] at this
            omega
          have hAtR : first x+i < right.length := by omega
          rw [hFourCheckAt V x leftTape left i hAtL,hFourCheckAt V x rightTape right i hAtR,hCtxL,hCtxR]
          have heq := hRaw (first x+i) (by change cut+1 ≤ cut+1+i; omega)
          rw [List.getD_eq_getElem _ _ hAtL,List.getD_eq_getElem _ _ hAtR] at heq
          rw [heq]
        · rw [if_neg he,if_neg he]
      have hPassed : pass viewL = pass viewR := by
        unfold pass
        rw [List.flatMap_congr (fun i hi => hChecks i (List.mem_range.mp hi))]
      have hSendSame (hLocal : rel < total) : send (tup [viewL,unary rel]) = send (tup [viewR,unary rel]) := by
        rw [hSendAt V x leftTape left four rel (hCount lam C),hSendAt V x rightTape right four rel (hCount lam C)]
        have hLimits : bounds x = tup [unary (core lam C),unary gates,unary reports] := (hPublicPrep lam C).2.2.1
        by_cases he : rel < four
        · rw [if_pos he,if_pos he]
          rw [hFourSendAt V x leftTape left rel depth v (core lam C) gates reports jobs roster perm order hCtxL hLimits,
            hFourSendAt V x rightTape right rel depth v (core lam C) gates reports jobs roster perm order hCtxR hLimits]
        · rw [if_neg he,if_neg he]
          have hTerminal : rel-four < (gadgetTerminalJobIndices jobs).length := by
            have h : total = four+(gadgetTerminalJobIndices jobs).length := rfl
            omega
          let i : Fin (gadgetTerminalJobIndices jobs).length := ⟨rel-four,hTerminal⟩
          have hSlot : (gadgetTerminalJobIndices jobs)[i] < roster.length := by
            rw [hRoster]
            exact (gadgetTerminalJobIndices_valid jobs _ (List.getElem_mem i.isLt)).1
          change terminalSend (tup [viewL,unary i.val]) = terminalSend (tup [viewR,unary i.val])
          rw [hTerminalAt V x leftTape left depth v (core lam C) gates reports jobs roster perm order i hSlot hCtxL hLimits,
            hTerminalAt V x rightTape right depth v (core lam C) gates reports jobs roster perm order i hSlot hCtxR hLimits]
      refine ⟨?_,?_⟩
      · rw [hNextL,hNextR]
        simp only [hPass,hPassR,if_true,← hLen,hRevealSame]
        change (if left.length = cut then _ else if root ≤ left.length ∧ rel < total ∧ pass viewL = true then _ else []) =
          if left.length = cut then _ else if root ≤ left.length ∧ rel < total ∧ pass viewR = true then _ else []
        rw [hPassed]
        by_cases hl : rel < total
        · rw [hSendSame hl]
        · simp [hl]
      · rw [hOutL,hOutR,hPass,hPassR,hPassed]
    · have hPassR : ¬ acceptR = true := fun h => hPass (hAccepted.trans h)
      refine ⟨?_,?_⟩
      · rw [hNextL,hNextR,if_neg hPass,if_neg hPassR]
      · have hNoL : acceptL = false := Bool.eq_false_of_not_eq_true hPass
        have hNoR : acceptR = false := Bool.eq_false_of_not_eq_true hPassR
        simp only [hOutL,hOutR,hNoL,hNoR,Bool.false_and,Bool.false_eq_true,if_false]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationEncoding


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCopy MBQCPadWord
open scoped Classical

noncomputable section

def dataWire (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    Fin (7^v) ↪ Fin (k.physicalWires v) := (Fin.castLEEmb (by omega)).trans (k.physicalBlock v j)

theorem logicalInput_dataWire (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    k.logicalInput v j = k.dataWire v j (Steane.encoderInput v) := rfl

theorem physicalBlock_eq {k : PreparationTreeKind} {v : ℕ} {j l : Fin k.logicalWires} {i t : Fin (3*7^v)}
    (h : k.physicalBlock v j i = k.physicalBlock v l t) : j = l ∧ i = t := by
  have hVal := congrArg (fun q : Fin (k.physicalWires v) => q.val) h
  have hPair : (j,i) = (l,t) := finProdFinEquiv.injective (Fin.ext hVal)
  exact ⟨congrArg Prod.fst hPair,congrArg Prod.snd hPair⟩

theorem dataWire_eq {k : PreparationTreeKind} {v : ℕ} {j l : Fin k.logicalWires} {i t : Fin (7^v)}
    (h : k.dataWire v j i = k.dataWire v l t) : j = l ∧ i = t := by
  have hBlock := physicalBlock_eq h
  exact ⟨hBlock.1,Fin.ext (congrArg (fun q : Fin (3*7^v) => q.val) hBlock.2)⟩

theorem dataWire_mem_resetWires (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (i : Fin (7^v)) :
    k.dataWire v j i ∈ k.resetWires v := by
  let t : Fin (2*7^v) := ⟨i.val,i.isLt.trans_le (by omega)⟩
  unfold resetWires
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨t,rfl⟩⟩

def inputKet (k : PreparationTreeKind) (v : ℕ) (i : Fin (k.physicalWires v)) : Bool → ℂ :=
  if i ∈ k.resetWires v then Pi.single false 1 else equatorialState 0

def dataSupport (k : PreparationTreeKind) (v : ℕ) : Set (Fin (k.physicalWires v)) :=
  {i | ∃ j t, k.dataWire v j t = i}

def trapAndControl (k : PreparationTreeKind) (v : ℕ) : QState (k.physicalWires v) :=
  fun x => ∏ i : {w // w ∉ k.dataSupport v}, k.inputKet v i.val (x i.val)

private theorem cvqcPrivate2_trapAndControl_replace (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires)
    (x : Qubits (k.physicalWires v)) (y : Qubits (7^v)) :
    k.trapAndControl v (Steane.replaceBits (k.dataWire v j) x y) = k.trapAndControl v x :=
  Finset.prod_congr rfl (fun i _ => by
    rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨t,ht⟩ => i.property ⟨j,t,ht⟩)])

private def cvqcPrivate2_inputBasis (v : ℕ) (b : Bool) : QState (7^v) :=
  fun x => if x = Function.update (fun _ => false) (Steane.encoderInput v) b then 1 else 0

private theorem cvqcPrivate2_basisDataFactor (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v))
    (b : Qubits k.logicalWires) :
    blockProduct (k.dataWire v) (fun j => cvqcPrivate2_inputBasis v (b j)) (k.trapAndControl v) x =
      if b = x ∘ k.logicalInput v then
        ∏ w : {w // w ∉ Set.range (k.logicalInput v)}, k.inputKet v w.val (x w.val) else 0 := by
  let pos := Steane.encoderInput v
  let logical := k.logicalInput v
  let outsideData : Finset (Fin (k.physicalWires v)) := Finset.univ.filter (· ∉ k.dataSupport v)
  let outsideLogical : Finset (Fin (k.physicalWires v)) := Finset.univ.filter (· ∉ Set.range logical)
  have hSubset : outsideData ⊆ outsideLogical := by
    intro w hw
    simp only [outsideData,outsideLogical,Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
    rintro ⟨j,rfl⟩
    exact hw ⟨j,pos,rfl⟩
  have hOutside (j : Fin k.logicalWires) (t : Fin (7^v)) (ht : t ≠ pos) :
      k.dataWire v j t ∉ Set.range logical := by
    rintro ⟨l,hl⟩
    exact ht (dataWire_eq hl.symm).2
  by_cases hZeros : ∀ j t, t ≠ pos → x (k.dataWire v j t) = false
  · have hCheck (j : Fin k.logicalWires) :
        x ∘ k.dataWire v j = Function.update (fun _ => false) pos (b j) ↔ (x ∘ logical) j = b j := by
      constructor
      · intro h
        simpa only [Function.comp_apply,Function.update_self,logicalInput_dataWire,logical,pos] using congrFun h pos
      · intro h
        funext t
        by_cases ht : t = pos
        · subst t
          simpa only [Function.comp_apply,Function.update_self,logicalInput_dataWire,logical,pos] using h
        · rw [Function.update_of_ne ht]
          exact hZeros j t ht
    have hTraps : k.trapAndControl v x =
        ∏ w : {w // w ∉ Set.range logical}, k.inputKet v w.val (x w.val) := by
      unfold trapAndControl
      rw [← Finset.prod_subtype (p := fun w => w ∉ k.dataSupport v) outsideData (by simp [outsideData]) (fun w => k.inputKet v w (x w)),
        ← Finset.prod_subtype (p := fun w => w ∉ Set.range logical) outsideLogical (by simp [outsideLogical]) (fun w => k.inputKet v w (x w))]
      apply Finset.prod_subset hSubset
      intro w hw hData
      have hwLogic : w ∉ Set.range logical := by simpa [outsideLogical] using hw
      have hwData : w ∈ k.dataSupport v := by simpa [outsideData] using hData
      obtain ⟨j,t,rfl⟩ := hwData
      have ht : t ≠ pos := fun h => hwLogic ⟨j,by subst t; rfl⟩
      rw [inputKet,if_pos (k.dataWire_mem_resetWires v j t),hZeros j t ht,Pi.single_eq_same]
    change (∏ j, if x ∘ k.dataWire v j = Function.update (fun _ => false) pos (b j) then (1 : ℂ) else 0) *
      k.trapAndControl v x = if b = x ∘ logical then _ else _
    simp only [hCheck,hTraps]
    by_cases h : b = x ∘ logical
    · subst b
      simp
      rfl
    · obtain ⟨j,hj⟩ : ∃ j, (x ∘ logical) j ≠ b j := by
        simpa only [funext_iff,not_forall,ne_comm] using h
      simp only [if_neg h]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),zero_mul]
  · push Not at hZeros
    obtain ⟨j,t,ht,hx⟩ := hZeros
    have hInput : x ∘ k.dataWire v j ≠ Function.update (fun _ => false) pos (b j) := by
      intro h
      exact hx ((congrFun h t).trans (Function.update_of_ne ht _ _))
    have hProd : (∏ j, cvqcPrivate2_inputBasis v (b j) (x ∘ k.dataWire v j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hInput)
    have hOutsideProd : (∏ w : {w // w ∉ Set.range logical}, k.inputKet v w.val (x w.val)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨k.dataWire v j t,hOutside j t ht⟩ : {w // w ∉ Set.range logical}))
      change k.inputKet v (k.dataWire v j t) (x (k.dataWire v j t)) = 0
      rw [inputKet,if_pos (k.dataWire_mem_resetWires v j t),Pi.single_eq_of_ne hx]
    unfold blockProduct
    rw [hProd,zero_mul]
    split_ifs
    · exact hOutsideProd.symm
    · rfl

private theorem cvqcPrivate2_run_dataEncoding_basis (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (b : Qubits k.logicalWires) :
    runLayer (k.dataEncoding v) (blockProduct (k.dataWire v) (fun j => cvqcPrivate2_inputBasis v (b j)) (k.trapAndControl v)) =
      blockProduct (k.dataWire v) (fun j => (CSS.logicalState v (b j)).ofLp) (k.trapAndControl v) := by
  have hDisjoint (i j : Fin k.logicalWires) (h : i ≠ j) : Disjoint (Set.range (k.dataWire v j)) (Set.range (k.dataWire v i)) := by
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨a,ha⟩ ⟨b,hb⟩
    exact h (dataWire_eq (hb.trans ha.symm)).1
  have hWord : k.dataEncoding v = (List.finRange k.logicalWires).flatMap
      (fun j => (Steane.embedCircuit (k.dataWire v j) (Steane.encoder v)).flatten) := by
    unfold dataEncoding
    rw [List.ofFn_eq_map,List.flatMap_def]
    rfl
  have hEncode (s : Bool) : runLayered (Steane.encoder v) (cvqcPrivate2_inputBasis v s) = (CSS.logicalState v s).ofLp :=
    congrArg WithLp.ofLp (Steane.encoder_correct v hv s)
  rw [hWord,runLayer_blockProduct _ _ _ hDisjoint (k.cvqcPrivate2_trapAndControl_replace v) _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,if_true,hEncode]

/-- The physical encoders prepare the joint Steane-encoded logical state,
including its coherent cross-block amplitudes and the untouched traps. -/
theorem run_dataEncoding (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (ψ : QState k.logicalWires) :
    runLayer (k.dataEncoding v) (fun x => ψ (x ∘ k.logicalInput v) *
      ∏ w : {w // w ∉ Set.range (k.logicalInput v)}, k.inputKet v w.val (x w.val)) =
      ∑ b, ψ b • blockProduct (k.dataWire v) (fun j => (CSS.logicalState v (b j)).ofLp) (k.trapAndControl v) := by
  let basis (b : Qubits k.logicalWires) := blockProduct (k.dataWire v) (fun j => cvqcPrivate2_inputBasis v (b j)) (k.trapAndControl v)
  have hExpansion : (fun x => ψ (x ∘ k.logicalInput v) *
      ∏ w : {w // w ∉ Set.range (k.logicalInput v)}, k.inputKet v w.val (x w.val)) = ∑ b, ψ b • basis b := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cvqcPrivate2_basisDataFactor,basis]
    rw [Finset.sum_eq_single (x ∘ k.logicalInput v)]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg hb,mul_zero]
    · simp
  rw [hExpansion]
  change runLayered [k.dataEncoding v] _ = _
  rw [← nativeCircuitLinear_apply,map_sum]
  exact Finset.sum_congr rfl (fun b _ => by
    rw [map_smul,nativeCircuitLinear_apply]
    exact congrArg (ψ b • ·) (k.cvqcPrivate2_run_dataEncoding_basis v hv b))

/-- The unpermuted encoded bank comes from the actual reset, logical
resource preparation and data encoding prefix of the selected copy. -/
theorem run_preparationEncoding (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (order : Bool) :
    runLayer (k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)) ++ k.dataEncoding v)
      (MBQCRecordedCopy.plusRows (k.physicalWires v)) =
      ∑ b, runLayer (k.logicalWord order) (zeroState k.logicalWires) b •
        blockProduct (k.dataWire v) (fun j => (CSS.logicalState v (b j)).ofLp) (k.trapAndControl v) := by
  rw [show runLayer (_ ++ k.dataEncoding v) _ = runLayer (k.dataEncoding v) (runLayer
    (k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)))
      (MBQCRecordedCopy.plusRows (k.physicalWires v))) from List.foldl_append ..]
  rw [funext (k.run_logicalPreparation v order)]
  exact k.run_dataEncoding v hv _

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationBankCoordinates


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped Classical

noncomputable section

/-- The original wire order consists of the data, zero traps and plus
traps of each logical block, followed by one common swap control. -/
def bankChart (k : PreparationTreeKind) (v : ℕ) :
    (Fin k.logicalWires × Positions v) ⊕ Fin 1 ≃ Fin (k.physicalWires v) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv) (Equiv.refl _)).trans finSumFinEquiv

theorem bankChart_inl (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (p : Positions v) :
    k.bankChart v (.inl (j,p)) = k.physicalBlock v j (finProdFinEquiv p) := rfl

theorem bankChart_control (k : PreparationTreeKind) (v : ℕ) (i : Fin 1) :
    k.bankChart v (.inr i) = Fin.last (k.resourceRows v) := by
  have h : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

theorem bankChart_data (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (i : Fin (7^v)) :
    k.bankChart v (.inl (j,(0,i))) = k.dataWire v j i := by
  rw [bankChart_inl]
  apply congrArg (k.physicalBlock v j)
  apply Fin.ext
  change i.val + (7^v)*0 = i.val
  simp

theorem bankChart_mem_dataSupport (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires)
    (a : Fin 3) (i : Fin (7^v)) : k.bankChart v (.inl (j,(a,i))) ∈ k.dataSupport v ↔ a = 0 := by
  constructor
  · rintro ⟨l,t,h⟩
    rw [← bankChart_data] at h
    have hLabels := (Sum.inl.inj (k.bankChart v |>.injective h))
    exact (congrArg (fun x : Fin k.logicalWires × Positions v => x.2.1) hLabels).symm
  · rintro rfl
    exact ⟨j,i,(k.bankChart_data v j i).symm⟩

theorem bankChart_control_off_dataSupport (k : PreparationTreeKind) (v : ℕ) (i : Fin 1) :
    k.bankChart v (.inr i) ∉ k.dataSupport v := by
  rintro ⟨j,t,h⟩
  rw [← bankChart_data] at h
  exact Sum.inl_ne_inr ((k.bankChart v).injective h)

private theorem cvqcPrivate3_resetWires_block_iff (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (p : Fin (3*7^v)) :
    k.physicalBlock v j p ∈ k.resetWires v ↔ p.val < 2*7^v := by
  constructor
  · intro h
    obtain ⟨block,hBlock,hWithin⟩ := List.mem_flatten.mp h
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hBlock
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hWithin
    have hSame := (physicalBlock_eq hi).2
    rw [← hSame]
    exact i.isLt
  · intro h
    let i : Fin (2*7^v) := ⟨p.val,h⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨i,rfl⟩⟩

theorem bankChart_mem_resetWires (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires)
    (a : Fin 3) (i : Fin (7^v)) : k.bankChart v (.inl (j,(a,i))) ∈ k.resetWires v ↔ a ≠ 2 := by
  rw [bankChart_inl,cvqcPrivate3_resetWires_block_iff]
  change i.val + (7^v)*a.val < 2*7^v ↔ a ≠ 2
  have hi := i.isLt
  fin_cases a <;> simp <;> omega

theorem blockWithControl_castSucc (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (i : Fin (3*7^v)) :
    k.blockWithControl v j i.castSucc = k.physicalBlock v j i := by
  have h : i.castSucc.val < 3*7^v := i.isLt
  change (if h : i.castSucc.val < 3*7^v then k.physicalBlock v j ⟨_,h⟩ else _) = _
  rw [dif_pos h]
  rfl

theorem permutedBankBasis_block (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) (j l : Fin k.logicalWires) (i : Fin (3*7^v)) :
    permutedBankBasis (k.blockWithControl v j) π x (k.physicalBlock v l i) =
      x (k.physicalBlock v l (if j = l then π i else i)) := by
  by_cases h : j = l
  · subst l
    rw [if_pos rfl,← k.blockWithControl_castSucc v j i,permutedBankBasis,Steane.replaceBits_inside,Fin.lastCases_castSucc,
      k.blockWithControl_castSucc]
  · rw [if_neg h,permutedBankBasis,Steane.replaceBits_outside]
    rintro ⟨t,ht⟩
    induction t using Fin.lastCases with
    | last =>
      rw [k.blockWithControl_last] at ht
      have hLt := (finProdFinEquiv (l,i) : Fin (k.resourceRows v)).isLt
      have hVal := congrArg (fun b : Fin (k.physicalWires v) => b.val) ht
      exact (Nat.ne_of_lt hLt) hVal.symm
    | cast a =>
      rw [k.blockWithControl_castSucc] at ht
      exact h (physicalBlock_eq ht).1

theorem permutedBankBasis_control (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) (j : Fin k.logicalWires) :
    permutedBankBasis (k.blockWithControl v j) π x (Fin.last (k.resourceRows v)) = x (Fin.last (k.resourceRows v)) := by
  rw [← k.blockWithControl_last v j,permutedBankBasis,Steane.replaceBits_inside,Fin.lastCases_last]

def preparationPullback (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (x : Qubits (k.physicalWires v)) :
    Qubits (k.physicalWires v) :=
  (List.finRange k.logicalWires).foldr (fun j y => permutedBankBasis (k.blockWithControl v j) π y) x

theorem preparationPullback_block (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) (l : Fin k.logicalWires) (i : Fin (3*7^v)) :
    k.preparationPullback v π x (k.physicalBlock v l i) = x (k.physicalBlock v l (π i)) := by
  have hFold (js : List (Fin k.logicalWires)) (hDistinct : js.Nodup) (i : Fin (3*7^v)) :
      js.foldr (fun j y => permutedBankBasis (k.blockWithControl v j) π y) x (k.physicalBlock v l i) =
        x (k.physicalBlock v l (if l ∈ js then π i else i)) := by
    induction js generalizing i with
    | nil => rfl
    | cons j js ih =>
      rw [List.foldr_cons,k.permutedBankBasis_block,ih (List.nodup_cons.mp hDistinct).2]
      by_cases h : j = l
      · subst j
        simp [(List.nodup_cons.mp hDistinct).1]
      · simp [h,Ne.symm h]
  simpa [preparationPullback] using hFold (List.finRange k.logicalWires) (List.nodup_finRange _) i

theorem preparationPullback_control (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) :
    k.preparationPullback v π x (Fin.last (k.resourceRows v)) = x (Fin.last (k.resourceRows v)) := by
  unfold preparationPullback
  induction List.finRange k.logicalWires with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons,k.permutedBankBasis_control,ih]

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationTrapEncoding


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary TrapCopy MBQCPadWord
open scoped Classical Matrix

noncomputable section

def bankReport (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) : RegisterBasis v k.logicalWires :=
  fun j p => if x (k.bankChart v (.inl (j,p))) then 1 else 0

def reportPerm (v : ℕ) (π : Equiv.Perm (Fin (3*7^v))) : Equiv.Perm (Positions v) :=
  (finProdFinEquiv.trans π).trans finProdFinEquiv.symm

theorem bankReport_data (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) (j : Fin k.logicalWires) :
    bitsOfZMod (dataPart (k.bankReport v x j)) = x ∘ k.dataWire v j := by
  funext i
  simp only [bankReport,bitsOfZMod,dataPart,bankChart_data,Function.comp_apply]
  cases x (k.dataWire v j i) <;> decide

theorem bankReport_zeroTraps (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) (j : Fin k.logicalWires) :
    zeroTraps (k.bankReport v x j) ↔ ∀ i, x (k.bankChart v (.inl (j,(1,i)))) = false := by
  unfold zeroTraps bankReport
  apply forall_congr'
  intro i
  cases x (k.bankChart v (.inl (j,(1,i)))) <;> decide

theorem bankReport_preparationPullback (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) (j : Fin k.logicalWires) :
    k.bankReport v (k.preparationPullback v π x) j = k.bankReport v x j ∘ reportPerm v π := by
  funext p
  simp only [bankReport,Function.comp_apply,bankChart_inl,preparationPullback_block,reportPerm,Equiv.trans_apply,Equiv.apply_symm_apply]

private theorem cvqcPrivate4_plusAmplitude (b : Bool) : equatorialState 0 b = (Real.sqrt 2 : ℂ)⁻¹ := by
  cases b <;> simp [equatorialState]

private theorem cvqcPrivate4_blockTrapAmplitude (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v))
    (j : Fin k.logicalWires) :
    (∏ p : Positions v, if k.bankChart v (.inl (j,p)) ∉ k.dataSupport v then
      k.inputKet v (k.bankChart v (.inl (j,p))) (x (k.bankChart v (.inl (j,p)))) else 1) =
      if zeroTraps (k.bankReport v x j) then plusTrapScale (Fin (7^v)) else 0 := by
  rw [Fintype.prod_prod_type,Fin.prod_univ_three]
  simp only [k.bankChart_mem_dataSupport,k.bankChart_mem_resetWires,inputKet]
  have hZero : (∏ i : Fin (7^v), (Pi.single false (1 : ℂ) : Bool → ℂ) (x (k.bankChart v (.inl (j,(1,i)))))) =
      if zeroTraps (k.bankReport v x j) then (1 : ℂ) else 0 := by
    rw [k.bankReport_zeroTraps]
    split_ifs with h
    · simp [h]
    · obtain ⟨i,hi⟩ : ∃ i, x (k.bankChart v (.inl (j,(1,i)))) ≠ false := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi 1)
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [if_pos h10,if_pos h12,if_pos h20,ne_self_iff_false,not_true_eq_false,if_false,Finset.prod_const_one,one_mul]
  rw [hZero]
  simp only [cvqcPrivate4_plusAmplitude,Finset.prod_const,Finset.card_univ,plusTrapScale]
  split_ifs <;> simp

theorem trapAndControl_eq (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) :
    k.trapAndControl v x = (∏ j, if zeroTraps (k.bankReport v x j) then plusTrapScale (Fin (7^v)) else 0) *
      equatorialState 0 (x (Fin.last (k.resourceRows v))) := by
  let f (w : Fin (k.physicalWires v)) := if w ∉ k.dataSupport v then k.inputKet v w (x w) else (1 : ℂ)
  have hProduct : k.trapAndControl v x = ∏ w, f w := by
    unfold trapAndControl f
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
    exact (Finset.prod_subtype (p := fun w => w ∉ k.dataSupport v) _ (fun _ => by simp) (fun w => k.inputKet v w (x w))).symm
  rw [hProduct,← (k.bankChart v).prod_comp f,Fintype.prod_sum_type,Fintype.prod_prod_type]
  have hBlock (j : Fin k.logicalWires) : (∏ p, f (k.bankChart v (.inl (j,p)))) =
      if zeroTraps (k.bankReport v x j) then plusTrapScale (Fin (7^v)) else 0 := k.cvqcPrivate4_blockTrapAmplitude v x j
  have hControl (i : Fin 1) : f (k.bankChart v (.inr i)) = equatorialState 0 (x (Fin.last (k.resourceRows v))) := by
    let ctrl : Fin (k.physicalWires v) := Fin.last (k.resourceRows v)
    have hOff : ctrl ∉ k.resetWires v := k.resetWires_control_off v
    unfold f
    rw [if_pos (k.bankChart_control_off_dataSupport v i),bankChart_control]
    change (if ctrl ∈ k.resetWires v then Pi.single false 1 else equatorialState 0) (x ctrl) = equatorialState 0 (x ctrl)
    rw [if_neg hOff]
  simp [hBlock,hControl]

private theorem cvqcPrivate4_bankReport_update_control (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) (b : Bool) :
    k.bankReport v (Function.update x (Fin.last (k.resourceRows v)) b) = k.bankReport v x := by
  funext j p
  have hOff : k.bankChart v (.inl (j,p)) ≠ Fin.last (k.resourceRows v) := by
    intro h
    rw [← k.bankChart_control v (0 : Fin 1)] at h
    exact Sum.inl_ne_inr ((k.bankChart v).injective h)
  simp only [bankReport,Function.update_of_ne hOff]

private theorem cvqcPrivate4_cipherBasis_unpadded (v : ℕ) (π : Equiv.Perm (Positions v)) (b : Bool) (a : Report v) :
    cipherBasis v π ⟨0,0⟩ b a =
      (CSS.logicalState v b).ofLp (bitsOfZMod (dataPart (a ∘ π))) *
        (if zeroTraps (a ∘ π) then plusTrapScale (Fin (7^v)) else 0) := by
  simp only [cipherBasis,encrypt,rawZIndex,add_zero,zero_dotProduct,sign,encodeWithTraps]
  by_cases h : zeroTraps (a ∘ π)
  · rw [if_pos h,if_pos h,Finset.sum_eq_single b]
    · simp [mul_comm]
    · intro a _ h
      simp [h]
    · simp
  · simp [h]

/-- The full original private preparation slots produce the trap-code
encoding on its literal resource wires, with a separable common control. -/
theorem run_preparationSlots_trapEncoding (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v)
    (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) (x : Qubits (k.physicalWires v)) :
    runLayer ((k.preparationSlots v π order).filterMap id) (MBQCRecordedCopy.plusRows (k.physicalWires v)) x =
      encodeRegister v k.logicalWires (reportPerm v π) (fun _ => ⟨0,0⟩)
        (fun b (_ : Unit) => runLayer (k.logicalWord order) (zeroState k.logicalWires) b) (k.bankReport v x) () *
          equatorialState 0 (x (Fin.last (k.resourceRows v))) := by
  let ψ := runLayer (k.logicalWord order) (zeroState k.logicalWires)
  let enc (b : Qubits k.logicalWires) := blockProduct (k.dataWire v) (fun j => (CSS.logicalState v (b j)).ofLp) (k.trapAndControl v)
  have hEnc (b : Qubits k.logicalWires) (y : Qubits (k.physicalWires v)) :
      enc b y = (∏ j, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (b j) (k.bankReport v y j)) *
        equatorialState 0 (y (Fin.last (k.resourceRows v))) := by
    have hId (j : Fin k.logicalWires) : k.bankReport v y j ∘ (Equiv.refl (Positions v)) = k.bankReport v y j := rfl
    simp only [enc,blockProduct,cvqcPrivate4_cipherBasis_unpadded,hId,bankReport_data,
      trapAndControl_eq,Finset.prod_mul_distrib,mul_assoc]
  have hControl (y : Qubits (k.physicalWires v)) (bit : Bool) :
      (∑ b, ψ b • enc b) (Function.update y (Fin.last (k.resourceRows v)) bit) = (∑ b, ψ b • enc b) y := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hEnc,cvqcPrivate4_bankReport_update_control,cvqcPrivate4_plusAmplitude]
  unfold preparationSlots
  rw [List.filterMap_append]
  have hSome (gs : List (Instr (k.physicalWires v))) : (gs.map some).filterMap id = gs := by
    induction gs with
    | nil => rfl
    | cons g gs ih => exact congrArg (g :: ·) ih
  rw [hSome,show runLayer (_ ++ _) _ = runLayer ((k.privatePermutation v π).filterMap id)
    (runLayer (k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)) ++ k.dataEncoding v)
      (MBQCRecordedCopy.plusRows (k.physicalWires v))) from List.foldl_append ..,k.run_preparationEncoding v hv]
  change runLayer ((k.privatePermutation v π).filterMap id) (∑ b, ψ b • enc b) x = _
  rw [k.run_privatePermutation v π _ hControl]
  change (∑ b, ψ b • enc b) (k.preparationPullback v π x) = _
  unfold encodeRegister
  rw [Finset.sum_mul]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hEnc,preparationPullback_control,bankReport_preparationPullback]
  apply Finset.sum_congr rfl
  intro b _
  simp only [cvqcPrivate4_cipherBasis_unpadded]
  unfold ψ
  ac_rfl

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationTerminalBank


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary TrapCopy MBQCPadWord
open scoped Classical Matrix

noncomputable section

def physicalRows (k : PreparationTreeKind) (v : ℕ) : Fin (k.physicalWires v) ↪ Fin (k.physicalWires v+2) :=
  Fin.castLEEmb (by omega)

def spareRows (k : PreparationTreeKind) (v : ℕ) (i : Fin 2) : Fin (k.physicalWires v+2) :=
  Fin.natAdd (k.physicalWires v) i

def resourceRow (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (p : Positions v) : Fin (k.physicalWires v+2) :=
  k.physicalRows v (k.bankChart v (.inl (j,p)))

def controlRow (k : PreparationTreeKind) (v : ℕ) : Fin (k.physicalWires v+2) :=
  k.physicalRows v (Fin.last (k.resourceRows v))

def terminalRegisterPads (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) :
    RegisterKeys v k.logicalWires := fun j => ⟨terminalFrameX keys ∘ k.resourceRow v j,terminalFrameZ keys ∘ k.resourceRow v j⟩

def terminalRegisterReport (k : PreparationTreeKind) (v : ℕ) (a : Fin (k.physicalWires v+2) → ZMod 2) :
    RegisterBasis v k.logicalWires := fun j => a ∘ k.resourceRow v j

private theorem cvqcPrivate5_bankReport_bitsOfZMod (k : PreparationTreeKind) (v : ℕ) (a : Fin (k.physicalWires v+2) → ZMod 2) :
    k.bankReport v (bitsOfZMod a ∘ k.physicalRows v) = k.terminalRegisterReport v a := by
  funext j p
  change (if decide (a (k.resourceRow v j p) = 1) then 1 else 0) = a (k.resourceRow v j p)
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (a (k.resourceRow v j p)) with h | h <;> simp [h]

private theorem cvqcPrivate5_slotWord_flatten {n : ℕ} (slots : List (Option (Instr n))) :
    (slots.map Option.toList).flatten = slots.filterMap id := by
  induction slots with
  | nil => rfl
  | cons o os ih => cases o <;> simp [Option.toList,ih]

private def cvqcPrivate5_plusAmplitude : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem cvqcPrivate5_equatorial_zero (b : Bool) : equatorialState 0 b = cvqcPrivate5_plusAmplitude := by
  cases b <;> simp [equatorialState,cvqcPrivate5_plusAmplitude]

theorem run_brickworkPadded_preparationSlots (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v)
    (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) (a : Fin (k.physicalWires v+2) → ZMod 2) :
    runLayered (brickworkPaddedCircuit ((k.preparationSlots v π order).map Option.toList))
      (MBQCRecordedCopy.plusRows (k.physicalWires v+2)) (bitsOfZMod a) =
    encodeRegister v k.logicalWires (reportPerm v π) (fun _ => ⟨0,0⟩)
      (fun b (_ : Unit) => runLayer (k.logicalWord order) (zeroState k.logicalWires) b) (k.terminalRegisterReport v a) () * cvqcPrivate5_plusAmplitude^3 := by
  let e := k.physicalRows v
  let x := bitsOfZMod a
  change runLayered (Steane.embedCircuit e _) (wireProduct (fun _ => equatorialState 0)) x = _
  rw [runEmbedded_wireProduct]
  change runLayered ((k.preparationSlots v π order).map Option.toList) (MBQCRecordedCopy.plusRows (k.physicalWires v)) (x ∘ e) * _ = _
  rw [runLayered_eq_runLayer_flatten,cvqcPrivate5_slotWord_flatten,k.run_preparationSlots_trapEncoding v hv,cvqcPrivate5_bankReport_bitsOfZMod,cvqcPrivate5_equatorial_zero]
  have hCard : Fintype.card {i : Fin (k.physicalWires v+2) // i ∉ Set.range e} = 2 := by
    rw [Fintype.card_subtype_compl (· ∈ Set.range e),Set.card_range_of_injective e.injective,Fintype.card_fin,Fintype.card_fin]
    omega
  simp only [cvqcPrivate5_equatorial_zero,Finset.prod_const,Finset.card_univ, hCard]
  rw [mul_assoc]
  congr 1
  ring

def sparePadPhase (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey)
    (w : Fin (k.physicalWires v+2) → ZMod 2) : ZMod 2 :=
  terminalFrameZ keys (k.controlRow v) * w (k.controlRow v) +
    ∑ i : Fin 2, terminalFrameZ keys (k.spareRows v i) * w (k.spareRows v i)

private theorem cvqcPrivate5_paddedPhase_eq (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey)
    (w : Fin (k.physicalWires v+2) → ZMod 2) :
    terminalFrameZ keys ⬝ᵥ w =
      (∑ j, (k.terminalRegisterPads v keys j).z ⬝ᵥ k.terminalRegisterReport v w j) + k.sparePadPhase v keys w := by
  let chart := (Equiv.sumCongr (k.bankChart v) (Equiv.refl (Fin 2))).trans finSumFinEquiv
  let q (i : Fin (k.physicalWires v+2)) := terminalFrameZ keys i * w i
  change ∑ i, q i = _
  rw [← chart.sum_comp q,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_unique (fun i : Fin 1 => q (chart (.inl (.inr i))))]
  have hControl : chart (.inl (.inr default)) = k.controlRow v := by
    change k.physicalRows v (k.bankChart v (.inr default)) = _
    rw [bankChart_control]
    rfl
  have hResource (j : Fin k.logicalWires) (p : Positions v) : chart (.inl (.inl (j,p))) = k.resourceRow v j p := rfl
  have hSpare (i : Fin 2) : chart (.inr i) = k.spareRows v i := rfl
  simp only [hResource,hControl,hSpare,q,terminalRegisterPads,terminalRegisterReport,dotProduct,Function.comp_apply,sparePadPhase]
  ac_rfl

private theorem cvqcPrivate5_encodeRegister_terminalPad (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Positions v)) (ψ : QState k.logicalWires)
    (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) (a : Fin (k.physicalWires v+2) → ZMod 2) :
    let w := a + terminalFrameX keys
    encodeRegister v k.logicalWires π (k.terminalRegisterPads v keys) (fun b (_ : Unit) => ψ b) (k.terminalRegisterReport v a) () =
      sign (∑ j, (k.terminalRegisterPads v keys j).z ⬝ᵥ k.terminalRegisterReport v w j) *
        encodeRegister v k.logicalWires π (fun _ => ⟨0,0⟩) (fun b (_ : Unit) => ψ b) (k.terminalRegisterReport v w) () := by
  intro w
  have hAdd (j : Fin k.logicalWires) : k.terminalRegisterReport v a j + (k.terminalRegisterPads v keys j).x =
      k.terminalRegisterReport v w j := rfl
  have hCipher (j : Fin k.logicalWires) (b : Bool) :
      cipherBasis v π (k.terminalRegisterPads v keys j) b (k.terminalRegisterReport v a j) =
        sign ((k.terminalRegisterPads v keys j).z ⬝ᵥ k.terminalRegisterReport v w j) *
          cipherBasis v π ⟨0,0⟩ b (k.terminalRegisterReport v w j) := by
    simp [cipherBasis,encrypt,rawZIndex,hAdd]
  have hSum (s : Finset (Fin k.logicalWires)) (f : Fin k.logicalWires → ZMod 2) : sign (∑ j ∈ s, f j) = ∏ j ∈ s, sign (f j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [hj,sign_add,ih]
  unfold encodeRegister
  rw [hSum,Finset.mul_sum]
  simp only [hCipher,Finset.prod_mul_distrib,mul_assoc]

/-- The actual real-copy output has the verifier's authentication pads
on its original resource rows. The other three rows are separable. -/
theorem fixedTarget_terminalBank (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (d : MBQCDimensions) (hRows : k.physicalWires v+2 = d.1) (B : MBQCCopyReplay)
    (a : Fin (k.physicalWires v+2) → ZMod 2) :
    let keys := fun r : Fin (k.physicalWires v+2) => B.outputKey d.2 r.val
    MBQCRecordedCopy.fixedTarget d hRows B (k.preparationSlots v π order) (bitsOfZMod a ∘ (finCongr hRows).symm) =
      encodeRegister v k.logicalWires (reportPerm v π) (k.terminalRegisterPads v keys)
        (fun b (_ : Unit) => runLayer (k.logicalWord order) (zeroState k.logicalWires) b) (k.terminalRegisterReport v a) () *
      (sign (k.sparePadPhase v keys (a + terminalFrameX keys)) * cvqcPrivate5_plusAmplitude^3) := by
  intro keys
  unfold MBQCRecordedCopy.fixedTarget
  have hBasis : (bitsOfZMod a ∘ (finCongr hRows).symm) ∘ Fin.cast hRows = bitsOfZMod a := by
    funext i
    change bitsOfZMod a ((finCongr hRows).symm (finCongr hRows i)) = _
    rw [Equiv.symm_apply_apply]
  rw [hBasis,terminalPauli_amplitude,run_brickworkPadded_preparationSlots k v hv,cvqcPrivate5_paddedPhase_eq,sign_add,
    cvqcPrivate5_encodeRegister_terminalPad]
  ac_rfl

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationResourceMarginal


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

def resourceEmbedding (k : PreparationTreeKind) (v : ℕ) : Fin (k.resourceRows v) ↪ Fin (k.physicalWires v+2) :=
  Fin.castLEEmb (by unfold resourceRows physicalWires; omega)

def flattenedResource (k : PreparationTreeKind) (v : ℕ) : Fin k.logicalWires × Positions v ≃ Fin (k.resourceRows v) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem resourceRow_flat (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (p : Positions v) :
    k.resourceRow v j p = k.resourceEmbedding v (k.flattenedResource v (j,p)) := rfl

private theorem cvqcPrivate6_controlRow_off (k : PreparationTreeKind) (v : ℕ) : k.controlRow v ∉ Set.range (k.resourceEmbedding v) := by
  rintro ⟨r,hr⟩
  have h := congrArg (fun i : Fin (k.physicalWires v+2) => i.val) hr
  change r.val = k.resourceRows v at h
  exact (Nat.ne_of_lt r.isLt) h

private theorem cvqcPrivate6_spareRows_off (k : PreparationTreeKind) (v : ℕ) (i : Fin 2) :
    k.spareRows v i ∉ Set.range (k.resourceEmbedding v) := by
  rintro ⟨r,hr⟩
  have h := congrArg (fun i : Fin (k.physicalWires v+2) => i.val) hr
  change r.val = k.physicalWires v+i.val at h
  have hLt := r.isLt
  have hSize : k.physicalWires v = k.resourceRows v+1 := rfl
  omega

/-- Binary computational labels and the verifier's nested packet reports
use the same physical row order. -/
def resourceReportEquiv (k : PreparationTreeKind) (v : ℕ) : Qubits (k.resourceRows v) ≃ RegisterBasis v k.logicalWires where
  toFun x j p := if x (k.flattenedResource v (j,p)) then 1 else 0
  invFun report r := let idx := (k.flattenedResource v).symm r; decide (report idx.1 idx.2 = 1)
  left_inv x := by
    funext r
    change decide ((if x (k.flattenedResource v ((k.flattenedResource v).symm r)) then (1 : ZMod 2) else 0) = 1) = x r
    rw [Equiv.apply_symm_apply]
    cases x r <;> decide
  right_inv a := by
    funext j p
    change (if decide (a ((k.flattenedResource v).symm (k.flattenedResource v (j,p))).1
      ((k.flattenedResource v).symm (k.flattenedResource v (j,p))).2 = 1) then (1 : ZMod 2) else 0) = a j p
    rw [Equiv.symm_apply_apply]
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases h (a j p) with h | h <;> simp [h]

def terminalResourceState (k : PreparationTreeKind) (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) : QState (k.resourceRows v) :=
  fun x => encodeRegister v k.logicalWires (reportPerm v π) (k.terminalRegisterPads v keys)
    (fun b (_ : Unit) => runLayer (k.logicalWord order) (zeroState k.logicalWires) b) (k.resourceReportEquiv v x) ()

theorem terminalResourceState_normalized (k : PreparationTreeKind) (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) : bornWeight (k.terminalResourceState v order π keys) = 1 := by
  let ψ := runLayer (k.logicalWord order) (zeroState k.logicalWires)
  let f (a : RegisterBasis v k.logicalWires) :=
    ‖encodeRegister v k.logicalWires (reportPerm v π) (k.terminalRegisterPads v keys) (fun b (_ : Unit) => ψ b) a ()‖^2
  change (∑ x, f (k.resourceReportEquiv v x)) = 1
  rw [(k.resourceReportEquiv v).sum_comp f]
  unfold f
  rw [encodeRegister_total_weight]
  exact (runLayered_preserves_born_weight [k.logicalWord order] (zeroState k.logicalWires)).trans (bornWeight_zeroState _)

def terminalSpareState (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) :
    QState (k.physicalWires v+2) :=
  fun x => sign (k.sparePadPhase v keys ((bitsEquiv _).symm x + terminalFrameX keys)) * ((Real.sqrt 2 : ℂ)⁻¹)^3

theorem terminalSpareState_dependsOff (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey)
    (x y : Qubits (k.physicalWires v+2)) (h : ∀ r, r ∉ Set.range (k.resourceEmbedding v) → x r = y r) :
    k.terminalSpareState v keys x = k.terminalSpareState v keys y := by
  have hWord (r : Fin (k.physicalWires v+2)) (hr : r ∉ Set.range (k.resourceEmbedding v)) :
      ((bitsEquiv _).symm x + terminalFrameX keys) r = ((bitsEquiv _).symm y + terminalFrameX keys) r := by
    change (if x r then (1 : ZMod 2) else 0) + _ = (if y r then 1 else 0) + _
    rw [h r hr]
  unfold terminalSpareState sparePadPhase
  rw [hWord (k.controlRow v) (k.cvqcPrivate6_controlRow_off v)]
  have hSum : (∑ i : Fin 2, terminalFrameZ keys (k.spareRows v i) * ((bitsEquiv _).symm x + terminalFrameX keys) (k.spareRows v i)) =
      ∑ i : Fin 2, terminalFrameZ keys (k.spareRows v i) * ((bitsEquiv _).symm y + terminalFrameX keys) (k.spareRows v i) :=
    Finset.sum_congr rfl (fun i _ => by rw [hWord (k.spareRows v i) (k.cvqcPrivate6_spareRows_off v i)])
  rw [hSum]

/-- A real leaf's keyed state factors over the verifier's exact resource
rows and the three spare rows, for every record of the MBQC rounds. -/
theorem fixedTarget_resourceFactor (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) (d : MBQCDimensions) (hRows : k.physicalWires v+2 = d.1) (B : MBQCCopyReplay)
    (x : Qubits d.1) :
    let keys := fun r : Fin (k.physicalWires v+2) => B.outputKey d.2 r.val
    let e := k.resourceEmbedding v |>.trans (finCongr hRows).toEmbedding
    MBQCRecordedCopy.fixedTarget d hRows B (k.preparationSlots v π order) x =
      k.terminalResourceState v order π keys (x ∘ e) * k.terminalSpareState v keys (x ∘ finCongr hRows) := by
  intro keys e
  let y : Qubits (k.physicalWires v+2) := x ∘ finCongr hRows
  let a := (bitsEquiv _).symm y
  have hY : (bitsEquiv (k.physicalWires v+2)) a = y := (bitsEquiv _).apply_symm_apply y
  have hX : bitsOfZMod a ∘ (finCongr hRows).symm = x := by
    funext i
    rw [← bitsEquiv_apply,Function.comp_apply,hY]
    change x (finCongr hRows ((finCongr hRows).symm i)) = _
    rw [Equiv.apply_symm_apply]
  have hReport : k.terminalRegisterReport v a = k.resourceReportEquiv v (x ∘ e) := by
    funext j p
    unfold terminalRegisterReport
    rw [Function.comp_apply,resourceRow_flat]
    rfl
  have hFactor := k.fixedTarget_terminalBank v hv order π d hRows B a
  rw [hX,hReport] at hFactor
  exact hFactor

theorem fixedTarget_spares_dependOff (k : PreparationTreeKind) (v : ℕ) (d : MBQCDimensions)
    (hRows : k.physicalWires v+2 = d.1) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey)
    (x y : Qubits d.1) (h : ∀ r, r ∉ Set.range ((k.resourceEmbedding v).trans (finCongr hRows).toEmbedding) → x r = y r) :
    k.terminalSpareState v keys (x ∘ finCongr hRows) = k.terminalSpareState v keys (y ∘ finCongr hRows) := by
  apply k.terminalSpareState_dependsOff v keys
  intro r hr
  exact h (finCongr hRows r) (fun ⟨i,hi⟩ => hr ⟨i,(finCongr hRows).injective hi⟩)

theorem fixedTarget_normalized (k : PreparationTreeKind) (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (d : MBQCDimensions) (hRows : k.physicalWires v+2 = d.1) (B : MBQCCopyReplay) :
    bornWeight (MBQCRecordedCopy.fixedTarget d hRows B (k.preparationSlots v π order)) = 1 := by
  let e := Equiv.arrowCongr (finCongr hRows).symm (Equiv.refl Bool)
  let ψ := terminalPauli (fun r : Fin (k.physicalWires v+2) => B.outputKey d.2 r.val) *ᵥ
    runLayered (brickworkPaddedCircuit ((k.preparationSlots v π order).map Option.toList))
      (MBQCRecordedCopy.plusRows (k.physicalWires v+2))
  let f (x : Qubits (k.physicalWires v+2)) := ‖ψ x‖^2
  change (∑ x, f (e x)) = 1
  rw [e.sum_comp f]
  change bornWeight ψ = _
  unfold ψ
  rw [MBQCNativeTerminal.terminalPauli_bornWeight]
  exact (runLayered_preserves_born_weight _ _).trans (MBQCRecordedCopy.plusRows_normalized _)

theorem fixedTarget_resourceMarginal (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) (d : MBQCDimensions) (hRows : k.physicalWires v+2 = d.1) (B : MBQCCopyReplay) :
    let keys := fun r : Fin (k.physicalWires v+2) => B.outputKey d.2 r.val
    let e := (k.resourceEmbedding v).trans (finCongr hRows).toEmbedding
    let ψ := MBQCRecordedCopy.fixedTarget d hRows B (k.preparationSlots v π order)
    let result := k.terminalResourceState v order π keys
    HNTest.NativeMeasurement.referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) = Matrix.vecMulVec result (star result) := by
  intro keys e ψ result
  let rest (x : Qubits d.1) := k.terminalSpareState v keys (x ∘ finCongr hRows)
  have hSpare (x : Qubits d.1) (i : Fin (k.resourceRows v)) (b : Bool) : rest (Function.update x (e i) b) = rest x := by
    apply k.fixedTarget_spares_dependOff v d hRows keys
    intro r hr
    exact Function.update_of_ne (fun he => hr ⟨i,he.symm⟩) _ _
  rw [referenceMarginal_of_product e result rest ψ (k.fixedTarget_resourceFactor v hv order π d hRows B) hSpare
    (k.terminalResourceState_normalized v order π keys),k.fixedTarget_normalized v order π d hRows B]
  simp

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationLogicalSeeds


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode TrapCopy MBQCPadWord
open scoped Classical Matrix

noncomputable section

theorem logicalSeed_zero (order : Bool) (x : Qubits 1) :
    runLayer (PreparationTreeKind.zero.logicalWord order) (zeroState 1) x = (Pi.single false 1 : Bool → ℂ) (x 0) := by
  change zeroState 1 x = _
  rw [← wireProduct_zeroState]
  simp [wireProduct]

theorem logicalSeed_plus (order : Bool) (x : Qubits 1) :
    runLayer (PreparationTreeKind.plus.logicalWord order) (zeroState 1) x = equatorialState 0 (x 0) := by
  change runLayer (([0] : List (Fin 1)).map Instr.h) (zeroState 1) x = _
  rw [runLayer_hadamardPlus _ (by simp)]
  simp [wireProduct]

theorem logicalSeed_epr (x : Qubits 2) :
    runLayer ([Instr.h 0,Instr.cnot 0 1 (by decide)] : List (Instr 2)) (zeroState 2) x = Distillation.epr (x 0) (x 1) := by
  change cnotState 0 1 (by decide) (runLayer (([0] : List (Fin 2)).map Instr.h) (zeroState 2)) x = _
  rw [runLayer_hadamardPlus _ (by simp)]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [cnotState,wireProduct,Fin.prod_univ_two,List.mem_singleton,if_neg h10,Function.update_self,
    Function.update_of_ne h01,Distillation.epr]
  cases x 0 <;> cases x 1 <;> simp [equatorialState]

theorem logicalSeed_hadamard (order : Bool) (x : Qubits 2) :
    runLayer (PreparationTreeKind.hadamard.logicalWord order) (zeroState 2) x = Distillation.hadamardPair (x 0) (x 1) := by
  change (Instr.h (1 : Fin 2)).apply (runLayer [Instr.h 0,Instr.cnot 0 1 (by decide)] (zeroState 2)) x = _
  rw [funext logicalSeed_epr,Distillation.hadamardPair_eq_h_epr]

private theorem cvqcPrivate7_nativeCCZPhaseInput (x : Qubits 3) :
    runLayer ([Instr.h 0,Instr.h 1,Instr.h 2] : List (Instr 3)) (zeroState 3) x = ((Real.sqrt 2 : ℂ)⁻¹)^3 := by
  change runLayer (([0,1,2] : List (Fin 3)).map Instr.h) (zeroState 3) x = _
  have hDistinct : ([0,1,2] : List (Fin 3)).Nodup := by decide
  have hMem (i : Fin 3) : i ∈ ([0,1,2] : List (Fin 3)) := by fin_cases i <;> decide
  rw [runLayer_hadamardPlus _ hDistinct]
  have hPlus (b : Bool) : equatorialState 0 b = (Real.sqrt 2 : ℂ)⁻¹ := by cases b <;> simp [equatorialState]
  simp [wireProduct,hMem,hPlus]

private theorem cvqcPrivate7_logicalSeed_phaseCCZ (x : Qubits 3) :
    runLayer (([Instr.h 0,Instr.h 1,Instr.h 2] : List (Instr 3)) ++ nativeCCZWord 0 1 2 (by decide) (by decide) (by decide))
      (zeroState 3) x = (TriorthogonalCCZ.phaseResourceColumn x : ℂ) := by
  rw [show runLayer (_ ++ _) _ = runLayer (nativeCCZWord (n := 3) 0 1 2 (by decide) (by decide) (by decide))
    (runLayer [Instr.h 0,Instr.h 1,Instr.h 2] (zeroState 3)) from List.foldl_append ..,run_nativeCCZWord,cvqcPrivate7_nativeCCZPhaseInput]
  unfold TriorthogonalCCZ.phaseResourceColumn RealInstr.apply
  by_cases h : (x 0 && x 1 && x 2) = true <;> simp [h]

/-- The complete logical CCZ leaf word includes the third-wire Hadamard
that makes its output exactly the Section 10 injection state. -/
theorem logicalSeed_ccz (order : Bool) (x : Qubits 3) :
    runLayer (PreparationTreeKind.ccz.logicalWord order) (zeroState 3) x = (CCZInjection.magicState (x 0,x 1,x 2) : ℂ) := by
  change runLayer (([Instr.h 0,Instr.h 1,Instr.h 2] ++ nativeCCZWord (n := 3) 0 1 2 (by decide) (by decide) (by decide)) ++
    [Instr.h 2]) (zeroState 3) x = _
  rw [show runLayer (_ ++ [Instr.h 2]) (zeroState 3) = (Instr.h 2).apply (runLayer
    ([Instr.h 0,Instr.h 1,Instr.h 2] ++ nativeCCZWord (n := 3) 0 1 2 (by decide) (by decide) (by decide))
      (zeroState 3)) from List.foldl_append ..,funext cvqcPrivate7_logicalSeed_phaseCCZ]
  have hGate : hMat = QAlgorithms.hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hMat,QAlgorithms.hadamard,Complex.ofReal_inv]
  rw [Instr.apply,hGate]
  exact TriorthogonalCCZ.phaseResourceColumn_finalH x

theorem terminalResourceState_ccz (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.ccz.physicalWires v+2) → RealCopyWireKey) (x : Qubits (PreparationTreeKind.ccz.resourceRows v)) :
    PreparationTreeKind.ccz.terminalResourceState v order π keys x =
      TriorthogonalCCZ.authenticatedMagicColumn (reportPerm v π) (PreparationTreeKind.ccz.terminalRegisterPads v keys)
        (PreparationTreeKind.ccz.resourceReportEquiv v x) := by
  let pads : RegisterKeys v 3 := PreparationTreeKind.ccz.terminalRegisterPads v keys
  let report : RegisterBasis v 3 := PreparationTreeKind.ccz.resourceReportEquiv v x
  change encodeRegister v 3 (reportPerm v π) pads
    (fun b (_ : Unit) => runLayer (PreparationTreeKind.ccz.logicalWord order) (zeroState 3) b) report () =
    TriorthogonalCCZ.authenticatedMagicColumn (reportPerm v π) pads report
  unfold TriorthogonalCCZ.authenticatedMagicColumn
  have hSeed : (fun (b : Qubits 3) (_ : Unit) => runLayer (PreparationTreeKind.ccz.logicalWord order) (zeroState 3) b) =
      (fun (b : Qubits 3) (_ : Unit) => (CCZInjection.magicState (b 0,b 1,b 2) : ℂ)) :=
    funext fun b => funext fun _ => logicalSeed_ccz order b
  exact congrArg (fun φ : Qubits 3 → Unit → ℂ => encodeRegister v 3 (reportPerm v π) pads φ report ()) hSeed

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalFourSuffix


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer NativeFixedTranscript Distillation

/-- The controller's context is assembled from the literal accepted bank
and order bits read from the same verifier tape. -/
def ProtocolFourRosterContextSpec (V : ClassicalVerifier) (offset bank context : Str → Str) : Prop :=
  ∀ lam C tape tr (perm : Str) (roster : List Str),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first := (offset x).length
    let view := V.view x tape tr
    offset x = unary first → bank view = tup [perm,tup roster] →
    context view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
      tup roster,perm,tup ((protocolDistillationOrderTable lam C first tape).map fun bit => [bit])]

def ProtocolFourRosterRouteSpec (V : ClassicalVerifier) (send fourSend check fourCheck : Str → Str) : Prop :=
  ∀ lam C tape tr i, let x := commonInput lam C
    let view := V.view x tape tr
    let r := protocolFourDistillationRounds lam C
    (i < r → send (tup [view,unary i]) = fourSend (tup [view,unary i])) ∧
    check (tup [view,unary i]) = if i < r then fourCheck (tup [view,unary i]) else [true]

/-- The terminal callback uses the original selected record and its
literal padded program on the original surviving leaf. -/
def ProtocolFourTerminalCallbacks (context bounds terminalSend terminalCommand : Str → Str) : Prop :=
  (∀ (W : ClassicalVerifier) (x tape : Str) (tr : Transcript)
    (depth v ambient gates reports : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str)
    (i : Fin (gadgetTerminalJobIndices jobs).length),
    let view := W.view x tape tr
    let job := (gadgetTerminalJobIndices jobs)[i]
    ∀ h : job < roster.length,
      context view = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
      bounds x = tup [unary ambient,unary gates,unary reports] →
      terminalSend (tup [view,unary i.val]) =
        terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),roster[job]'h])) ∧
  (∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement .cnotPair v base ambient sourceRounds plans)
    (keys : List Str) (hFirst : 0 < L.selected.length) (gates reports : ℕ),
    2*(3*7^v) ≤ gates →
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let selected := preparationSelectedRunBank .cnotPair v base L.first copies keys L.selected
    terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),tup selected]) =
      gadgetTerminalProgram v (gadgetTerminalFirstLeaf L hFirst) gates reports)

def ProtocolFourTerminalRoute (V : ClassicalVerifier) (send terminalSend : Str → Str) : Prop :=
  ∀ lam C tape tr i, let x := commonInput lam C
    let view := V.view x tape tr
    let first := protocolFourDistillationRounds lam C
    send (tup [view,unary (first+i)]) = terminalSend (tup [view,unary i])

/-- The original Four controls retained by the larger Section 10 and
Section 11 actors, on the same verifier tape and preparation prover. -/
def ProtocolOriginalFourSuffix (front V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset bank : Str → Str) : Prop :=
  ∃ reveal context bounds send check fourSend fourCheck terminalSend terminalCommand : Str → Str,
    ProtocolFourTypedCallbacks front context bounds fourSend fourCheck ∧
    ProtocolFourStageState front V reveal send check ∧
    ProtocolFourRosterRouteSpec V send fourSend check fourCheck ∧
    ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand ∧
    ProtocolFourTerminalRoute V send terminalSend ∧
    ProtocolFourRosterContextSpec V offset bank context ∧
    ProtocolSharedEvalFits V Pprep ∧
    (∀ lam C, let x := commonInput lam C
      V.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C ∧
      (Pprep lam C).steps.length = front.rounds x ∧
      bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) ∧
    (∀ lam C tape, let x := commonInput lam C
      reveal (tup [x,tape]) = protocolPreparationReveal lam C (offset x).length tape)

/-- The original routing switches from Four replies to the terminal
CNOT commands at the exact public roster clock. -/
theorem protocolFourRoute_of_dispatch {V : ClassicalVerifier} {send fourSend terminalSend check fourCheck : Str → Str}
    (h : ∀ lam C tape tr i, let x := commonInput lam C
      let view := V.view x tape tr
      let r := protocolFourDistillationRounds lam C
      send (tup [view,unary i]) = (if i < r then fourSend (tup [view,unary i]) else terminalSend (tup [view,unary (i-r)])) ∧
      check (tup [view,unary i]) = (if i < r then fourCheck (tup [view,unary i]) else [true])) :
    ProtocolFourRosterRouteSpec V send fourSend check fourCheck ∧ ProtocolFourTerminalRoute V send terminalSend := by
  constructor
  · intro lam C tape tr i x view r
    obtain ⟨hSend,hCheck⟩ := h lam C tape tr i
    exact ⟨fun hi => hSend.trans (if_pos hi),hCheck⟩
  · intro lam C tape tr i x view r
    have hs := (h lam C tape tr (r+i)).1
    change send (tup [view,unary (r+i)]) =
      (if r+i < r then fourSend (tup [view,unary (r+i)]) else terminalSend (tup [view,unary (r+i-r)])) at hs
    rw [if_neg (by omega),Nat.add_sub_cancel_left] at hs
    exact hs

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationBasicSeeds


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode MBQCPadWord
open scoped Classical

noncomputable section

private theorem cvqcPrivate9_encodeRegister_one_seed (v : ℕ) (π : Equiv.Perm (Positions v)) (pads : RegisterKeys v 1)
    (a : RegisterBasis v 1) (f : Bool → ℂ) :
    encodeRegister v 1 π pads (fun b (_ : Unit) => f (b 0)) a () =
      encrypt π (pads 0) (encodeWithTraps v (fun b (_ : Unit) => f b)) (a 0) () := by
  unfold encodeRegister
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simpa only [Equiv.funUnique,Equiv.piUnique_symm_apply,Fin.prod_univ_one,uniqueElim_const] using
    (cipherBasis_sum v π (pads 0) (a 0) f)

theorem terminalResourceState_zero (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.zero.physicalWires v+2) → RealCopyWireKey) (x : Qubits (PreparationTreeKind.zero.resourceRows v)) :
    let pads : RegisterKeys v 1 := PreparationTreeKind.zero.terminalRegisterPads v keys
    let report : RegisterBasis v 1 := PreparationTreeKind.zero.resourceReportEquiv v x
    PreparationTreeKind.zero.terminalResourceState v order π keys x = cipherBasis v (reportPerm v π) (pads 0) false (report 0) := by
  intro pads report
  let f : Bool → ℂ := Pi.single false 1
  change encodeRegister v 1 (reportPerm v π) pads (fun b (_ : Unit) => runLayer
    (PreparationTreeKind.zero.logicalWord order) (zeroState 1) b) report () = _
  have h : (fun (b : Qubits 1) (_ : Unit) => runLayer (PreparationTreeKind.zero.logicalWord order) (zeroState 1) b) =
      fun b _ => f (b 0) := funext fun b => funext fun _ => logicalSeed_zero order b
  rw [h,cvqcPrivate9_encodeRegister_one_seed]
  unfold cipherBasis
  congr 1

theorem terminalResourceState_plus (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.plus.physicalWires v+2) → RealCopyWireKey) (x : Qubits (PreparationTreeKind.plus.resourceRows v)) :
    let pads : RegisterKeys v 1 := PreparationTreeKind.plus.terminalRegisterPads v keys
    let report : RegisterBasis v 1 := PreparationTreeKind.plus.resourceReportEquiv v x
    PreparationTreeKind.plus.terminalResourceState v order π keys x =
      encrypt (reportPerm v π) (pads 0) (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false)) (report 0) () := by
  intro pads report
  change encodeRegister v 1 (reportPerm v π) pads (fun b (_ : Unit) => runLayer
    (PreparationTreeKind.plus.logicalWord order) (zeroState 1) b) report () = _
  have h : (fun (b : Qubits 1) (_ : Unit) => runLayer (PreparationTreeKind.plus.logicalWord order) (zeroState 1) b) =
      fun b _ => QAlgorithms.hadamard (b 0) false := by
    funext b u
    rw [logicalSeed_plus]
    cases b 0 <;> simp [equatorialState,QAlgorithms.hadamard]
  rw [h]
  exact cvqcPrivate9_encodeRegister_one_seed v (reportPerm v π) pads report (fun b => QAlgorithms.hadamard b false)

theorem terminalResourceState_hadamard (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.hadamard.physicalWires v+2) → RealCopyWireKey) (x : Qubits (PreparationTreeKind.hadamard.resourceRows v)) :
    let pads : RegisterKeys v 2 := PreparationTreeKind.hadamard.terminalRegisterPads v keys
    let report : RegisterBasis v 2 := PreparationTreeKind.hadamard.resourceReportEquiv v x
    PreparationTreeKind.hadamard.terminalResourceState v order π keys x =
      encryptedHadamardResource v (reportPerm v π) (pads 0) (pads 1) (report 0) (report 1) := by
  intro pads report
  exact (congrArg (fun f : QState 2 => indexedCipherColumn (reportPerm v π) pads f report)
    (funext (logicalSeed_hadamard order))).trans (indexedCipherColumn_pair (reportPerm v π) pads report Distillation.hadamardPair)

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationCNOTSeed


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation
open scoped Classical

noncomputable section

private theorem cvqcPrivate10_cnotGadgetPairWire_disjoint (order : Bool) (s t : GadgetSlot 2) (h : s ≠ t) :
    Disjoint (Set.range (cnotGadgetPairWire order t)) (Set.range (cnotGadgetPairWire order s)) := by
  refine Set.disjoint_left.mpr ?_
  rintro r ⟨i,hi⟩ ⟨j,hj⟩
  have hPair := ((gadgetEndpointLayout order).trans cnotGadgetEndpoints).injective (hj.trans hi.symm)
  exact h (congrArg Prod.fst hPair)

private theorem cvqcPrivate10_cnotGadgetPairWire_cover (order : Bool) (r : Fin (16*2)) :
    ∃ (s : GadgetSlot 2) (i : Fin 2), cnotGadgetPairWire order s i = r := by
  obtain ⟨⟨s,i⟩,hr⟩ := ((gadgetEndpointLayout order).trans cnotGadgetEndpoints).surjective r
  exact ⟨s,i,hr⟩

private theorem cvqcPrivate10_cnotSeed_zeroFactors (order : Bool) :
    let bank (j : Fin 16) := cnotGadgetPairWire order (cnotGadgetSlotOrder j)
    blockProduct bank (fun _ => zeroState 2) (fun _ => 1) = zeroState (16*2) := by
  intro bank
  funext x
  change (∏ j, zeroState 2 (x ∘ bank j)) * 1 = zeroState (16*2) x
  rw [mul_one]
  by_cases hx : x = (fun _ => false)
  · subst x
    simp [zeroState]
  · obtain ⟨r,hr⟩ : ∃ r, x r ≠ false := by simpa only [funext_iff,not_forall] using hx
    obtain ⟨s,i,hr'⟩ := cvqcPrivate10_cnotGadgetPairWire_cover order r
    obtain ⟨j,rfl⟩ := cnotGadgetSlotOrder.surjective s
    rw [zeroState,if_neg hx]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold zeroState
    apply if_neg
    intro he
    have ht := congrFun he i
    change x (cnotGadgetPairWire order (cnotGadgetSlotOrder j) i) = false at ht
    rw [hr'] at ht
    exact hr ht

theorem logicalSeed_cnotPair_epr (order : Bool) (x : Qubits (16*2)) :
    runLayer (PreparationTreeKind.cnotPair.logicalWord order) (zeroState (16*2)) x =
      ∏ s : GadgetSlot 2, epr (x (cnotGadgetPairWire order s 0)) (x (cnotGadgetPairWire order s 1)) := by
  let bank (j : Fin 16) := cnotGadgetPairWire order (cnotGadgetSlotOrder j)
  let EPR : Layered 2 := [[Instr.h 0,Instr.cnot 0 1 (by decide)]]
  have hDisjoint (i j : Fin 16) (h : i ≠ j) : Disjoint (Set.range (bank j)) (Set.range (bank i)) :=
    cvqcPrivate10_cnotGadgetPairWire_disjoint order _ _ (cnotGadgetSlotOrder.injective.ne h)
  rw [logicalWord_cnotPair]
  change runLayer ((List.finRange 16).flatMap fun i => (Steane.embedCircuit (bank i) EPR).flatten) (zeroState (16*2)) x = _
  rw [← cvqcPrivate10_cnotSeed_zeroFactors order,runLayer_blockProduct bank EPR (fun _ => 1) hDisjoint (fun _ _ _ => rfl)
    _ (List.nodup_finRange 16)]
  simp only [List.mem_finRange,if_true,blockProduct,mul_one]
  have hEPR (j : Fin 16) : runLayered EPR (zeroState 2) (x ∘ bank j) =
      epr (x (cnotGadgetPairWire order (cnotGadgetSlotOrder j) 0)) (x (cnotGadgetPairWire order (cnotGadgetSlotOrder j) 1)) :=
    logicalSeed_epr (x ∘ bank j)
  simp only [hEPR]
  exact cnotGadgetSlotOrder.prod_comp (fun s => epr (x (cnotGadgetPairWire order s 0)) (x (cnotGadgetPairWire order s 1)))

private theorem cvqcPrivate10_routedPairEndpoint (order member : Bool) (s : GadgetMemberSlot 2) (i : Fin 2) :
    cnotGadgetPairWire order (member,s) i =
      cnotGadgetEndpoints ((member,(memberSwapEndpoint (member ^^ order) (s,i)).1),(memberSwapEndpoint (member ^^ order) (s,i)).2) := by
  rcases s with ⟨layer,track,q⟩
  fin_cases i <;> rfl

/-- The sixteen original pairs factor into the two ordered routed members
consumed by the controlled CNOT preparation. -/
theorem logicalSeed_cnotPair (order : Bool) (x : Qubits (16*2)) :
    runLayer (PreparationTreeKind.cnotPair.logicalWord order) (zeroState (16*2)) x =
      ∏ member : Bool, bareRoutedMember 2 (member ^^ order) false
        (fun e => x (cnotGadgetEndpoints ((member,e.1),e.2))) := by
  rw [logicalSeed_cnotPair_epr,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro member _
  unfold bareRoutedMember
  apply Finset.prod_congr rfl
  intro s _
  rw [cvqcPrivate10_routedPairEndpoint,cvqcPrivate10_routedPairEndpoint]
  have h (a b : Bool) : epr a b = bellPairLogical a b := by
    cases a <;> cases b <;> simp [epr,bellPairLogical,Complex.ofReal_inv]
  simp [slotLogical,h]

theorem terminalResourceState_cnotPair (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.cnotPair.physicalWires v+2) → RealCopyWireKey)
    (x : Qubits (PreparationTreeKind.cnotPair.resourceRows v)) :
    let pads : RegisterKeys v (16*2) := PreparationTreeKind.cnotPair.terminalRegisterPads v keys
    let report : RegisterBasis v (16*2) := PreparationTreeKind.cnotPair.resourceReportEquiv v x
    PreparationTreeKind.cnotPair.terminalResourceState v order π keys x =
      ∏ member : Bool, indexedCipherColumn (reportPerm v π) (fun e : GadgetMemberEndpoint 2 => pads (cnotGadgetEndpoints ((member,e.1),e.2)))
        (bareRoutedMember 2 (member ^^ order) false)
        (fun e => report (cnotGadgetEndpoints ((member,e.1),e.2))) := by
  intro pads report
  let e : Bool × GadgetMemberEndpoint 2 ≃ Fin (16*2) := (Equiv.prodAssoc _ _ _).symm.trans cnotGadgetEndpoints
  let ψ (x : Qubits (16*2)) := runLayer (PreparationTreeKind.cnotPair.logicalWord order) (zeroState (16*2)) x
  change indexedCipherColumn (reportPerm v π) pads ψ report = _
  rw [← indexedCipherColumn_reindex e]
  have hSeed (b : Bool × GadgetMemberEndpoint 2 → Bool) :
      ψ (b ∘ e.symm) = ∏ member : Bool, bareRoutedMember 2 (member ^^ order) false (fun p => b (member,p)) := by
    unfold ψ
    rw [logicalSeed_cnotPair]
    apply Finset.prod_congr rfl
    intro member _
    congr 1
    funext p
    change b (e.symm (e (member,p))) = _
    rw [Equiv.symm_apply_apply]
  rw [funext hSeed,indexedCipherColumn_product]
  rfl

end

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGadgetTerminalHonest


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation GardenHose PauliBinary TriorthogonalCCZ
open scoped Classical Matrix

private abbrev cvqcPrivate11_GadgetRows (v : ℕ) := PreparationTreeKind.cnotPair.resourceRows v
private abbrev cvqcPrivate11_BasisWord (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate11_BasisKey (n : ℕ) := cvqcPrivate11_BasisWord n × cvqcPrivate11_BasisWord n

/-- The literal two-member terminal CNOT transports the physical root's
arbitrary Pauli mask, preserving any coherent amplitude on the unacted-on
ambient coordinates. -/
theorem gadgetTerminalEval_authenticated {v ambient : ℕ} (place : Fin (cvqcPrivate11_GadgetRows v) ↪ Fin ambient)
    (keys : RegisterKeys v 32) (bare : cvqcPrivate11_BasisWord (cvqcPrivate11_GadgetRows v) → ℂ) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range place → x j = y j) → η x = η y) :
    runLayered (gadgetTerminalEval v place).circ (fun x =>
      (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (x ∘ place)) * η x) =
      fun x => (wordPadMatrix (flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)) *ᵥ
        (bare ∘ (gadgetTerminalLayer v).pullback)) ((bitsEquiv _).symm (x ∘ place)) * η x := by
  funext x
  change Qubits ambient at x
  let u := (bitsEquiv (cvqcPrivate11_GadgetRows v)).symm (x ∘ place)
  let w := (bitsEquiv (cvqcPrivate11_GadgetRows v)) ((gadgetTerminalLayer v).pullback u)
  let y := Steane.replaceBits place x w
  let ψ (x : Qubits ambient) := (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare)
    ((bitsEquiv _).symm (x ∘ place)) * η x
  have hY : η y = η x := hη y x (fun i hi => Steane.replaceBits_outside _ _ _ _ hi)
  have hRead : y ∘ place = w := funext fun i => Steane.replaceBits_inside _ _ _ _
  change runLayered (gadgetTerminalCircuit v place) ψ x = _
  rw [gadgetTerminalCircuit_run]
  change (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (y ∘ place)) * η y = _
  rw [hY,hRead,Equiv.symm_apply_apply]
  have hFrame := congrFun ((gadgetTerminalLayer v).wordPad (flattenGadgetPacketKeys keys) bare) u
  change (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((gadgetTerminalLayer v).pullback u) =
    (wordPadMatrix ((gadgetTerminalLayer v).padUpdate (flattenGadgetPacketKeys keys)) *ᵥ
      (bare ∘ (gadgetTerminalLayer v).pullback)) u at hFrame
  rw [hFrame,gadgetTerminalPacketKeys_flat]

/-- The trap permutation commutes with the actual transversal terminal
CNOT. It changes the Pauli-free member chart without altering the public
physical command or its two controlled tracks. -/
theorem gadgetTerminalEval_honestPair {v ambient : ℕ} (place : Fin (cvqcPrivate11_GadgetRows v) ↪ Fin ambient)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) (keys : RegisterKeys v 32) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range place → x j = y j) → η x = η y) :
    let layout := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    let bare := gadgetWholePairPhysicalAmplitudes layout order false
    let issued := gadgetTerminalEval v place
    runLayered issued.circ (fun x =>
      (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (x ∘ place)) * η x) =
      fun x => (wordPadMatrix (flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)) *ᵥ
        (bare ∘ (gadgetTerminalLowerCNOT layout 0 1 (by decide)).pullback))
          ((bitsEquiv _).symm (x ∘ place)) * η x := by
  intro layout bare issued
  have h := gadgetTerminalEval_authenticated place keys bare η hη
  have hC : (gadgetTerminalLowerCNOT layout 0 1 (by decide)).pullback = (gadgetTerminalLayer v).pullback := by
    funext x
    exact gadgetTerminalLowerCNOT_permuteEndpoints (gadgetTerminalLayout v) π 0 1 (by decide) x
  change runLayered (gadgetTerminalEval v place).circ _ = _
  rw [h,hC]

/-- A whole ordered pair emerges as the two independently keyed
decorated controlled resources on their original member coordinates. -/
theorem gadgetTerminalEval_honestMemberProduct {v ambient : ℕ} (place : Fin (cvqcPrivate11_GadgetRows v) ↪ Fin ambient)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) (keys : RegisterKeys v 32) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range place → x j = y j) → η x = η y) :
    let layout := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    let bare := gadgetWholePairPhysicalAmplitudes layout order false
    let k := flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)
    runLayered (gadgetTerminalEval v place).circ (fun x =>
      (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (x ∘ place)) * η x) =
      fun x =>
        let word := (bitsEquiv _).symm (x ∘ place)
        (∏ m : Bool, wordGadgetMemberPad (splitGadgetMembers layout k.1 m) (splitGadgetMembers layout k.2 m)
          (gadgetMemberPhysicalAmplitudes (m ^^ order) false ∘ memberTerminalCnot 0 1)
          (splitGadgetMembers layout word m)) * η x := by
  intro layout bare k
  have hr := gadgetTerminalEval_honestPair place π order keys η hη
  refine hr.trans ?_
  funext x
  change Qubits ambient at x
  let word := (bitsEquiv (cvqcPrivate11_GadgetRows v)).symm (x ∘ place)
  let f := bare ∘ (gadgetTerminalLowerCNOT layout 0 1 (by decide)).pullback
  let g (b : Bool) : GadgetMemberBasis v 2 → ℂ :=
    gadgetMemberPhysicalAmplitudes (b ^^ order) false ∘ memberTerminalCnot 0 1
  have h (u : cvqcPrivate11_BasisWord (cvqcPrivate11_GadgetRows v)) : f u = ∏ b : Bool, g b (splitGadgetMembers layout u b) := by
    dsimp only [f,bare,g,Function.comp_apply]
    simp only [gadgetWholePairPhysical_memberFactors,splitGadgetMembers_terminal]
  exact congrArg (fun a : ℂ => a * η x) (wordPad_splitGadgetMembers layout k f g h word)

private theorem cvqcPrivate11_terminalMember_masks {v : ℕ} (π : Equiv.Perm (Fin (3*7^v)))
    (keys : RegisterKeys v 32) (m : Bool) :
    let layout := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    let p (e : GadgetMemberEndpoint 2) := keys (PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2))
    (splitGadgetMembers layout (flattenGadgetPacketKeys keys).1 m,
      splitGadgetMembers layout (flattenGadgetPacketKeys keys).2 m) =
    (nativeGadgetMemberBasis (PreparationTreeKind.reportPerm v π) (fun e => (p e).x),
      nativeGadgetMemberBasis (PreparationTreeKind.reportPerm v π) (fun e => (p e).z)) := by
  intro layout pads
  let e : Fin 32 × Fin (3*7^v) ≃ Fin (cvqcPrivate11_GadgetRows v) := finProdFinEquiv
  apply Prod.ext <;> funext ⟨p,j⟩
  · change flatTrapReport (keys (e.symm (e (PreparationTreeKind.cnotGadgetEndpoints ((m,p.1),p.2),π j))).1).x
      (e.symm (e (PreparationTreeKind.cnotGadgetEndpoints ((m,p.1),p.2),π j))).2 =
      flatTrapReport ((pads p).x ∘ PreparationTreeKind.reportPerm v π) j
    rw [Equiv.symm_apply_apply]
    unfold flatTrapReport PreparationTreeKind.reportPerm
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  · change flatTrapReport (keys (e.symm (e (PreparationTreeKind.cnotGadgetEndpoints ((m,p.1),p.2),π j))).1).z
      (e.symm (e (PreparationTreeKind.cnotGadgetEndpoints ((m,p.1),p.2),π j))).2 =
      flatTrapReport ((pads p).z ∘ PreparationTreeKind.reportPerm v π) j
    rw [Equiv.symm_apply_apply]
    unfold flatTrapReport PreparationTreeKind.reportPerm
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl

/-- The literal post-four-ary decoration gives both of the prepared
controlled resources in the indexed ciphertext chart used by Section 10
and Section 11, with the actual terminal key update built into the output. -/
theorem gadgetTerminalEval_honestIndexedPair {v ambient : ℕ} (place : Fin (cvqcPrivate11_GadgetRows v) ↪ Fin ambient)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) (keys : RegisterKeys v 32) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range place → x j = y j) → η x = η y) :
    let layout := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    let bare := gadgetWholePairPhysicalAmplitudes layout order false
    let final := gadgetTerminalPacketKeys keys
    runLayered (gadgetTerminalEval v place).circ (fun x =>
      (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (x ∘ place)) * η x) =
      fun x =>
        (∏ m : Bool, indexedCipherColumn (PreparationTreeKind.reportPerm v π)
          (fun e : GadgetMemberEndpoint 2 => final (PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2)))
          (decoratedRoutedMember (m ^^ order) 0 1)
          (fun e p => packetBit (x (place (gadgetTerminalLayout v (((m,e.1),e.2),finProdFinEquiv p)))))) * η x := by
  intro layout bare final
  refine (gadgetTerminalEval_honestMemberProduct place π order keys η hη).trans ?_
  funext x
  let word := (bitsEquiv (cvqcPrivate11_GadgetRows v)).symm (x ∘ place)
  apply congrArg (fun a : ℂ => a * η x)
  apply Finset.prod_congr rfl
  intro m _
  let pad (e : GadgetMemberEndpoint 2) := final (PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2))
  let a (e : GadgetMemberEndpoint 2) (p : Positions v) :=
    packetBit (x (place (gadgetTerminalLayout v (((m,e.1),e.2),finProdFinEquiv p))))
  have hWord : splitGadgetMembers layout word m =
      nativeGadgetMemberBasis (PreparationTreeKind.reportPerm v π) a := by
    funext ⟨e,j⟩
    change packetBit (x (place (gadgetTerminalLayout v (((m,e.1),e.2),π j)))) =
      packetBit (x (place (gadgetTerminalLayout v (((m,e.1),e.2),
        finProdFinEquiv (PreparationTreeKind.reportPerm v π (finProdFinEquiv.symm j))))))
    simp only [PreparationTreeKind.reportPerm,Equiv.trans_apply,Equiv.apply_symm_apply]
  have he := cvqcPrivate11_terminalMember_masks π final m
  change wordGadgetMemberPad (splitGadgetMembers layout (flattenGadgetPacketKeys final).1 m)
    (splitGadgetMembers layout (flattenGadgetPacketKeys final).2 m)
    (gadgetMemberPhysicalAmplitudes (m ^^ order) false ∘ memberTerminalCnot 0 1)
    (splitGadgetMembers layout word m) = indexedCipherColumn (PreparationTreeKind.reportPerm v π)
      pad (decoratedRoutedMember (m ^^ order) 0 1) a
  rw [show splitGadgetMembers layout (flattenGadgetPacketKeys final).1 m = _ from congrArg Prod.fst he,
    show splitGadgetMembers layout (flattenGadgetPacketKeys final).2 m = _ from congrArg Prod.snd he,
    hWord,indexedCipherColumn_decoratedRoutedMember (m ^^ order) 0 1 (by decide)]

/-- A genuine literal terminal decoration has one zero-padded raw report.
The accepted outcome is the same coherent ciphertext as the native
execution, with no further normalization or resampling. -/
theorem gadgetTerminalEval_rawReport {v ambient reports : ℕ} (place : Fin (cvqcPrivate11_GadgetRows v) ↪ Fin ambient)
    (x : Qubits ambient) :
    HonestSourceEval.evalReport (gadgetTerminalEval v place) reports x = 0 := rfl

end QSampVerif

end


