-- Prove2me | Definitions.hex_b4.hex_f4.Def_CVQC_FourState_013eab139e
-- name    : CVQC_FourState_013eab139e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:49:49.417968+00:00
-- url     : https://prove2.me/theorems/b4f49fc5-2e3a-5129-87b6-adad8487fe29
-- title:
--   Four Canonical Input
-- statement:
--   - **Four Canonical Input.** On every canonical ideal Bell and copy branch, the whole selected resource bank has the exact authenticated product that the original four-ary and CCZ stages read. The physical bank uses the private selected copy indices and the original serialized terminal key log.
--   - **Four Terminal Adaptive.** The literal ordered terminal gates preserve the full accepted Four branch mass, apply exactly the original CNOT decorations, and finish at the actual pre-CCZ controller clock.
--   - **Four Roster Adaptive Mass.** The exact literal accepted adaptive path for a strict original report array, including both the authenticated physical output state and the spent interpreter workspaces.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFourCanonicalInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourCanonicalInput.lean), [Lem_QSampVerif_ProtocolFourTerminalAdaptive](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourTerminalAdaptive.lean), [Lem_QSampVerif_ProtocolFourRosterAdaptiveMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourRosterAdaptiveMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourCanonicalInput.lean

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

import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_88.hex_a9.Def_CVQC_Protocol_cea349c3b0
import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourCanonicalInput


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open RSPMBQCSharedReplay MBQCSharedRecords MBQCRecordedCopy MBQCCopyOutputMarginal Distillation PauliBinary
open scoped Classical Matrix

noncomputable section

variable {r : ℕ} [NeZero r]

private theorem cvqcPrivate1_resourceOutputWires_at {I : Type*} {K total active n : ℕ}
    {width : I → ℕ} {rows kept : Fin K → ℕ} (take : Fin K ↪ I)
    (bank : ∀ i, Fin (width i) ↪ Fin n)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b)
    (localOut : ∀ j, Fin (rows j) ↪ Fin (width (take j)))
    (pick : ∀ j, Fin (kept j) ↪ Fin (rows j))
    (order : Fin total ≃ (j : Fin K) × Fin (rows j))
    (suborder : Fin active ≃ (j : Fin K) × Fin (kept j))
    (j : Fin K) (q : Fin (kept j)) :
    ((outputSubrows order suborder pick).trans (outputWires bank hSep take localOut order))
        (suborder.symm ⟨j,q⟩) = bank (take j) (localOut j (pick j q)) := by
  let f (a : (j : Fin K) × Fin (kept j)) :=
    (fun b : (j : Fin K) × Fin (rows j) => bank (take b.1) (localOut b.1 b.2))
      (order (order.symm ⟨a.1,pick a.1 a.2⟩))
  change f (suborder (suborder.symm ⟨j,q⟩)) = _
  rw [suborder.apply_symm_apply]
  unfold f
  rw [order.apply_symm_apply]

/-- On every canonical ideal Bell and copy branch, the whole selected
resource bank has the exact authenticated product that the original
four-ary and CCZ stages read. The physical bank uses the private selected
copy indices and the original serialized terminal key log. -/
theorem retainedRoster_compactDistillationInput (v depth bits base ambient : ℕ) (hv : 1 ≤ v)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    {K : ℕ} (leaf : Fin K ≃ PreparationRosterLeaf depth jobs)
    (V : ClassicalVerifier) (x keyTape mask : Str) (prior : Transcript) (hCap : 1 ≤ V.msgBound x)
    (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Str) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let log := rspTagLabelLog r axes labels
    let keys := rspMBQCKeyList log m keyTape
    let next := retainedNext plans keys mask V x
    let start := prior.length
    let originals := mbqcVerifierCopies 0 0 start plans
    ∀ (hM : m ≤ r*r)
      (_hModes : ∀ i : Fin m, ∃ choice : Fin 4,
        axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice)
      (_hCols : ∀ i : Fin copies.length, 0 < copies[i].2) (a : Path P 0 P.steps.length),
      let records := adaptiveRecords P next 0 P.steps.length a []
      let post := records.map Prod.snd
      let words := (List.range (originals.map MBQCVerifierCopy.terminalRounds).sum).map
        (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) originals keys mask V x (prior++post))
      let hKeys : (originals.map MBQCVerifierCopy.terminalRounds).sum ≤ words.length := by simp [words]
      let L (j : Fin K) := preparationRosterLeafPlacement v depth bits base ambient start π jobs tapes words
        hLen hData hKeys (leaf j).1
      let index (j : Fin K) := Fin.cast (preparationRosterLeafPlacement_count v depth bits base ambient start π jobs tapes
        words hLen hData hKeys (leaf j).1).symm (leaf j).2
      let selected := leaf.toEmbedding.trans (preparationRosterCopyEmbedding v depth bits base ambient start π jobs tapes
        words hLen hData hKeys)
      let kind (j : Fin K) := jobs[(leaf j).1]
      let privateOrder (j : Fin K) := (preparationRunTapeFromWord (kind j) depth bits
        (tapes[(leaf j).1.val]'(hLen ▸ (leaf j).1.isLt))).order
      let gates (j : Fin K) := (kind j).preparationSlots v π (privateOrder j)
      let hPlan (j : Fin K) : planAt plans (selected j) = fixedGateSlotCopyPlan (gates j) none :=
        preparationRosterCopyEmbedding_plan v depth bits base ambient start π jobs tapes words hLen hData hKeys (leaf j)
      let hD (j : Fin K) : copies[selected j] = (fixedGateSlotCopyPlan (gates j) none).dimensions :=
        (dimensions_at plans (selected j)).trans (congrArg MBQCCopyPlan.dimensions (hPlan j))
      let hRows (j : Fin K) : (kind j).physicalWires v+2 = copies[selected j].1 := by rw [hD]; rfl
      let localOut (j : Fin K) := terminalAddress copies[selected j]
        (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
      let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
      let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
      let pick (j : Fin K) := ((kind j).resourceEmbedding v).trans (finCongr (hRows j)).toEmbedding
      ∀ {total active : ℕ} (order : Fin total ≃ (j : Fin K) × Fin copies[selected j].1)
        (suborder : Fin active ≃ (j : Fin K) × Fin ((kind j).resourceRows v)),
        let out := (outputSubrows order suborder pick).trans (outputWires bank hSep selected localOut order)
        let cipher (j : Fin K) : QState ((kind j).resourceRows v) :=
          (wordPadMatrix (terminalDistillationLeaves ((L j).distillationBank words) (index j).val) *ᵥ
            (kind j).plainResourceColumn v (privateOrder j) π) ∘ (bitsEquiv _).symm
        let result := outputProduct suborder cipher
        let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
        let final := (adaptivePath P next 0 P.steps.length a [] initial).2
        (referenceMarginal out (Matrix.vecMulVec final (star final)) =
          (bornWeight final : ℂ) • Matrix.vecMulVec result (star result)) ∧
        ∀ (j : Fin K) (q : Fin ((kind j).resourceRows v)),
          ((L j).wire (index j) q).val = base+(out (suborder.symm ⟨j,q⟩)).val ∧
          (out (suborder.symm ⟨j,q⟩)).val < m := by
  intro plans copies m P log keys next start originals hM hModes hCols a records post words hKeys L index selected kind
    privateOrder gates hPlan hD hRows localOut bank hSep pick total active order suborder out cipher result initial final
  have hRecords : records = placedRecords bank (MBQCSharedRecords.jobs copies (replay plans 0 keys mask V x post)) :=
    retainedNext_compact_fullRecords plans keys mask V x hCap hCols a
  have hInitial : initial = TrapCopy.wireProduct (inputKet (n := P.n) plans keys) :=
    (retainedTagLog_compactInput plans hM keyTape axes labels hModes).1
  let original (j : Fin K) : QState ((kind j).resourceRows v) :=
    (kind j).terminalResourceState v (privateOrder j) π
      (fun q => (replay plans 0 keys mask V x post (selected j)).outputKey copies[selected j].2 q.val)
  have hCipher (j : Fin K) : original j = cipher j := by
    funext u
    let i := (L j).compactCopyIndex (index j)
    have hIndex : selected j = i := rfl
    have hReplay : replay plans start keys mask V x (prior++post) i =
        replay plans 0 keys mask V x post (selected j) := by
      rw [hIndex]
      exact replay_append plans keys mask V x prior post i
    have hLeaf := (L j).terminalResourceState_distillationBank keys mask V x (prior++post) (index j)
      (privateOrder j) π ((bitsEquiv _).symm u)
    rw [Equiv.apply_symm_apply] at hLeaf
    rw [hReplay] at hLeaf
    exact hLeaf
  have hOld := preparationRoster_compactAuthenticatedOutput v depth bits base ambient start hv π jobs tapes words
    hLen hData hKeys leaf keys mask V x next [] order suborder P.steps.length a hRecords
  change referenceMarginal out (Matrix.vecMulVec
    (adaptivePath P next 0 P.steps.length a [] (TrapCopy.wireProduct (inputKet (n := P.n) plans keys))).2
    (star (adaptivePath P next 0 P.steps.length a [] (TrapCopy.wireProduct (inputKet (n := P.n) plans keys))).2)) =
      (bornWeight (adaptivePath P next 0 P.steps.length a [] (TrapCopy.wireProduct (inputKet (n := P.n) plans keys))).2 : ℂ) •
        Matrix.vecMulVec (outputProduct suborder original) (star (outputProduct suborder original)) at hOld
  rw [← hInitial,funext hCipher] at hOld
  refine ⟨hOld,fun j q => ?_⟩
  have hWire : out (suborder.symm ⟨j,q⟩) = bank (selected j) (localOut j (pick j q)) :=
    cvqcPrivate1_resourceOutputWires_at selected bank hSep localOut pick order suborder j q
  have hPhysical : ((L j).wire (index j) q).val = base+(out (suborder.symm ⟨j,q⟩)).val := by
    rw [hWire]
    exact (L j).wire_eq_compactTerminal (index j) q (hCols (selected j)) (pick j q) rfl
  refine ⟨hPhysical,?_⟩
  let p := originals[(L j).copyIndex (index j)]
  have hFit := ((L j).fits (L j).selected[index j] (List.getElem_mem (index j).isLt)).choose_spec
  have hLocal : ((L j).wire (index j) q).val < base+p.layout.firstVertex+p.layout.columns*p.layout.rows :=
    (preparationResourceWire_interval (kind j) v base p hFit.1 hFit.2 q).2
  have hRange : p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ m :=
    (mbqcVerifierCopies_bounded start plans p (List.getElem_mem ((L j).copyIndex (index j)).isLt)).1
  omega

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourTerminalAdaptive


set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeRoundSerializer NativeProgramEncoding
open Distillation NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical

namespace FourRosterReplay

/-- The literal ordered terminal gates preserve the full accepted Four
branch mass, apply exactly the original CNOT decorations, and finish at
the actual pre-CCZ controller clock. -/
theorem original_terminalAdaptivePath {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V : ClassicalVerifier} {context bounds send terminalSend terminalCommand : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hCB : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hRoute : ProtocolFourTerminalRoute V send terminalSend) (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript) (ψ : QState (Pprep lam C).n)
    {v depth bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (hJobs : jobs = protocolPreparationJobs lam C)
    (hRounds : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hg : 2*(3*7^v) ≤ protocolFourGateSlots lam C)
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let first := rounds jobs depth
    let count := (gadgetTerminalJobIndices jobs).length
    let total := protocolFourAndGadgetRounds lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total
    let hClock : first+count = total := congrArg₂ Nat.add hRounds (congrArg (fun js => (gadgetTerminalJobIndices js).length) hJobs)
    let words := sharedEvalReplyWords M P gates reports total first count hClock.le
    let work := total*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let record (i : Fin count) := R.gadgetSharedRecord i hg
    let replies : Fin count → Qubits reports := fun _ _ => false
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let final := past ++ (adaptiveRecords full next (P.steps.length+first) count (words.symm replies) past).map Prod.snd
    past.length = start+first →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    (∀ t ≤ total, first ≤ t → ∀ q : Transcript, q.length = start+t → q.take (start+first) = past →
      V.output (V.view x tape q) = some [] ∧
        V.next (V.view x tape q) = (if t < total then send (tup [V.view x tape q,unary t]) else [])) →
    ∀ (carried : Qubits full.n), (∀ j, j.val < P.n → carried j = false) →
    let initial : QState full.n := appendZeroState ψ work ∘ xorBits carried
    (∀ i : Fin count, (sharedEvalPlacement M P gates reports total ⟨first+i.val,by
      have hi := i.isLt; omega⟩).WorkspaceZero M.toTM2ComputableAux initial) →
    let leaf := adaptivePath full next (P.steps.length+first) count (words.symm replies) past initial
    leaf.1 = final ∧ leaf.1.length = start+total ∧
    V.output (V.view x tape leaf.1) = some [] ∧ V.next (V.view x tape leaf.1) = [] ∧
    bornWeight leaf.2 = bornWeight ψ ∧
    ∃ mask : Qubits full.n, (∀ j, j.val < P.n → mask j = false) ∧
      leaf.2 = appendZeroState ((List.ofFn record).foldl sharedEvalCoreStep ψ) work ∘ xorBits mask := by
  intro x cut start first count total gates reports P full hClock words work record replies next final hPast hCtx hCont
    carried hMask initial hClean leaf
  let index (i : Fin count) : Fin total := ⟨first+i.val,by have hi := i.isLt; omega⟩
  have hTrace : final.length = past.length+count ∧
      ∀ i : Fin count, (final[past.length+i.val]?).map Prod.snd = some (List.ofFn (replies i)) :=
    sharedEvalReplyWords_terminal M P gates reports total next first count hClock.le past replies
  have hLen : final.length = start+total := by rw [hTrace.1,hPast,Nat.add_assoc,hClock]
  have hTake : final.take (start+first) = past := by rw [← hPast]; exact List.take_append_length
  have hNext (i : Fin count) : next (final.take (past.length+i.val)) =
      evalProgram P.n gates reports (record i).circuit (record i).dataFits := by
    let q := final.take (past.length+i.val)
    have hLenQ : q.length = start+(first+i.val) := by
      change (final.take (past.length+i.val)).length = _
      rw [List.length_take,Nat.min_eq_left (by have := hTrace.1; have := i.isLt; omega),hPast,Nat.add_assoc]
    have hTakeQ : q.take (start+first) = past := by
      change (final.take (past.length+i.val)).take (start+first) = _
      rw [List.take_take,Nat.min_eq_left (by omega),hTake]
    have hCutStart : cut ≤ start := Nat.le_succ cut
    have hTakeCut : q.take cut = past.take cut := by
      exact (List.take_take.trans (congrArg (fun n => q.take n) (Nat.min_eq_left (show cut ≤ start+first by omega)))).symm.trans
        (congrArg (List.take cut) hTakeQ)
    have hEarly : first+i.val < total := (index i).isLt
    have hSend := (hCont (first+i.val) hEarly.le (Nat.le_add_right ..) q hLenQ hTakeQ).2
    change V.next (V.view x tape q) = _ at hSend
    rw [if_pos hEarly,show first+i.val = protocolFourDistillationRounds lam C+i.val from congrArg (·+i.val) hRounds,
      hRoute lam C tape q i.val] at hSend
    have hc := R.terminalSend_eq hCB x tape q i (hCtx q (by omega) hTakeCut) hBounds hg
    change next q = _
    change (V.next (V.view x tape q)).take (V.msgBound x) = _
    rw [hSend,hc]
    exact hFit.takeProgram lam C (record i).circuit (record i).dataFits
  let native := List.ofFn fun i => (index i,record i)
  have hRecords := sharedEvalAdaptiveRecords_of_next M P gates reports total next first count hClock.le past replies record
    (fun _ => rfl) hNext
  have hOrder : native.Pairwise (fun a b => a.1 < b.1) := List.pairwise_ofFn.mpr
    (fun _ _ h => Nat.add_lt_add_left h first)
  have hReady : ∀ r ∈ native, (sharedEvalPlacement M P gates reports total r.1).WorkspaceZero M.toTM2ComputableAux initial := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hClean i
  obtain ⟨hHistory,mask,hCore,hState⟩ := sharedEvalAdaptivePath_coreState M P gates reports total next
    (P.steps.length+first) count (words.symm replies) past ψ carried hMask native hRecords hOrder hReady hDecode
  have hLeaf : leaf.1 = final := hHistory.trans (congrArg (fun ls => past++ls.map Prod.snd) hRecords.symm)
  have hMap : native.map Prod.snd = List.ofFn record := by rw [List.map_ofFn]; rfl
  have hFold : native.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ =
      (List.ofFn record).foldl sharedEvalCoreStep ψ := by
    rw [← hMap,List.foldl_map]
  have hOut : leaf.2 = appendZeroState ((List.ofFn record).foldl sharedEvalCoreStep ψ) work ∘ xorBits mask :=
    hState.trans (congrArg (fun out : QState P.n => appendZeroState out work ∘ xorBits mask) hFold)
  have hEnd := hCont total le_rfl (by omega) final hLen hTake
  have hStop : V.next (V.view x tape final) = [] := by rw [hEnd.2,if_neg (lt_irrefl _)]
  have hMass : bornWeight leaf.2 = bornWeight ψ := by
    let out := (List.ofFn record).foldl sharedEvalCoreStep ψ
    have hWeight : bornWeight (appendZeroState out work ∘ xorBits mask) = bornWeight (appendZeroState out work) :=
      Equiv.sum_comp (xorMask_involutive mask).toPerm (fun u => ‖appendZeroState out work u‖^2)
    exact (congrArg bornWeight hOut).trans (hWeight.trans ((appendZeroState_bornWeight _ _).trans (R.terminalCoreFold hg ψ).2))
  exact ⟨hLeaf,hLeaf ▸ hLen,hLeaf ▸ hEnd.1,hLeaf ▸ hStop,hMass,mask,hCore,hOut⟩

end FourRosterReplay

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourRosterAdaptiveMass


set_option autoImplicit false
set_option maxRecDepth 9300
set_option maxHeartbeats 7700000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeProgramEncoding
open Distillation NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical

/-- The exact literal accepted adaptive path for a strict original
report array, including both the authenticated physical output state
and the spent interpreter workspaces. -/
theorem original_fourAndDecoration_path {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTCB : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTRoute : ProtocolFourTerminalRoute V send terminalSend) (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    {v depth bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (hJobs : jobs = protocolPreparationJobs lam C)
    (hRounds : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hg : 2*(3*7^v) ≤ protocolFourGateSlots lam C)
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (ψ : QState (Pprep lam C).n) (raw : R.StrictReportArray) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let total := protocolFourAndGadgetRounds lam C
    let N := rounds jobs depth
    let G := (gadgetTerminalJobIndices jobs).length
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total
    let hTotal : N+G = total := congrArg₂ Nat.add hRounds (congrArg (fun js => (gadgetTerminalJobIndices js).length) hJobs)
    let hFourFit : 0+N ≤ total := by omega
    let wFour := sharedEvalReplyWords M P gates reports total 0 N hFourFit
    let wTail := sharedEvalReplyWords M P gates reports total N G hTotal.le
    let rows := fun i : Fin N => R.physical i (raw.val i) (raw.property i)
    let padded := fun i : Fin N => (rows i).shared.reply
    let pathFour := wFour.symm padded
    let pathTail := wTail.symm (fun _ _ => false)
    let path := appendPath full (P.steps.length+0) N G pathFour pathTail
    let work := total*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let initial : QState full.n := appendZeroState ψ work
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let decide (tr : Transcript) := V.output (V.view x tape tr)
    let leaf := adaptivePath full next (P.steps.length+0) (N+G) path past initial
    let out := (List.ofFn rows).foldl FourPhysicalRecord.project ψ
    let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep out
    P.steps.length = start → past.length = P.steps.length →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    leaf.1.length = start+total ∧ decide leaf.1 = some [] ∧ bornWeight leaf.2 = bornWeight out ∧
      (∃ mask : Qubits full.n, (∀ j, j.val < P.n → mask j = false) ∧
        leaf.2 = appendZeroState decorated work ∘ xorBits mask) ∧
      past <+: leaf.1 ∧ ∀ i : Fin N, (leaf.1[past.length+i.val]?).map Prod.snd = some (List.ofFn (padded i)) := by
  intro x cut start total N G gates reports P full hTotal hFourFit wFour wTail rows padded pathFour pathTail path work initial
    next decide leaf out decorated hClock hPastLen hFront hContext
  let first := adaptivePath full next (P.steps.length+0) N pathFour past initial
  let hist := past ++ (adaptiveRecords full next (P.steps.length+0) N pathFour past).map Prod.snd
  obtain ⟨hHist,_,⟨carried,hCore,hCarried⟩,hContinue⟩ := R.original_adaptivePath M hCB hState hRoute hFit lam C tape past ψ
    hRounds hBounds raw.val raw.property hDecode hClock hPastLen hFront hContext
  change first.1 = hist at hHist
  have hFirstLen : hist.length = start+N := by
    have hLen := (sharedEvalReplyWords_terminal M P gates reports total next 0 N hFourFit past padded).1
    change hist.length = past.length+N at hLen
    exact hLen.trans (congrArg (·+N) (hPastLen.trans hClock))
  have hPrefix : hist.take start = past := by rw [← hClock,← hPastLen]; exact List.take_append_length
  have hCut : hist.take cut = past.take cut := by
    exact ((List.take_take).trans (congrArg (fun n => hist.take n) (Nat.min_eq_left (Nat.le_succ cut)))).symm.trans
      (congrArg (List.take cut) hPrefix)
  let carriedState : QState full.n := appendZeroState out work ∘ xorBits carried
  change first.2 = carriedState at hCarried
  have hTailContext (q : Transcript) (hq : cut ≤ q.length) (he : q.take cut = hist.take cut) :
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys :=
    hContext q hq (he.trans hCut)
  have hClean (i : Fin G) : (sharedEvalPlacement M P gates reports total ⟨N+i.val,by have := i.isLt; omega⟩).WorkspaceZero
      M.toTM2ComputableAux carriedState := by
    let j : Fin total := ⟨N+i.val,by have := i.isLt; omega⟩
    have hBefore : N ≤ j.val := Nat.le_add_right ..
    have h := sharedEvalWorkspace_after_four M P gates reports total N next past ψ j hBefore pathFour
    change (sharedEvalPlacement M P gates reports total j).WorkspaceZero M.toTM2ComputableAux first.2 at h
    exact hCarried ▸ h
  have hTail := R.original_terminalAdaptivePath M hTCB hTRoute hFit lam C tape hist out hJobs hRounds hBounds hg hDecode
    hFirstLen hTailContext hContinue carried hCore hClean
  let second := adaptivePath full next (P.steps.length+N) G pathTail hist carriedState
  have hJoined : leaf = second :=
    (adaptivePath_appendPath full next (P.steps.length+0) N G pathFour pathTail past initial).trans
      (congrArg₂ (adaptivePath full next (P.steps.length+N) G pathTail) hHist hCarried)
  have hAccept : decide second.1 = some [] := hTail.2.2.1
  have hm : bornWeight second.2 = bornWeight out := hTail.2.2.2.2.1
  have hLength : second.1.length = start+total := hTail.2.1
  obtain ⟨mask,hMask,hDecorated⟩ := hTail.2.2.2.2.2
  refine ⟨congrArg (fun a : Transcript × QState full.n => a.1.length) hJoined |>.trans hLength,
    (congrArg (fun a : Transcript × QState full.n => decide a.1) hJoined).trans hAccept,
    (congrArg (fun a : Transcript × QState full.n => bornWeight a.2) hJoined).trans hm,
    ⟨mask,hMask,(congrArg (fun a : Transcript × QState full.n => a.2) hJoined).trans hDecorated⟩,?_⟩
  have hLog : second.1 = hist ++ (adaptiveRecords full next (P.steps.length+N) G pathTail hist).map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay full next (P.steps.length+N) G pathTail hist carriedState)
  have hWords : hist.length = past.length+N ∧ ∀ i : Fin N,
      (hist[past.length+i.val]?).map Prod.snd = some (List.ofFn (padded i)) :=
    sharedEvalReplyWords_terminal M P gates reports total next 0 N hFourFit past padded
  rw [congrArg Prod.fst hJoined,hLog]
  refine ⟨(List.prefix_append _ _ : past <+: hist).trans (List.prefix_append _ _),?_⟩
  intro i
  rw [List.getElem?_append_left (by rw [hWords.1]; exact Nat.add_lt_add_left i.isLt _)]
  exact hWords.2 i

/-- The verifier accepts the complete original Four and decoration
suffix with at least the entire incoming honest authenticated mass. The
probability is for the literal adaptive prover on the original tape. -/
theorem original_fourAndDecoration_mass {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTCB : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTRoute : ProtocolFourTerminalRoute V send terminalSend) (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    {v depth bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (hJobs : jobs = protocolPreparationJobs lam C)
    (hRounds : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hg : 2*(3*7^v) ≤ protocolFourGateSlots lam C)
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (ref : ({i : Fin (Pprep lam C).n // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let total := protocolFourAndGadgetRounds lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    let work := total*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let decide (tr : Transcript) := V.output (V.view x tape tr)
    P.steps.length = start → past.length = P.steps.length →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    bornWeight ψ ≤ runFrom (adaptiveParty next decide) full (some []) (P.steps.length+0) total past (appendZeroState ψ work) := by
  intro x cut start total gates reports P full ψ work next decide hClock hPastLen hFront hContext
  let N := rounds jobs depth
  let G := (gadgetTerminalJobIndices jobs).length
  have hTotal : N+G = total := congrArg₂ Nat.add hRounds (congrArg (fun js => (gadgetTerminalJobIndices js).length) hJobs)
  have hFourFit : 0+N ≤ total := by omega
  let wFour := sharedEvalReplyWords M P gates reports total 0 N hFourFit
  let wTail := sharedEvalReplyWords M P gates reports total N G hTotal.le
  let rows (raw : R.StrictReportArray) (i : Fin N) := R.physical i (raw.val i) (raw.property i)
  let padded (raw : R.StrictReportArray) (i : Fin N) : Qubits reports := (rows raw i).shared.reply
  let pathFour (raw : R.StrictReportArray) := wFour.symm (padded raw)
  let pathTail := wTail.symm (fun _ _ => false)
  let path (raw : R.StrictReportArray) := appendPath full (P.steps.length+0) N G (pathFour raw) pathTail
  have hInj : Function.Injective path := by
    intro a b h
    have hb : padded a = padded b := wFour.symm.injective (appendPath_head h)
    apply Subtype.ext
    funext i
    exact fourSharedReport_injective (R.slots _).2 (congrFun hb i)
  let initial : QState full.n := appendZeroState ψ work
  let mass (a : Path full (P.steps.length+0) (N+G)) :=
    let leaf := adaptivePath full next (P.steps.length+0) (N+G) a past initial
    if decide leaf.1 = some [] then bornWeight leaf.2 else 0
  have hPathMass (raw : R.StrictReportArray) :
      mass (path raw) = bornWeight ((List.ofFn (rows raw)).foldl FourPhysicalRecord.project ψ) := by
    obtain ⟨_,hAccept,hWeight,_⟩ := R.original_fourAndDecoration_path M hCB hState hRoute hTCB hTRoute hFit
      lam C tape past hJobs hRounds hBounds hg hDecode ψ raw hClock hPastLen hFront hContext
    let leaf := adaptivePath full next (P.steps.length+0) (N+G) (path raw) past initial
    change decide leaf.1 = some [] at hAccept
    change (if decide leaf.1 = some [] then bornWeight leaf.2 else 0) = _
    rw [if_pos hAccept]
    exact hWeight
  have hSum : (∑ a : Path full (P.steps.length+0) (N+G), mass a) ≤
      runFrom (adaptiveParty next decide) full (some []) (P.steps.length+0) total past initial := by
    have hr := runFrom_eq_adaptivePaths full next decide (some []) (P.steps.length+0) (N+G) past initial
    exact hr.symm.le.trans_eq (congrArg (fun n => runFrom (adaptiveParty next decide) full (some []) (P.steps.length+0) n past initial) hTotal)
  calc
    bornWeight ψ = ∑ raw : R.StrictReportArray, bornWeight ((List.ofFn (rows raw)).foldl FourPhysicalRecord.project ψ) :=
      (R.chronological_strict_mass ref).symm
    _ = ∑ raw : R.StrictReportArray, mass (path raw) := Finset.sum_congr rfl (fun raw _ => (hPathMass raw).symm)
    _ = ∑ a ∈ Finset.univ.image path, mass a := (Finset.sum_image (fun a _ b _ h => hInj h)).symm
    _ ≤ ∑ a : Path full (P.steps.length+0) (N+G), mass a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro a _ _
      dsimp only [mass]
      exact ite_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) le_rfl
    _ ≤ _ := hSum

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end


