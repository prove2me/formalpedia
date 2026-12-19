-- Prove2me | Definitions.hex_af.hex_0a.Def_CVQC_Protocol_04852b4483
-- name    : CVQC_Protocol_04852b4483
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:33:16.412842+00:00
-- url     : https://prove2.me/theorems/af0ae7df-91a1-5141-b25a-2c7442da84ca
-- title:
--   Canonical Four Forest
-- statement:
--   - **Canonical Four Forest.** The selected column forest is the exact compact copy branch placed on the original core. This includes all original CCZ leaves, with the same private selected order and serialized terminal pads.
--   - **Canonical Recorded Keys.** The actual accepted history attached to a canonical copy path has exactly its serialized terminal key bank and the original copy offset. The extra disclosure reply is empty and does not alter any replay bit.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCanonicalFourForest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCanonicalFourForest.lean), [Lem_QSampVerif_ProtocolCanonicalRecordedKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCanonicalRecordedKeys.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCanonicalFourForest.lean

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

import Definitions.hex_b4.hex_f4.Def_CVQC_FourState_013eab139e
import Definitions.hex_4c.hex_ce.Def_CVQC_FourState_60c1695536
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c
import Definitions.hex_8b.hex_82.Def_CVQC_Cryptography_2682625586
import Definitions.hex_aa.hex_fb.Def_CVQC_Protocol_f4cba93cb0
import Definitions.hex_76.hex_f5.Def_CVQC_Protocol_104d6cff90
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCanonicalFourForest


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open RSPMBQCSharedReplay MBQCSharedRecords MBQCRecordedCopy MBQCCopyOutputMarginal Distillation PauliBinary
open scoped Classical Matrix

noncomputable section

variable {r : ℕ} [NeZero r]

attribute [local irreducible] NativeFixedTranscript.Path Fintype.equivFin

/-- The selected column forest is the exact compact copy branch placed
on the original core. This includes all original CCZ leaves, with the
same private selected order and serialized terminal pads. -/
theorem retainedRoster_compactForestInput (v depth bits base ambient gates reports : ℕ) (hv : 1 ≤ v)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hSlots : ∀ kind : PreparationTreeKind, 6*kind.resourceRows v ≤ gates ∧ 3*kind.resourceRows v ≤ reports)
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
      let R : FourRosterReplay v depth bits base ambient start gates reports π jobs tapes words :=
        ⟨hLen,hData,hKeys,fun _ hw => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw; exact le_rfl,hSlots⟩
      let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
      let final := (adaptivePath P next 0 P.steps.length a [] initial).2
      ∀ (place : Fin P.n ↪ Fin ambient)
        (_hPlace : ∀ i : Fin P.n, i.val < m → (place i).val = base+i.val),
        ∃ ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ,
          placeZeroSpectators place final = fourForestState R.originalWirePlacement R.originalColumns ref := by
  intro plans copies m P log keys next start originals hM hModes hCols a records post words hKeys R initial final place hPlace
  let leaf := (Fintype.equivFin (PreparationRosterLeaf depth jobs)).symm
  let K := Fintype.card (PreparationRosterLeaf depth jobs)
  let selected := leaf.toEmbedding.trans (preparationRosterCopyEmbedding v depth bits base ambient start π jobs tapes
    words hLen hData hKeys)
  let kind (l : Fin K) := jobs[(leaf l).1]
  let order := (Fintype.equivFin ((l : Fin K) × Fin copies[selected l].1)).symm
  let suborder := (Fintype.equivFin ((l : Fin K) × Fin ((kind l).resourceRows v))).symm
  let L (l : Fin K) := preparationRosterLeafPlacement v depth bits base ambient start π jobs tapes words
    hLen hData hKeys (leaf l).1
  let index (l : Fin K) := Fin.cast (preparationRosterLeafPlacement_count v depth bits base ambient start π jobs tapes
    words hLen hData hKeys (leaf l).1).symm (leaf l).2
  let privateOrder (l : Fin K) := (preparationRunTapeFromWord (kind l) depth bits
    (tapes[(leaf l).1.val]'(hLen ▸ (leaf l).1.isLt))).order
  let sourceGates (l : Fin K) := (kind l).preparationSlots v π (privateOrder l)
  have hPlan (l : Fin K) : planAt plans (selected l) = fixedGateSlotCopyPlan (sourceGates l) none :=
    preparationRosterCopyEmbedding_plan v depth bits base ambient start π jobs tapes words hLen hData hKeys (leaf l)
  have hD (l : Fin K) : copies[selected l] = (fixedGateSlotCopyPlan (sourceGates l) none).dimensions :=
    (dimensions_at plans (selected l)).trans (congrArg MBQCCopyPlan.dimensions (hPlan l))
  have hRows (l : Fin K) : (kind l).physicalWires v+2 = copies[selected l].1 := by rw [hD]; rfl
  let localOut (l : Fin K) := terminalAddress copies[selected l]
    (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
  let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
  let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
  let pick (l : Fin K) := ((kind l).resourceEmbedding v).trans (finCongr (hRows l)).toEmbedding
  let out := (outputSubrows order suborder pick).trans (outputWires bank hSep selected localOut order)
  let cipher (l : Fin K) : QState ((kind l).resourceRows v) :=
    (wordPadMatrix (terminalDistillationLeaves ((L l).distillationBank words) (index l).val) *ᵥ
      (kind l).plainResourceColumn v (privateOrder l) π) ∘ (bitsEquiv _).symm
  have hSelected :
      (referenceMarginal out (Matrix.vecMulVec final (star final)) =
        (bornWeight final : ℂ) • Matrix.vecMulVec (outputProduct suborder cipher) (star (outputProduct suborder cipher))) ∧
      ∀ (l : Fin K) (q : Fin ((kind l).resourceRows v)),
        ((L l).wire (index l) q).val = base+(out (suborder.symm ⟨l,q⟩)).val ∧ (out (suborder.symm ⟨l,q⟩)).val < m :=
    retainedRoster_compactDistillationInput v depth bits base ambient hv π jobs tapes
      hLen hData leaf V x keyTape mask prior hCap axes labels hM hModes hCols a order suborder
  obtain ⟨hMarginal,hAddress⟩ := hSelected
  let ket := outputProduct suborder (fun l => R.originalColumns (leaf l).1 (leaf l).2 ∘ (bitsEquiv _).symm)
  have hCipher (l : Fin K) : cipher l = R.originalColumns (leaf l).1 (leaf l).2 ∘ (bitsEquiv _).symm := by
    have hNode : (index l).val = (leaf l).2.val := rfl
    have hSecret : R.originalJobSecret (leaf l).1 = privateOrder l := by
      unfold FourRosterReplay.originalJobSecret FourRosterReplay.secrets privateOrder preparationRunTapeFromWord
      exact List.getElem_map (fun w : Str => w.getD 0 false) (l := tapes) (i := (leaf l).1.val)
    unfold cipher FourRosterReplay.originalColumns FourRosterReplay.originalLeafPads
    rw [hNode,hSecret]
  have hKets : outputProduct suborder cipher = ket := congrArg (outputProduct suborder) (funext hCipher)
  rw [hKets] at hMarginal
  have hOn (l : Fin K) (q : Fin ((kind l).resourceRows v)) :
      (out.trans place) (suborder.symm ⟨l,q⟩) = R.originalWirePlacement ⟨(leaf l).1,((leaf l).2,q)⟩ := by
    obtain ⟨hWire,hIn⟩ := hAddress l q
    apply Fin.ext
    exact (hPlace _ hIn).trans hWire.symm
  have hWeight (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) :
      vectorWeight (R.originalColumns j l) = 1 :=
    (wordPad_weight _ _).trans (jobs[j].plainResourceColumn_weight v _ π)
  have hKet : referenceMarginal (out.trans place) (Matrix.vecMulVec (placeZeroSpectators place final)
      (star (placeZeroSpectators place final))) =
      (bornWeight final : ℂ) • Matrix.vecMulVec ket (star ket) := by
    rw [← referenceMarginal_trans,referenceMarginal_placeZeroSpectators]
    exact hMarginal
  let active := Fintype.card ((l : Fin K) × Fin ((kind l).resourceRows v))
  obtain ⟨ref,hFactor⟩ := @resourceRoster_factor_of_marginal (Fin jobs.length) _
    (fun j => jobs[j].realCopies depth) (fun j => jobs[j].resourceRows v) K active ambient
    leaf suborder (out.trans place) R.originalWirePlacement hOn R.originalColumns hWeight
    (placeZeroSpectators place final) (bornWeight final : ℂ) hKet
  refine ⟨ref,?_⟩
  funext x
  exact hFactor x

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCanonicalRecordedKeys


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale

noncomputable section

private theorem cvqcPrivate2_reportAt_from_drop (history : Transcript) (cap start j : ℕ) (h : start ≤ j) :
    ((history.drop start).map (fun row => row.2.take cap)).getD (j-start) [] =
      (history.getD j ([],[])).2.take cap := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_drop,
    show start+(j-start) = j by omega]
  cases history[j]? <;> simp

private theorem cvqcPrivate2_getD_append_empty (words : List Str) (j : ℕ) :
    (words++[[]]).getD j [] = words.getD j [] := by
  by_cases h : j < words.length
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_not_gt h),
      List.getElem?_eq_none (Nat.le_of_not_gt h),Option.getD_none]
    cases j-words.length <;> rfl

private theorem cvqcPrivate2_reports_eq_of_copy_suffix (history prior post : Transcript) (cap : ℕ)
    (h : (history.drop prior.length).map (fun row => row.2.take cap) = post.map (fun row => row.2.take cap) ++ [[]]) :
    ∀ j ≥ prior.length, (history.getD j ([],[])).2.take cap = ((prior++post).getD j ([],[])).2.take cap := by
  intro j hj
  rw [← cvqcPrivate2_reportAt_from_drop history cap prior.length j hj,← cvqcPrivate2_reportAt_from_drop (prior++post) cap prior.length j hj,
    h,List.drop_append_length,cvqcPrivate2_getD_append_empty]

private theorem cvqcPrivate2_terminalKeyAt_eq_cap (A B : ClassicalVerifier) (x : Str) (h : A.msgBound x = B.msgBound x)
    (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (mask : Str) (tr : Transcript) (slot : ℕ) :
    mbqcTerminalKeyAt first copies keys mask A x tr slot = mbqcTerminalKeyAt first copies keys mask B x tr slot := by
  unfold mbqcTerminalKeyAt MBQCCopyLayout.replay
  simp only [h]

/-- The actual accepted history attached to a canonical copy path has
exactly its serialized terminal key bank and the original copy offset.
The extra disclosure reply is empty and does not alter any replay bit. -/
theorem protocolPreparedFinish_recordedKeys
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (referenceTape tape : Str) (history prior post : Transcript) (bell : Str) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let m := mbqcPlanVertices plans
    let keyTape := mbqcKeyTape referenceTape w m
    let maskTape := mbqcMaskTape referenceTape w m
    ∀ (axes : Fin (r*r) → Fin 9 → Axis) (bits : Fin (r*r) → Qubits 9),
      let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
      let keys := rspMBQCKeyList log m keyTape
      let copies := mbqcVerifierCopies 0 0 prior.length plans
      prior.length = start →
      ProtocolPreparedFinishHistory S p front V x (referenceTape.drop w) (List.ofFn fun i => (axes i,bits i))
        (protocolFinishRaw (V.msgBound x) (([],bell)::post)) (tape,history) →
      protocolCCZRecordedKeys S V lam C boundary tape history p =
        (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
          (mbqcTerminalKeyAt (prior.length+mbqcPlanEdgeRounds plans) copies keys maskTape front x (prior++post)) := by
  intro x boundary plans p r N w start m keyTape maskTape axes bits log keys copies hPrior hHistory
  let raw := (history.take start).map (fun row => row.2.take (V.msgBound x))
  let original := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape raw
  have hTape : tape.drop w = referenceTape.drop w := hHistory.2.2.1
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C w boundary tape referenceTape
      (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hTape
  have hLabels : original.retainedLabels = log.retainedLabels :=
    hHistory.2.2.2.1.trans (rspTagLabelLog_retainedLabels axes bits).symm
  have hAt (j : ℕ) : tape.getD (w+j) false = referenceTape.getD (w+j) false := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop] using congrArg (fun s : Str => s.getD j false) hTape
  have hKeys : mbqcKeyTape tape w m = keyTape := by
    apply congrArg List.ofFn
    funext i
    exact hAt i.val
  have hMask : mbqcMaskTape tape w m = maskTape := by
    apply congrArg List.ofFn
    funext i
    simpa only [Nat.add_assoc] using hAt (4*m+i.val)
  have hDrop : (history.drop prior.length).map (fun row => row.2.take (V.msgBound x)) =
      post.map (fun row => row.2.take (V.msgBound x)) ++ [[]] := by
    rw [hPrior]
    exact hHistory.2.2.2.2
  have hReplies (j : ℕ) (hj : start ≤ j) :
      ((history.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      (((prior++post).getD j ([],[])).2.take (V.msgBound x)).getD 0 false :=
    congrArg (fun s : Str => s.getD 0 false) (cvqcPrivate2_reports_eq_of_copy_suffix history prior post (V.msgBound x) hDrop j
      (hPrior.le.trans hj))
  have hKeyList : rspMBQCKeyList original m (mbqcKeyTape tape w m) = keys := by
    rw [hKeys]
    exact rspMBQCKeyList_eq_of_retainedLabels original log m keyTape hLabels
  let copies' := mbqcVerifierCopies 0 0 start plans
  have hActual : protocolCCZRecordedKeys S V lam C boundary tape history p =
      (List.range (copies'.map MBQCVerifierCopy.terminalRounds).sum).map
        (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies' keys maskTape V x history) := by
    unfold protocolCCZRecordedKeys
    simp only [hPlans]
    change (List.range (copies'.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies' (rspMBQCKeyList original m (mbqcKeyTape tape w m))
        (mbqcMaskTape tape w m) V x history) = _
    rw [hKeyList,hMask]
  refine hActual.trans ((mbqcTerminalKeyLog_eq_of_sourceLog start plans keys maskTape V x history (prior++post) hReplies).trans ?_)
  change (List.range (copies'.map MBQCVerifierCopy.terminalRounds).sum).map
    (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies' keys maskTape V x (prior++post)) = _
  have hCopies : copies = copies' := congrArg (fun j => mbqcVerifierCopies 0 0 j plans) hPrior
  rw [hPrior,hCopies]
  apply List.map_congr_left
  intro slot _
  exact cvqcPrivate2_terminalKeyAt_eq_cap V front x (congrFun hCap x) _ _ _ _ _ slot

end

end QSampVerif.HNTest.NativeMeasurement

end


