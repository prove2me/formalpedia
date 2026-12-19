-- Prove2me | Definitions.hex_4e.hex_d2.Def_CVQC_StatePreparation_5313239582
-- name    : CVQC_StatePreparation_5313239582
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:41:59.379952+00:00
-- url     : https://prove2.me/theorems/4ed23772-8d64-51bf-bc3c-03ab50846cc7
-- title:
--   RSP Native Marked Run
-- statement:
--   - **RSP Native Marked Run.** Place the original reply step and its independent loader/report wires in an arena shared by the whole marked source experiment.
--   - **RSP Native Marked Acceptance.** Score and shortage are the original verifier checks. A stopped marked run also records whether its selected physical side survived.
--   - **Source Original Windows.** The prover's own core occupies its original subset as the reference space grows with each retained preparation.
--   - **Source Switch Budget.** The physical branch used to test two common-environment operators.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPNativeMarkedRun](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedRun.lean), [Lem_QSampVerif_RSPNativeMarkedAcceptance](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedAcceptance.lean), [Lem_QSampVerif_NativeSourceOriginalWindows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOriginalWindows.lean), [Lem_QSampVerif_NativeSourceSwitchBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSwitchBudget.lean), [Lem_QSampVerif_NativeSourcePolarizationCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePolarizationCircuit.lean), [Lem_QSampVerif_NativeSourcePolarizedFlags](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePolarizedFlags.lean), [Lem_QSampVerif_RSPMarkedContinuationRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedContinuationRecord.lean), [Lem_QSampVerif_NativeSourceDefectPolarized](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceDefectPolarized.lean), [Lem_QSampVerif_RSPMarkedRecordPorts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedRecordPorts.lean), [Lem_QSampVerif_RSPNativeMarkedFormatter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedFormatter.lean), [Lem_QSampVerif_NativeSourceLocalPolarization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLocalPolarization.lean), [Lem_QSampVerif_RSPMarkedLabelHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedLabelHistory.lean), [Lem_QSampVerif_NativeSourceDefectSpectators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceDefectSpectators.lean), [Lem_QSampVerif_RSPIndependentMarkedLabelReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentMarkedLabelReplay.lean), [Lem_QSampVerif_NativeSourceExtractionPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceExtractionPlacement.lean), [Lem_QSampVerif_NativeSourceReconstructionSpectators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceReconstructionSpectators.lean), [Lem_QSampVerif_NativeSourceWindowLog](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceWindowLog.lean), [Lem_QSampVerif_NativeSourceContinuationPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceContinuationPlacement.lean), [Lem_QSampVerif_RSPNativeWindowFrontReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeWindowFrontReplay.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedRun.lean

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

import Definitions.hex_d5.hex_93.Def_CVQC_QuantumCircuits_c3b20a4a46
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_4f.hex_54.Def_CVQC_StatePreparation_3ccdb01c50
import Definitions.hex_1d.hex_91.Def_CVQC_StatePreparation_6a1ecef70f
import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_5f.hex_f7.Def_CVQC_ExistingTheory_d25d2fb5c8
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_13.hex_b6.Def_CVQC_StatePreparation_e217c9ddf7
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_6e.hex_5c.Def_CVQC_StatePreparation_1cf1d0a1de
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c
import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedRun


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMarkedKeepLayout
open NativePacket (coreWire packetWire withPacket)

/-- Place the original reply step and its independent loader/report wires in
an arena shared by the whole marked source experiment. -/
structure MarkedReplyPorts {n : ℕ} (s : RoundStep n) (extra : ℕ) where
  tapeWidth : ℕ
  tape : Fin tapeWidth ↪ Fin extra
  report : Fin s.outW.length ↪ Fin extra
  disjoint : ∀ i j, tape i ≠ report j
  bank : MessageBank s.inW.length tapeWidth

namespace MarkedReplyPorts

private def cvqcPrivate1_splits (n tape report : ℕ) : Fin (n + tape + report) ≃ Fin n ⊕ (Fin tape ⊕ Fin report) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))

private def cvqcPrivate1_tailPlacement {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) :
    (Fin L.tapeWidth ⊕ Fin s.outW.length) ↪ Fin extra :=
  ⟨Sum.elim L.tape L.report, by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (L.tape.injective h)
    · exact (L.disjoint _ _ h).elim
    · exact (L.disjoint _ _ h.symm).elim
    · exact congrArg Sum.inr (L.report.injective h)⟩

private theorem cvqcPrivate1_arenaCore_ne_tail (n rounds extra : ℕ) (a : Fin n) (b : Fin extra) :
    arenaCore n rounds extra a ≠ arenaTail n rounds extra b := by
  intro h
  have hv : a.val = n + 326 * rounds + b.val := congrArg Fin.val h
  have ha := a.isLt
  omega

def placement {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) :
    Fin (n + L.tapeWidth + s.outW.length) ↪ Fin (arenaWidth n rounds extra) :=
  (cvqcPrivate1_splits n L.tapeWidth s.outW.length).toEmbedding.trans
    ⟨Sum.elim (arenaCore n rounds extra) (fun q => arenaTail n rounds extra (L.cvqcPrivate1_tailPlacement q)), by
      intro x y h
      cases x <;> cases y
      · exact congrArg Sum.inl ((arenaCore n rounds extra).injective h)
      · exact (cvqcPrivate1_arenaCore_ne_tail n rounds extra _ _ h).elim
      · exact (cvqcPrivate1_arenaCore_ne_tail n rounds extra _ _ h.symm).elim
      · exact congrArg Sum.inr (L.cvqcPrivate1_tailPlacement.injective ((arenaTail n rounds extra).injective h))⟩

private theorem cvqcPrivate1_splits_core (n tape report : ℕ) (i : Fin n) :
    cvqcPrivate1_splits n tape report (coreWire (n + tape) report (coreWire n tape i)) = .inl i := by
  rw [show coreWire (n + tape) report (coreWire n tape i) = (cvqcPrivate1_splits n tape report).symm (.inl i) by
    apply Fin.ext
    rfl, Equiv.apply_symm_apply]

theorem placement_core {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) (i : Fin n) :
    L.placement rounds (coreWire (n + L.tapeWidth) s.outW.length (coreWire n L.tapeWidth i)) = arenaCore n rounds extra i := by
  change Sum.elim _ _ (cvqcPrivate1_splits n L.tapeWidth s.outW.length
    (coreWire (n + L.tapeWidth) s.outW.length (coreWire n L.tapeWidth i))) = _
  rw [cvqcPrivate1_splits_core]
  rfl

theorem placement_report {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) (i : Fin s.outW.length) :
    L.placement rounds (packetWire (n + L.tapeWidth) s.outW.length i) = arenaTail n rounds extra (L.report i) := by
  have hSplit : cvqcPrivate1_splits n L.tapeWidth s.outW.length (packetWire (n + L.tapeWidth) s.outW.length i) = .inr (.inr i) := by
    rw [show packetWire (n + L.tapeWidth) s.outW.length i =
      (cvqcPrivate1_splits n L.tapeWidth s.outW.length).symm (.inr (.inr i)) by apply Fin.ext; rfl, Equiv.apply_symm_apply]
  change Sum.elim _ _ (cvqcPrivate1_splits n L.tapeWidth s.outW.length (packetWire (n + L.tapeWidth) s.outW.length i)) = _
  rw [hSplit]
  rfl

theorem placement_tape {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) (i : Fin L.tapeWidth) :
    L.placement rounds (coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth i)) =
      arenaTail n rounds extra (L.tape i) := by
  have hSplit : cvqcPrivate1_splits n L.tapeWidth s.outW.length
      (coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth i)) = .inr (.inl i) := by
    rw [show coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth i) =
      (cvqcPrivate1_splits n L.tapeWidth s.outW.length).symm (.inr (.inl i)) by apply Fin.ext; rfl,Equiv.apply_symm_apply]
  change Sum.elim _ _ (cvqcPrivate1_splits n L.tapeWidth s.outW.length
    (coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth i))) = _
  rw [hSplit]
  rfl

/-- Every wire used by a placed reply lies in the original prover core or
its external message/report area. No per-attempt extraction bank is used. -/
theorem placement_mem_core_or_tail {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra)
    (rounds : ℕ) (j : Fin (n + L.tapeWidth + s.outW.length)) :
    L.placement rounds j ∈ Set.range (arenaCore n rounds extra) ∨
      L.placement rounds j ∈ Set.range (arenaTail n rounds extra) := by
  unfold placement
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  cases h : cvqcPrivate1_splits n L.tapeWidth s.outW.length j with
  | inl u => exact Or.inl ⟨u, rfl⟩
  | inr q => exact Or.inr ⟨L.cvqcPrivate1_tailPlacement q, rfl⟩

/-- A placed reply uses its declared local tape and reply banks on the
arena tail. All other wires it uses are in the original prover core. -/
theorem placement_mem_core_or_bank {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra)
    (rounds : ℕ) (j : Fin (n + L.tapeWidth + s.outW.length)) :
    L.placement rounds j ∈ Set.range (arenaCore n rounds extra) ∨
      L.placement rounds j ∈ Set.range (fun i => arenaTail n rounds extra (L.tape i)) ∨
      L.placement rounds j ∈ Set.range (fun i => arenaTail n rounds extra (L.report i)) := by
  unfold placement
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  cases h : cvqcPrivate1_splits n L.tapeWidth s.outW.length j with
  | inl u => exact Or.inl ⟨u,rfl⟩
  | inr q =>
    cases q with
    | inl t => exact Or.inr (Or.inl ⟨t,rfl⟩)
    | inr r => exact Or.inr (Or.inr ⟨r,rfl⟩)

def circuit {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) : Layered (arenaWidth n rounds extra) :=
  Steane.embedCircuit (L.placement rounds) (runtimeRecord s L.bank)

theorem circuit_fiber {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (msg : Str) (ψ : QState (arenaWidth n rounds extra)) (x : Qubits (arenaWidth n rounds extra))
    (φ : QState n) (tape : Qubits L.tapeWidth)
    (hInput : ∀ i, tape (L.bank.input i) = (padEnc msg).getD i.val false)
    (hScratch : ∀ j, tape (L.bank.scratch j) = false)
    (hFiber : ∀ y, ψ (Steane.replaceBits (L.placement rounds) x y) = withPacket (withPacket φ tape) (fun _ => false) y) :
    let point := x ∘ L.placement rounds
    let raw := point ∘ packetWire (n + L.tapeWidth) s.outW.length
    runLayered (L.circuit rounds) ψ x =
      withPacket (response (some s) msg φ raw) tape (point ∘ coreWire (n + L.tapeWidth) s.outW.length) := by
  rw [circuit, Steane.runEmbedded_apply, funext hFiber]
  exact runtimeRecord_fiber s L.bank msg tape φ hInput hScratch _

end MarkedReplyPorts

/-- One literal attempted call runs its first public response, writes the
private selection and decoded labels, processes the mark, returns to the
original core, and then runs the fixed-round verifier's second reply slot. -/
structure MarkedRuntimeAttempt (n rounds extra : ℕ) where
  first : RoundStep n
  firstPorts : MarkedReplyPorts first extra
  second : RoundStep n
  secondPorts : MarkedReplyPorts second extra
  formatRecord : Layered (arenaWidth n rounds extra)
  anchor : Fin 9

/-- The original verifier saturates at the prover's submitted step list.
An omitted step is represented by the empty physical reply word. -/
def markedOriginalStep (P : Prover) (i : ℕ) : RoundStep P.n :=
  P.steps[i]?.getD ⟨[], [], []⟩

theorem markedOriginalStep_present (P : Prover) (i : ℕ) (s : RoundStep P.n)
    (h : P.steps[i]? = some s) : markedOriginalStep P i = s := by
  simp [markedOriginalStep, h]

theorem markedOriginalStep_absent_reply (P : Prover) (i : ℕ) (h : P.steps[i]? = none) :
    (markedOriginalStep P i).outW = [] := by simp [markedOriginalStep, h]

/-- Select the actual two prover rounds of this attempt, with the original
message ports and a private post-first-reply formatting program. -/
def MarkedRuntimeAttempt.ofProver (P : Prover) {rounds extra : ℕ} (i : Fin rounds)
    (first : MarkedReplyPorts (markedOriginalStep P (2 * i.val)) extra)
    (second : MarkedReplyPorts (markedOriginalStep P (2 * i.val + 1)) extra)
    (formatRecord : Layered (arenaWidth P.n rounds extra)) (anchor : Fin 9) : MarkedRuntimeAttempt P.n rounds extra :=
  ⟨markedOriginalStep P (2 * i.val), first, markedOriginalStep P (2 * i.val + 1), second, formatRecord, anchor⟩

namespace MarkedRuntimeAttempt

private theorem cvqcPrivate1_run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

def circuit {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds) : Layered (arenaWidth n rounds extra) :=
  singletonLayers ((A.firstPorts.circuit rounds ++ A.formatRecord) ++
    placedCircuit (extra := extra) i A.second A.anchor ++ A.secondPorts.circuit rounds)

theorem circuit_valid {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds) :
    ∀ l ∈ A.circuit i, LayerOk l := singletonLayers_layerOk _

theorem circuit_run {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds)
    (ψ : QState (arenaWidth n rounds extra)) :
    runLayered (A.circuit i) ψ =
      runLayered (A.secondPorts.circuit rounds)
        (runLayered (placedCircuit (extra := extra) i A.second A.anchor)
          (runLayered A.formatRecord (runLayered (A.firstPorts.circuit rounds) ψ))) := by
  rw [circuit, singletonLayers_run, cvqcPrivate1_run_append, cvqcPrivate1_run_append, cvqcPrivate1_run_append]

theorem circuit_numInstr {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds) :
    numInstr (A.circuit i) = numInstr (runtimeRecord A.first A.firstPorts.bank) + numInstr A.formatRecord +
      numInstr (NativeMarkedKeepLayout.circuit A.second A.anchor) + numInstr (runtimeRecord A.second A.secondPorts.bank) := by
  have hAppend {m : ℕ} (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  simp only [circuit, singletonLayers_numInstr, hAppend, MarkedReplyPorts.circuit, placedCircuit,
    NativeRoutedLookup.embedCircuit_numInstr]

/-- The single coherent native run keeps the actual chronological order and
keeps its private tape and raw-answer registers coherent through the end. -/
def runCircuit {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass : Layered (arenaWidth n rounds extra)) : Layered (arenaWidth n rounds extra) :=
  singletonLayers (prepass ++ (List.finRange rounds).flatMap (fun i => (A i).circuit i))

theorem runCircuit_valid {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass : Layered (arenaWidth n rounds extra)) : ∀ l ∈ runCircuit A prepass, LayerOk l := singletonLayers_layerOk _

theorem runCircuit_run {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass : Layered (arenaWidth n rounds extra)) (ψ : QState (arenaWidth n rounds extra)) :
    runLayered (runCircuit A prepass) ψ =
      (List.finRange rounds).foldl (fun φ i => runLayered ((A i).circuit i) φ) (runLayered prepass ψ) := by
  rw [runCircuit, singletonLayers_run, cvqcPrivate1_run_append]
  generalize runLayered prepass ψ = φ
  induction (List.finRange rounds) generalizing φ with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons, List.foldl_cons, cvqcPrivate1_run_append]
    exact ih _

/-- A uniform per-attempt resource bound gives the full coherent run's
resource bound, including the caller's private tape prepass. -/
theorem runCircuit_size_le {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass : Layered (arenaWidth n rounds extra)) (bound : ℕ)
    (hBound : ∀ i, numInstr ((A i).circuit i) ≤ bound) :
    numInstr (runCircuit A prepass) ≤ numInstr prepass + rounds * bound := by
  have hAppend {m : ℕ} (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hList (l : List (Fin rounds)) : numInstr (l.flatMap fun i => (A i).circuit i) ≤ l.length * bound := by
    induction l with
    | nil => simp [numInstr]
    | cons i l ih =>
      simp only [List.flatMap_cons, hAppend, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hBound i) ih).trans_eq (Nat.add_comm ..)
  rw [runCircuit, singletonLayers_numInstr, hAppend]
  have hFin := hList (List.finRange rounds)
  rw [List.length_finRange] at hFin
  exact Nat.add_le_add_left hFin _

/-- Finish the coherent source run with a native score and counter readout.
The resulting circuit is a valid zero-input quantum distinguisher. -/
def distinguisher {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass finish : Layered (arenaWidth n rounds extra)) (output : Fin (arenaWidth n rounds extra)) : QDistinguisher where
  n := arenaWidth n rounds extra
  inW := []
  circ := singletonLayers (runCircuit A prepass ++ finish)
  outWire := output

theorem distinguisher_valid {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass finish : Layered (arenaWidth n rounds extra)) (output : Fin (arenaWidth n rounds extra)) :
    (distinguisher A prepass finish output).Valid := ⟨List.nodup_nil, singletonLayers_layerOk _⟩

theorem distinguisher_accept {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass finish : Layered (arenaWidth n rounds extra)) (output : Fin (arenaWidth n rounds extra)) (packet : Option Str) :
    (distinguisher A prepass finish output).accept packet =
      ∑ x : Qubits (arenaWidth n rounds extra),
        if x output then ‖runLayered finish ((List.finRange rounds).foldl
          (fun φ i => runLayered ((A i).circuit i) φ) (runLayered prepass (zeroState (arenaWidth n rounds extra)))) x‖ ^ 2 else 0 := by
  have hNoInput : loadX ([] : List (Fin (arenaWidth n rounds extra))) (padEnc (encOpt packet))
      (zeroState (arenaWidth n rounds extra)) = zeroState (arenaWidth n rounds extra) := by
    funext x
    simp [loadX, xmask]
  simp only [QDistinguisher.accept, distinguisher, hNoInput, singletonLayers_run, cvqcPrivate1_run_append, runCircuit_run]
  rfl

theorem distinguisher_size_le {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass finish : Layered (arenaWidth n rounds extra)) (output : Fin (arenaWidth n rounds extra)) (bound : ℕ)
    (hBound : ∀ i, numInstr ((A i).circuit i) ≤ bound) :
    (distinguisher A prepass finish output).size ≤
      arenaWidth n rounds extra + numInstr prepass + rounds * bound + numInstr finish + 1 := by
  have h := runCircuit_size_le A prepass bound hBound
  have hAppend (a b : Layered (arenaWidth n rounds extra)) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  simp only [distinguisher, QDistinguisher.size, List.length_nil, Nat.add_zero, singletonLayers_numInstr, hAppend]
  omega

end MarkedRuntimeAttempt

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedAcceptance


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeTapeTemplate NativeLabel NativeMarkedKeepLayout

/-- Score and shortage are the original verifier checks. A stopped marked
run also records whether its selected physical side survived. -/
def rspMarkedAccepted (C₀ K d kept tests wins : ℕ) (aborted : Bool) : Bool :=
  !aborted && decide (K ≤ kept) && rspScoreAccepted C₀ K d tests wins

theorem rspMarkedAccepted_eq_original (C₀ K d : ℕ) (log : RSPAttemptLog) (aborted : Bool) :
    rspMarkedAccepted C₀ K d log.retained.length log.tests log.wins aborted = (!aborted && rspAttemptChecks C₀ d K log) := by
  simp only [rspMarkedAccepted, rspAttemptChecks, Bool.and_assoc]

private theorem cvqcPrivate2_acceptProgram (C₀ K d : ℕ) : HasProgram (fun a : Fin 4 → ℕ =>
    (rspMarkedAccepted C₀ K d (a 0) (a 1) (a 2) (decide (0 < a 3))).toNat) := by
  obtain ⟨score, hScore, hs⟩ := rspScoreDecisionOfCounts_polytime
  have raw : HasProgram (fun a : Fin 5 → ℕ => (rspScoreDecisionOfCounts (a 0) (a 1) (a 2) (a 3) (a 4)).toNat) :=
    ⟨score, hScore, fun a => hs (a 0) (a 1) (a 2) (a 3) (a 4)⟩
  let args : Fin 5 → (Fin 4 → ℕ) → ℕ := ![fun _ => rspCalibrationNumerator C₀ K d,
    fun _ => rspAttemptCount C₀ K d, fun _ => d, fun a => a 1, fun a => a 2]
  have hArgs (i : Fin 5) : HasProgram (args i) := by
    fin_cases i
    · exact constant _
    · exact constant _
    · exact constant _
    · exact argument 1
    · exact argument 2
  have scoreProgram : HasProgram (fun a : Fin 4 → ℕ => (rspScoreAccepted C₀ K d (a 1) (a 2)).toNat) :=
    reindex raw args hArgs
  have height := ifLt (argument (0 : Fin 4)) (constant K) (constant 0) scoreProgram
  have total := ifLt (argument (3 : Fin 4)) (constant 1) height (constant 0)
  convert total using 1
  funext a
  by_cases hAbort : a 3 < 1
  · have hZero : a 3 = 0 := by omega
    by_cases hKeep : a 0 < K
    · simp [rspMarkedAccepted, hZero, hKeep, Nat.not_le_of_gt hKeep]
    · simp [rspMarkedAccepted, hZero, hKeep, Nat.le_of_not_gt hKeep]
  · have hPos : 0 < a 3 := by omega
    simp [rspMarkedAccepted, hAbort, hPos]

/-- Compute the exact accepted bit from the six physically recorded
counters. Marks and failures remain available to separate observables. -/
theorem rspMarkedAcceptedCounter_polytime (C₀ K d : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (kept tests wins marks failures : ℕ) (aborted : Bool),
      f (rspMarkedCounterWord kept tests wins marks failures aborted) =
        unary (rspMarkedAccepted C₀ K d kept tests wins aborted).toNat := by
  obtain ⟨eval, hEval, he⟩ := cvqcPrivate2_acceptProgram C₀ K d
  obtain ⟨flag, hFlag, hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  choose outer hOuter ho using (fun i : Fin 4 => tupField_polytime i)
  choose counter hCounter hc using (fun i : Fin 3 => tupField_polytime i)
  let base (i : Fin 3) := counter i ∘ outer 0
  let abort := flag ∘ outer 3
  let args (w : Str) := tup [base 0 w, base 1 w, base 2 w, abort w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [base 0, base 1, base 2, abort]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact (hCounter 0).comp (hOuter 0)
    · exact (hCounter 1).comp (hOuter 0)
    · exact (hCounter 2).comp (hOuter 0)
    · exact hFlag.comp (hOuter 3)
  refine ⟨eval ∘ args, hEval.comp hArgs, ?_⟩
  intro kept tests wins marks failures aborted
  let w := rspMarkedCounterWord kept tests wins marks failures aborted
  let counts : Fin 3 → Str := ![unary kept, unary tests, unary wins]
  have hBase (i : Fin 3) : base i w = counts i := by
    change counter i (outer 0 w) = _
    rw [show outer 0 w = tup (List.ofFn counts) from ho 0
      ![rspCounterWord kept tests wins, unary marks, unary failures, [aborted]]]
    exact hc i counts
  have hAbort : abort w = unary aborted.toNat := by
    change flag (outer 3 w) = _
    rw [show outer 3 w = [aborted] from ho 3 ![rspCounterWord kept tests wins, unary marks, unary failures, [aborted]],
      hb [aborted] (Nat.le_refl 1)]
    rfl
  change eval (args w) = _
  simp only [args, hBase, hAbort]
  cases aborted
  · exact he (![kept, tests, wins, 0] : Fin 4 → ℕ)
  · exact he (![kept, tests, wins, 1] : Fin 4 → ℕ)

/-- Apply the score and survival predicate directly to the concrete
protected source transcript and marked outcome wires. -/
theorem rspMarkedTerminalProgram_polytime {S : QFHEScheme} (hS : S.Efficient) (C₀ K d : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width size : ℕ} (source : Fin size ↪ Fin width) (rows : List (List (Fin width)))
        (marks failures : List (Fin width)) (aborted : Fin width)
        (clip κ L bits n : ℕ) (modes : List RSPComputationMode) (code input : Str) (x : Qubits width)
        (V : ClassicalVerifier) (_hClip : V.msgBound input = clip),
        modes.length = K → 2 * n = rows.length → 1 ≤ C₀ → 0 < d → d ≤ K →
        let original := rspCounterTemplate source rows clip C₀ d κ L bits n modes code input
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (x ∘ source))
          (rows.map fun row => (row.map x).take clip)
        f (instantiate x (rspMarkedCounterTemplate original marks failures aborted)) =
          unary (rspMarkedAccepted C₀ K d log.retained.length log.tests log.wins (x aborted)).toNat := by
  obtain ⟨counts, hCounts, hc⟩ := rspMarkedCounterTemplate_polytime hS
  obtain ⟨accept, hAccept, ha⟩ := rspMarkedAcceptedCounter_polytime C₀ K d
  refine ⟨accept ∘ counts, hAccept.comp hCounts, ?_⟩
  intro width size source rows marks failures aborted clip κ L bits n modes code input x V hClip hK hRows hC hd hdK
  dsimp only [Function.comp_apply]
  rw [hc source rows marks failures aborted clip C₀ d κ L bits n modes code input x V hClip hRows hC hd (hK.symm ▸ hdK)]
  exact ha _ _ _ _ _ _

section

open Turing BoundedStackExecution E261Clock
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The compiled physical acceptance bit multiplies any local continuation
observable by the exact stopped source acceptance predicate. -/
theorem rspMarkedAcceptedFlag_effect {f : Str → Str} {m tape k : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (cap t C₀ K d : ℕ) (hOne : 1 ≤ cap) (w : Template tape)
    (counts : Qubits tape → ℕ × ℕ × ℕ) (aborted : Qubits tape → Bool)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (payload : Fin k ↪ Fin tape)
    (hPayload : ∀ a z, instantiate (Steane.replaceBits payload a z) w = instantiate a w)
    (hPattern : F.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap [true] i)))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (hOutput : ∀ a, f (instantiate a w) =
      unary (rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a)).toNat)
    (ψ : QState tape) (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (programFlagCircuit M cap t P F w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x F.target then star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits tape, if rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a) then
        star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  dsimp only
  rw [programFlagCircuit_effect M cap t P F w [true] payload hPayload hPattern hZeroOff hFlagsOff hTargetOff
    hZeroSource hFlagsSource hTargetSource hTime hCap ψ effect]
  apply Finset.sum_congr rfl
  intro a _
  rw [hOutput a]
  let pass := rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a)
  change (if paddedBank cap (unary pass.toNat) = paddedBank cap [true] then _ else _) = (if pass then _ else _)
  cases h : pass
  · have hDistinct : paddedBank cap (unary false.toNat) ≠ paddedBank cap [true] := by
      intro hEq
      have hRead := congrArg unpadBank hEq
      rw [unpadBank_paddedBank, unpadBank_paddedBank, List.take_of_length_le (by simp [unary]),
        List.take_of_length_le (show [true].length ≤ cap from hOne)] at hRead
      change ([] : Str) = [true] at hRead
      cases hRead
    simp only [hDistinct, if_false, Bool.false_eq_true]
  · have hEq : paddedBank cap (unary true.toNat) = paddedBank cap [true] := rfl
    simp only [hEq, if_true]

/-- Compose the coherent attempt schedule and its terminal physical
readout. The score selector acts on the protected chronological log. -/
noncomputable def rspMarkedRunAcceptedCircuit {f : Str → Str} {n rounds extra m : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra))
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (cap t : ℕ) (P : ProgramLayout m (arenaWidth n rounds extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (w : Template (arenaWidth n rounds extra)) : Layered m :=
  singletonLayers (Steane.embedCircuit P.source (MarkedRuntimeAttempt.runCircuit A prepass) ++ programFlagCircuit M cap t P F w)

theorem rspMarkedRunAcceptedCircuit_valid {f : Str → Str} {n rounds extra m : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra))
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (cap t : ℕ) (P : ProgramLayout m (arenaWidth n rounds extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (w : Template (arenaWidth n rounds extra)) :
    ∀ l ∈ rspMarkedRunAcceptedCircuit A prepass M cap t P F w, LayerOk l := singletonLayers_layerOk _

/-- In the actual compiled chronological run, the accepted component of any
payload observable is the same conditional observable on the full marked
state before the terminal selector. No intermediate normalization occurs. -/
theorem rspMarkedRunAcceptedCircuit_effect {f : Str → Str} {n rounds extra m k : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra))
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (cap t C₀ K d : ℕ) (hOne : 1 ≤ cap) (w : Template (arenaWidth n rounds extra))
    (counts : Qubits (arenaWidth n rounds extra) → ℕ × ℕ × ℕ) (aborted : Qubits (arenaWidth n rounds extra) → Bool)
    (P : ProgramLayout m (arenaWidth n rounds extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (payload : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hPayload : ∀ a z, instantiate (Steane.replaceBits payload a z) w = instantiate a w)
    (hPattern : F.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap [true] i)))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (hOutput : ∀ a, f (instantiate a w) =
      unary (rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a)).toNat)
    (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let ψ := runLayered (MarkedRuntimeAttempt.runCircuit A prepass) (zeroState (arenaWidth n rounds extra))
    let out := runLayered (rspMarkedRunAcceptedCircuit A prepass M cap t P F w) (zeroState m)
    (∑ x : Qubits m, if x F.target then star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits (arenaWidth n rounds extra),
        if rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a) then
          star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let ψ := runLayered (MarkedRuntimeAttempt.runCircuit A prepass) (zeroState (arenaWidth n rounds extra))
  let finish := programFlagCircuit M cap t P F w
  have hState : runLayered (rspMarkedRunAcceptedCircuit A prepass M cap t P F w) (zeroState m) =
      runLayered finish (Steane.onRegister P.source ψ) := by
    unfold rspMarkedRunAcceptedCircuit
    rw [singletonLayers_run, show ∀ a b : Layered m, runLayered (a ++ b) (zeroState m) =
      runLayered b (runLayered a (zeroState m)) from fun _ _ => List.foldl_append ..]
    rw [← Steane.onRegister_zero P.source, Steane.run_onRegister]
  dsimp only
  rw [hState]
  exact rspMarkedAcceptedFlag_effect M cap t C₀ K d hOne w counts aborted P F payload hPayload hPattern
    hZeroOff hFlagsOff hTargetOff hZeroSource hFlagsSource hTargetSource hTime hCap hOutput ψ effect

/-- Restrict a coherent amplitude to one immutable classical history. -/
noncomputable def markedHistoryFiber {m : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (ψ : QState m) : QState m :=
  fun x => if read x = h then ψ x else 0

/-- A weighted accepted observable on the live coherent state is exactly
its classical history sum. Both sides of a bilinear term share the same
history even when the two incoming amplitudes differ. -/
theorem markedHistory_effect_sum {m k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (read : Qubits m → H) (payload : Fin k ↪ Fin m)
    (hRead : ∀ x y, read (Steane.replaceBits payload x y) = read x)
    (effect : Matrix (Qubits k) (Qubits k) ℂ) (weight : H → ℂ)
    (left right : QState m) :
    (∑ h, weight h * (∑ x : Qubits m,
      star (markedHistoryFiber read h right x) * (embedOp effect payload *ᵥ markedHistoryFiber read h left) x)) =
      ∑ x : Qubits m, weight (read x) * (star (right x) * (embedOp effect payload *ᵥ left) x) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hOp (h : H) : (embedOp effect payload *ᵥ markedHistoryFiber read h left) x =
      if read x = h then (embedOp effect payload *ᵥ left) x else 0 := by
    rw [NativeFirstSuccess.embedOp_mulVec_fiber, NativeFirstSuccess.embedOp_mulVec_fiber]
    simp only [markedHistoryFiber, hRead]
    by_cases hh : read x = h
    · simp only [if_pos hh]
    · simp only [if_neg hh, mul_zero, Finset.sum_const_zero]
  simp only [hOp, markedHistoryFiber]
  rw [Finset.sum_eq_single (read x)]
  · simp only [if_true]
  · intro h _ hh
    simp only [if_neg hh.symm, star_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOriginalWindows


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The prover's own core occupies its original subset as the reference
space grows with each retained preparation. -/
def nativeSourceLiveCore (n : ℕ) : (k : ℕ) → Fin n ↪ Fin (nativeSourceWidth n k)
  | 0 => Function.Embedding.refl _
  | k+1 => (nativeSourceLiveCore n k).trans (regularTagInputWire (nativeSourceWidth n k))

/-- Select the actual prover step in the fixed attempt schedule. The
measured wire order and repeated input destinations are preserved. -/
def nativeOriginalSourceStep (P : Prover) (k i : ℕ) (second : Bool) : RoundStep (nativeSourceWidth P.n k) :=
  placeSourceRound (nativeSourceLiveCore P.n k) (markedOriginalStep P (2 * i + second.toNat))

/-- Both real and substituted preparations still produce their original
raw second reply on the reserved empty-message round. It is retained
alongside the first raw reply in the common attempt history. -/
def recordRetainedSecond (history : List NativeSourcePublicRecord) (raw : Str) : List NativeSourcePublicRecord :=
  match history.getLast? with
  | none => []
  | some r => history.dropLast ++ [(r.1,tup [r.2.1, raw],r.2.2)]

theorem recordRetainedSecond_append (history : List NativeSourcePublicRecord) (prior : NativeSourcePublicRecord) (raw : Str) :
    recordRetainedSecond (history ++ [prior]) raw = history ++ [(prior.1,tup [prior.2.1,raw],prior.2.2)] := by
  simp [recordRetainedSecond]

/-- Apply the exact second reply to the reentered live state. Its full
Kraus fiber is kept with the original challenge and first raw response. -/
noncomputable def nativeRetainedSecondTransform {n : ℕ} (k : ℕ)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) :
    NativeSourcePublicState n (k+1) →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  Finsupp.lsum ℝ fun history =>
    nativePublicRecordedChannel (fun raw => (nativeMarkedSecondLinear B anchor [] raw).toMatrix')
      (fun raw => recordRetainedSecond history (List.ofFn raw))

theorem nativeRetainedSecondTransform_single {n : ℕ} (k : ℕ)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9)
    (history : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ) :
    nativeRetainedSecondTransform k B anchor (Finsupp.single (history ++ [r]) ρ) =
      ∑ raw : Qubits B.outW.length,
        let T := (nativeMarkedSecondLinear B anchor [] raw).toMatrix'
        Finsupp.single (history ++ [(r.1,tup [r.2.1,List.ofFn raw],r.2.2)]) (T*ρ*Tᴴ) := by
  rw [nativeRetainedSecondTransform,Finsupp.lsum_single]
  simp only [nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk,recordRetainedSecond_append]

/-- Original first or second step at the selected retained attempt. -/
def nativeOriginalRetainedStep (P : Prover) (windows : RSPKeepWindows) (second : Bool)
    (k : ℕ) : RoundStep (nativeSourceWidth P.n k) :=
  nativeOriginalSourceStep P k ((windows.before[k]?).getD ([],0)).2 second

private def cvqcPrivate3_finishRetained {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    (post : W →ₗ[ℝ] W) : (V →ₗ[ℝ] W) →ₗ[ℝ] (V →ₗ[ℝ] W) where
  toFun C := post.comp C
  map_add' C D := by ext x; simp
  map_smul' a C := by ext x; simp

/-- Compose source calls at their literal prover step indices. The
variable operations are the retained preparation Kraus families. The
reserved second response and every intervening test or surplus call
remain at their original positions. -/
noncomputable def nativeSourceOriginalWindows (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) :
    MultilinearMap ℝ (fun i : Fin windows.before.length => NativeSourcePublicState P.n i.val →ₗ[ℝ]
      NativeSourcePublicState P.n (i.val+1)) (NativeSourcePublicState P.n windows.before.length) :=
  let fixed k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  (nativeSourceWithWindows P.n ρ windows fixed).compLinearMap fun i =>
    cvqcPrivate3_finishRetained (nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val))

/-- The fixed tests and the original second replies occur at their
literal positions in the retained window schedule. -/
theorem nativeSourceOriginalWindows_apply (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows) (anchor : ℕ → Fin 9)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length,
      NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1)) :
    let fixed k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) decode (request i)
    nativeSourceOriginalWindows P S κ L ρ windows anchor decode request retained =
      nativeAttemptWindow (fixed windows.before.length) windows.after
        (nativeSourcePublicChronologicalApply P.n ρ windows.before.length (fun i =>
          ((nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)).comp
            (retained i)).comp (nativeAttemptWindow (fixed i.val) (windows.before.get i).1))) := by
  intro fixed
  unfold nativeSourceOriginalWindows
  rw [MultilinearMap.compLinearMap_apply, nativeSourceWithWindows_apply]
  rw [nativeAttemptWindow_apply]
  rfl

/-- Both choices use the same outer axes, fixed reference question,
original decoder and extraction anchor. Each of these can be chosen
before the challenged key generation. -/
def nativeWindowChoice (reference : Question 9) (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) (k : ℕ) (h : List NativeSourcePublicRecord) :
    NativeSourceChoice := ⟨false, anchor k, axes k h, reference, decode⟩

/-- The occurrence indices in the plain- and substituted-prover programs
are identical, so the exact stopped signed expansion can use the same
original test and second-response operators everywhere. -/
theorem nativeSourceOriginalWindows_expansion {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] Y) (d : ℕ) :
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (k : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) k.val
    let I (k : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) k.val
    let Δ (k : Fin windows.before.length) := R k - I k
    F R = (∑ A ∈ Finset.univ.powerset.filter (fun A => A.card < d), F (A.piecewise Δ I)) +
      ∑ A ∈ Finset.univ.powersetCard d, F (stoppedDefectInput Finset.univ A d R I Δ) := by
  intro F first next choose R I Δ
  have h := multilinear_low_add_stopped_high F Finset.univ d R I Δ (fun i _ => by dsimp only [Δ]; abel)
  simpa only [Finset.piecewise_univ] using h

/-- Resolve every selected defect into its physical 120-family choice or
public-packet residual while leaving all intermediate prover rounds
in the original chronology. -/
theorem nativeSourceOriginalWindows_selected_families {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] Y) (d : ℕ) (A : Finset (Fin windows.before.length)) :
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (k : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) k.val
    let I (k : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) k.val
    let Δ (k : Fin windows.before.length) := R k - I k
    let coeff (f : Option SourceDefectFamily) := f.elim 1 sourceDefectCoefficient
    let term (k : Fin windows.before.length) (f : Option SourceDefectFamily) :=
      f.elim (nativeSourceResidualTransform S κ L first next choose k.val)
        (nativeSourceFamilyTransform S κ L first next choose k.val)
    F (stoppedDefectInput Finset.univ A d R I Δ) =
      ∑ mode : (↥A → Option SourceDefectFamily), (∏ i : ↥A, coeff (mode i)) •
        F (fun i => if h : i ∈ A then term i (mode ⟨i,h⟩)
          else if A.card < d ∨ ∃ j ∈ A, i < j then I i else R i) := by
  intro F first next choose R I Δ coeff term
  let outside (i : Fin windows.before.length) := if A.card < d ∨ ∃ j ∈ A, i < j then I i else R i
  have hTerm (i : Fin windows.before.length) : Δ i = ∑ f : Option SourceDefectFamily, coeff f • term i f := by
    rw [Fintype.sum_option]
    simp only [coeff,term,Option.elim_none,Option.elim_some,one_smul]
    exact (nativeSourcePublicTransform_sub_eq S κ L first next choose i.val).trans (add_comm _ _)
  have hChoice : stoppedDefectInput Finset.univ A d R I Δ =
      fun i => if i ∈ A then ∑ f : Option SourceDefectFamily, coeff f • term i f else outside i := by
    funext i
    simp only [stoppedDefectInput,Finset.mem_univ,true_and,hTerm,outside]
  rw [hChoice]
  exact multilinear_selected_family_sum F A outside coeff term

/-- Retained windows use the original computation mode and tag axes at
that physical attempt. Test decisions and raw responses cannot change
these choices. -/
theorem rspSourceKeepWindows_request_prepare {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d attempts : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (i : Fin (rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length attempts).before.length) :
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length attempts
    ∃ axes, rspIndexedRequest C₀ d modes coins (windows.before.get i).2 = .prepare axes := by
  intro windows
  let choose := rspIndexedChoice C₀ modes.length d coins
  let row := windows.before.get i
  have hMap : windows.before.map Prod.snd = rspKeptIndices choose modes.length attempts :=
    (rspSourceKeepWindows_spec choose modes.length attempts).1
  have hRow : row.2 ∈ windows.before.map Prod.snd := List.mem_map_of_mem (f := Prod.snd) (List.get_mem _ _)
  rw [hMap] at hRow
  have hKeep : choose row.2 = true := (List.mem_filter.mp (List.mem_of_mem_take hRow)).2
  change rspChoosePreparation C₀ modes.length d (coins (windows.before.get i).2).keep = true at hKeep
  simp only [rspIndexedRequest,rspAttemptRequestAtCount,hKeep,if_true]
  exact ⟨_,rfl⟩

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSwitchBudget


set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 850000

namespace QSampVerif

open scoped Matrix BigOperators

/-- The physical branch used to test two common-environment operators. -/
noncomputable def sourcePolarizedBranch {A B : Type*} (K L : Matrix B A ℂ) (z : Fin 4) : Matrix B A ℂ :=
  (2⁻¹ : ℂ) • (K + zPhase z • L)

/-- A bilinear source switch is the exact phase-weighted sum of the
sixteen tests with equal prefix branches and equal suffix branches. -/
theorem sourcePhysicalSwitch_polarization {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ξ : Matrix A A ℂ) (M : Matrix D D ℂ) (K L : Matrix B A ℂ) (U V : Matrix D C ℂ)
    (switch : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ) :
    let p (z w : Fin 4) := (M * (sourcePolarizedBranch U V w *
      switch (sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ) *
        (sourcePolarizedBranch U V w)ᴴ)).trace
    (M * (U * switch (K * ξ * Lᴴ) * Vᴴ)).trace = ∑ z : Fin 4, ∑ w : Fin 4, (zPhase z * zPhase w) * p z w := by
  intro p
  let X (z : Fin 4) := sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ
  have hInput : K * ξ * Lᴴ = ∑ z : Fin 4, zPhase z • X z := operator_polarization K L ξ
  rw [hInput]
  simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro z _
  have hOutput : U * switch (X z) * Vᴴ = ∑ w : Fin 4, zPhase w •
      (sourcePolarizedBranch U V w * switch (X z) * (sourcePolarizedBranch U V w)ᴴ) :=
    operator_polarization U V (switch (X z))
  rw [hOutput]
  simp only [Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change zPhase z * (zPhase w * p z w) = (zPhase z * zPhase w) * p z w
  rw [mul_assoc]

/-- A physical one-call bound of twenty times the encryption advantage
contributes at most 320 times that advantage to a bilinear switch. -/
theorem sourcePhysicalSwitch_norm_le {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ξ : Matrix A A ℂ) (M : Matrix D D ℂ) (K L : Matrix B A ℂ) (U V : Matrix D C ℂ)
    (switch : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ) (η : ℝ)
    (hTest : ∀ z w : Fin 4, ‖(M * (sourcePolarizedBranch U V w *
      switch (sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ) *
        (sourcePolarizedBranch U V w)ᴴ)).trace‖ ≤ 20*η) :
    ‖(M * (U * switch (K * ξ * Lᴴ) * Vᴴ)).trace‖ ≤ 320*η := by
  rw [sourcePhysicalSwitch_polarization]
  calc
    _ ≤ ∑ z : Fin 4, ‖∑ w : Fin 4, (zPhase z * zPhase w) * _‖ := norm_sum_le _ _
    _ ≤ ∑ z : Fin 4, ∑ w : Fin 4, ‖(zPhase z * zPhase w) * _‖ :=
      Finset.sum_le_sum fun z _ => norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, 20*η := by
      simp only [norm_mul,norm_zPhase,one_mul]
      exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => hTest z w
    _ = _ := by simp; ring

/-- The hybrid at a cut uses the exact calls on earlier coordinates
and the switched calls on those still to come. -/
def sourceSwitchPrefix {K : ℕ} {X : Fin K → Type*} (exactCall switched : ∀ i, X i)
    (cut : ℕ) (i : Fin K) : X i :=
  if i.val < cut then exactCall i else switched i

/-- Replacing a complete chronological family telescopes into single
local differences with the same fixed terminal observable. -/
theorem sourceSwitch_telescoping {K : ℕ} {X : Fin K → Type*} {Y : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [AddCommGroup Y] [Module ℝ Y]
    (F : MultilinearMap ℝ X Y) (exactCall switched : ∀ i, X i) :
    F exactCall - F switched = ∑ i : Fin K,
      F (Function.update (sourceSwitchPrefix exactCall switched i.val) i (exactCall i - switched i)) := by
  let A := sourceSwitchPrefix exactCall switched
  have hLeft : A K = exactCall := funext fun i => if_pos i.isLt
  have hRight : A 0 = switched := funext fun i => if_neg (Nat.not_lt_zero _)
  have hUpdate (i : Fin K) : A (i.val+1) = Function.update (A i.val) i (exactCall i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [A,sourceSwitchPrefix]
    · rw [Function.update_of_ne h]
      have hj : j.val < i.val+1 ↔ j.val < i.val := by
        have hValue := Fin.val_ne_of_ne h
        omega
      simp only [A,sourceSwitchPrefix,hj]
  have hSame (i : Fin K) : Function.update (A i.val) i (switched i) = A i.val := by
    apply Function.update_eq_self_iff.mpr
    exact (if_neg (Nat.lt_irrefl _)).symm
  have hStep (i : Fin K) :
      F (Function.update (A i.val) i (exactCall i - switched i)) = F (A (i.val+1)) - F (A i.val) := by
    rw [F.map_update_sub,← hUpdate,hSame]
  change F exactCall - F switched = ∑ i : Fin K,
    F (Function.update (A i.val) i (exactCall i - switched i))
  simp only [hStep]
  rw [← hLeft,← hRight]
  let f (j : ℕ) := F (A j)
  exact ((Finset.sum_range_sub f K).symm.trans (Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j) K).symm)

/-- A fixed subset changes only its designated operations. The same
outside calls and terminal filter are used throughout the replacements. -/
theorem sourceSelectedSwitch_abs_le {K : ℕ} {X : Fin K → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (F : MultilinearMap ℝ X ℝ) (A : Finset (Fin K))
    (exactCall switched outside : ∀ i, X i) (cost : Fin K → ℝ)
    (hLocal : ∀ i ∈ A,
      |F (Function.update
        (sourceSwitchPrefix (A.piecewise exactCall outside) (A.piecewise switched outside) i.val)
        i (exactCall i - switched i))| ≤ cost i) :
    |F (A.piecewise exactCall outside) - F (A.piecewise switched outside)| ≤ ∑ i ∈ A, cost i := by
  classical
  rw [sourceSwitch_telescoping]
  let term (i : Fin K) := F (Function.update
    (sourceSwitchPrefix (A.piecewise exactCall outside) (A.piecewise switched outside) i.val) i
    (A.piecewise exactCall outside i - A.piecewise switched outside i))
  change |∑ i,term i| ≤ _
  have hZero (i : Fin K) (hi : i ∉ A) : term i = 0 := by
    apply MultilinearMap.map_coord_zero _ i
    simp [Finset.piecewise_eq_of_notMem, hi]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => hZero i hi)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
    simpa only [term,Finset.piecewise_eq_of_mem _ _ _ hi] using hLocal i hi)

/-- Sum the local estimates over the selected subsets, including a stopped
expansion where a subset determines which outside calls are real. -/
theorem sourceWindowSwitch_abs_le {K : ℕ} {X : Fin K → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (subsets : Finset (Finset (Fin K))) (F : Finset (Fin K) → MultilinearMap ℝ X ℝ)
    (exactCall switched : ∀ i, X i) (outside : Finset (Fin K) → ∀ i, X i)
    (cost : Finset (Fin K) → Fin K → ℝ)
    (hLocal : ∀ A ∈ subsets, ∀ i ∈ A,
      |F A (Function.update
        (sourceSwitchPrefix (A.piecewise exactCall (outside A)) (A.piecewise switched (outside A)) i.val)
        i (exactCall i - switched i))| ≤ cost A i) :
    |∑ A ∈ subsets, (F A (A.piecewise exactCall (outside A)) - F A (A.piecewise switched (outside A)))| ≤
      ∑ A ∈ subsets, ∑ i ∈ A, cost A i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun A hA => sourceSelectedSwitch_abs_le (F A) A exactCall switched (outside A) (cost A) (hLocal A hA)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePolarizationCircuit


set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 850000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

private def cvqcPrivate5_polarizationPhase (n : ℕ) (z : Fin 4) : Layered (n+1) :=
  singletonLayers [List.replicate z.val (.s 0)]

private def cvqcPrivate5_polarizationRawCircuit {n : ℕ} (a b : Layered n) (z : Fin 4) : Layered (n+1+1) :=
  Steane.embedCircuit (coreWire (n+1) 1) [[.h 0]] ++ nativeCircuitChoice a b ++
    Steane.embedCircuit (coreWire (n+1) 1) (cvqcPrivate5_polarizationPhase n z ++ [[.h 0]])

/-- A native realization of the phase-weighted sum of two circuits on a
common live register. Its zero postselection uses a single control and
one common scratch wire. -/
def nativeSourcePolarizationCircuit {n : ℕ} (a b : Layered n) (z : Fin 4) : Layered (n+1+1) :=
  singletonLayers [(cvqcPrivate5_polarizationRawCircuit a b z).flatten]

/-- The postselection readout wire. The other new wire returns to zero. -/
def sourcePolarizationControl (n : ℕ) : Fin (n+1+1) := coreWire (n+1) 1 0

theorem nativeSourcePolarizationCircuit_valid {n : ℕ} (a b : Layered n) (z : Fin 4) :
    ∀ l ∈ nativeSourcePolarizationCircuit a b z, LayerOk l := singletonLayers_layerOk _

theorem nativeSourcePolarizationCircuit_numInstr_le {n : ℕ} (a b : Layered n) (z : Fin 4) :
    numInstr (nativeSourcePolarizationCircuit a b z) ≤ 75 * (numInstr a + numInstr b) + 7 := by
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u++v) = numInstr u + numInstr v := by simp [numInstr]
  have hFlat {m : ℕ} (u : Layered m) : u.flatten.length = numInstr u := by simp [numInstr,List.length_flatten]
  have hChoice := nativeCircuitChoice_numInstr_le a b
  have hZ := z.isLt
  rw [nativeSourcePolarizationCircuit,singletonLayers_numInstr]
  change (cvqcPrivate5_polarizationRawCircuit a b z).flatten.length ≤ _
  simp only [hFlat,cvqcPrivate5_polarizationRawCircuit,hApp,NativeRoutedLookup.embedCircuit_numInstr,
    cvqcPrivate5_polarizationPhase,singletonLayers_numInstr]
  have hOne : numInstr ([[.h 0]] : Layered (n+1)) = 1 := rfl
  have hRep : numInstr [List.replicate z.val (Instr.s (0 : Fin (n+1)))] = z.val := by
    simp [numInstr]
  rw [hOne,hRep]
  omega

private theorem cvqcPrivate5_phase_polarization_run {n : ℕ} (z : Fin 4) (ψ : QState (n+1)) (u : Bool) (x : Qubits n) :
    runLayered (cvqcPrivate5_polarizationPhase n z) ψ (controlCons u x) = (if u then zPhase z else 1) * ψ (controlCons u x) := by
  rw [cvqcPrivate5_polarizationPhase,singletonLayers_run]
  change runLayer (List.replicate z.val (Instr.s (0 : Fin (n+1)))) ψ (controlCons u x) = _
  rw [repeatedOneWire (.s 0) sMat 0 rfl]
  have hDiag : sMat = Matrix.diagonal (fun b : Bool => if b then Complex.I else 1) := by
    ext p q
    cases p <;> cases q <;> simp [sMat]
  have h0 : controlCons u x 0 = u := rfl
  have hx : Function.update (controlCons u x) 0 u = controlCons u x := by
    exact Function.update_eq_self 0 (controlCons u x)
  rw [hDiag,Matrix.diagonal_pow]
  cases u <;> simp [apply1,h0,hx,zPhase]

private noncomputable def cvqcPrivate5_polarizationScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem cvqcPrivate5_polarizationScale_sq : cvqcPrivate5_polarizationScale ^ 2 = (2⁻¹ : ℂ) := by
  unfold cvqcPrivate5_polarizationScale
  rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The zero-control amplitude is exactly `(A+zB)ψ/2` for arbitrary
live amplitudes, including external quantum references. The scratch
wire is zero in the returned `choiceFresh` state. -/
theorem nativeSourcePolarizationCircuit_run {n : ℕ} (a b : Layered n) (z : Fin 4) (ψ : QState n) :
    ∃ φ : QState (n+1),
      runLayered (nativeSourcePolarizationCircuit a b z) (choiceFresh (zeroControlInput ψ)) = choiceFresh φ ∧
      ∀ x : Qubits n, φ (controlCons false x) =
        (2⁻¹ : ℂ) * (runLayered a ψ x + zPhase z * runLayered b ψ x) := by
  let θ := runLayered [[Instr.h (0 : Fin (n+1))]] (zeroControlInput ψ)
  let selected : QState (n+1) := fun u => runLayered (if u 0 then b else a)
    (fun x => θ (controlCons (u 0) x)) (Fin.tail u)
  let phase := runLayered (cvqcPrivate5_polarizationPhase n z) selected
  let φ := runLayered [[Instr.h (0 : Fin (n+1))]] phase
  have hApp {m : ℕ} (p q : Layered m) (v : QState m) : runLayered (p++q) v = runLayered q (runLayered p v) :=
    List.foldl_append
  refine ⟨φ, ?_, ?_⟩
  · rw [nativeSourcePolarizationCircuit,singletonLayers_run]
    change runLayer (cvqcPrivate5_polarizationRawCircuit a b z).flatten _ = _
    rw [← runLayered_eq_runLayer_flatten]
    simp only [cvqcPrivate5_polarizationRawCircuit,hApp,choiceFresh,withPacket_embed]
    change runLayered (Steane.embedCircuit (coreWire (n+1) 1) (cvqcPrivate5_polarizationPhase n z ++ [[.h 0]]))
      (runLayered (nativeCircuitChoice a b) (choiceFresh θ)) = choiceFresh φ
    rw [nativeCircuitChoice_run]
    change runLayered (Steane.embedCircuit (coreWire (n+1) 1) (cvqcPrivate5_polarizationPhase n z ++ [[.h 0]]))
      (withPacket selected (fun _ => false)) = _
    rw [withPacket_embed,hApp]
    rfl
  · intro x
    have hPulse (u : Bool) : (fun y => θ (controlCons u y)) = cvqcPrivate5_polarizationScale • ψ := by
      funext y
      change runLayered [[Instr.h 0]] (zeroControlInput ψ) (controlCons u y) = _
      rw [controlHadamard_run]
      cases u <;> simp [hadamard,zeroControlInput,controlCons,cvqcPrivate5_polarizationScale,Pi.smul_apply,smul_eq_mul]
    have hSelect (u : Bool) (y : Qubits n) : selected (controlCons u y) =
        cvqcPrivate5_polarizationScale * runLayered (if u then b else a) ψ y := by
      change runLayered (if u then b else a) (fun x => θ (controlCons u x)) y = _
      rw [hPulse,Steane.runLayered_smul]
      rfl
    change runLayered [[Instr.h 0]] phase (controlCons false x) = _
    rw [controlHadamard_run,Fintype.sum_bool]
    simp only [phase,cvqcPrivate5_phase_polarization_run,hSelect,Bool.false_eq_true,if_false,if_true,one_mul]
    have hf : hadamard false false = cvqcPrivate5_polarizationScale := by simp [hadamard,cvqcPrivate5_polarizationScale]
    have ht : hadamard false true = cvqcPrivate5_polarizationScale := by simp [hadamard,cvqcPrivate5_polarizationScale]
    rw [hf,ht]
    linear_combination (runLayered a ψ x + zPhase z * runLayered b ψ x) * cvqcPrivate5_polarizationScale_sq

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePolarizedFlags


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private def cvqcPrivate6_sourceFlagsToFlip {n k : ℕ} (flag : Fin k ↪ Fin n) (bits : Qubits k) : List (Fin n) :=
  ((List.finRange k).filter (fun i => !(bits i))).map flag

/-- Align each accepted good/bad flag with the same output record on both
polarization arms. The measured branch selection stays in the final
acceptance event, with its actual unnormalized probability. -/
def sourceAlignAcceptedFlags {n k : ℕ} (flag : Fin k ↪ Fin n) (bits : Qubits k) : Layered n :=
  singletonLayers [(cvqcPrivate6_sourceFlagsToFlip flag bits).map Instr.x]

theorem sourceAlignAcceptedFlags_size {n k : ℕ} (flag : Fin k ↪ Fin n) (bits : Qubits k) :
    numInstr (sourceAlignAcceptedFlags flag bits) ≤ k := by
  rw [sourceAlignAcceptedFlags,singletonLayers_numInstr]
  simp only [numInstr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,cvqcPrivate6_sourceFlagsToFlip,List.length_map]
  exact (List.length_filter_le ..).trans_eq List.length_finRange

/-- A common all-true output flag string reads exactly the original
chosen source branch, without altering the actual raw reply record. -/
theorem sourceAlignAcceptedFlags_apply {n k : ℕ} (flag : Fin k ↪ Fin n) (bits : Qubits k)
    (ψ : QState n) (x : Qubits n) (hFlags : ∀ i, x (flag i) = true) :
    runLayered (sourceAlignAcceptedFlags flag bits) ψ x = ψ (Steane.replaceBits flag x bits) := by
  let writes := cvqcPrivate6_sourceFlagsToFlip flag bits
  have hNo : writes.Nodup := ((List.nodup_finRange k).filter _).map flag.injective
  rw [sourceAlignAcceptedFlags,singletonLayers_run]
  change runLayer (writes.map Instr.x) ψ x = _
  rw [xWord_run writes hNo]
  apply congrArg ψ
  funext j
  by_cases h : j ∈ Set.range flag
  · obtain ⟨i,rfl⟩ := h
    have hf : flag i ∈ writes ↔ bits i = false := by
      constructor
      · intro hi
        obtain ⟨t,ht,he⟩ := List.mem_map.mp hi
        have hti : t = i := flag.injective he
        subst t
        have hb := (List.mem_filter.mp ht).2
        cases he : bits i
        · rfl
        · simp only [he,Bool.not_true,Bool.false_eq_true] at hb
      · intro hi
        exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,by simp only [hi,Bool.not_false]⟩,rfl⟩
    rw [hFlags,Steane.replaceBits_inside]
    cases hi : bits i <;> simp [hf,hi]
  · have hOff : j ∉ writes := fun hj => by
      obtain ⟨i,_,he⟩ := List.mem_map.mp hj
      exact h ⟨i,he⟩
    rw [Steane.replaceBits_outside _ _ _ _ h,decide_eq_false_iff_not.mpr hOff,Bool.xor_false]

/-- A physical polarization arm can end on a shared accepted flag slice
regardless of the chosen good/bad pattern. The original measured branch
amplitudes enter before the half-sum and the single final postselection. -/
theorem nativeSourcePolarization_alignedFlags {n k : ℕ} (a b : Layered n) (flag : Fin k ↪ Fin n)
    (left right : Qubits k) (z : Fin 4) (ψ : QState n) :
    let G := nativeSourcePolarizationCircuit (a++sourceAlignAcceptedFlags flag left) (b++sourceAlignAcceptedFlags flag right) z
    numInstr G ≤ 75*(numInstr a+numInstr b+2*k)+7 ∧
    ∃ φ : QState (n+1), runLayered G (choiceFresh (zeroControlInput ψ)) = choiceFresh φ ∧
      ∀ x : Qubits n, (∀ i, x (flag i) = true) → φ (controlCons false x) =
        (2⁻¹ : ℂ)*(runLayered a ψ (Steane.replaceBits flag x left)+
          zPhase z*runLayered b ψ (Steane.replaceBits flag x right)) := by
  intro G
  constructor
  · have hApp {m : ℕ} (u v : Layered m) : numInstr (u++v) = numInstr u+numInstr v := by simp [numInstr]
    refine (nativeSourcePolarizationCircuit_numInstr_le _ _ z).trans ?_
    rw [hApp,hApp]
    have hl := sourceAlignAcceptedFlags_size flag left
    have hr := sourceAlignAcceptedFlags_size flag right
    omega
  · obtain ⟨φ,hRun,hAct⟩ := nativeSourcePolarizationCircuit_run (a++sourceAlignAcceptedFlags flag left)
      (b++sourceAlignAcceptedFlags flag right) z ψ
    refine ⟨φ,hRun,?_⟩
    intro x hx
    have hApp {m : ℕ} (u v : Layered m) (ξ : QState m) : runLayered (u++v) ξ = runLayered v (runLayered u ξ) := List.foldl_append
    rw [hAct,hApp,hApp,sourceAlignAcceptedFlags_apply flag left _ _ hx,sourceAlignAcceptedFlags_apply flag right _ _ hx]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedContinuationRecord


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic NativeLabel NativeFiniteChoice HonestSourceEval

/-- The continuation reuses the original requested mode and tag coin fields,
and reads the independent twirl bits and the original full family outcome. -/
def rspMarkedContinuationInput (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily)
    (mode : RSPComputationMode) (equator : Fin 4) {bits : ℕ} (tags : Qubits (tagSampleBits bits))
    (twirl : Qubits 19) (phase : Bool) : Str :=
  tup [rspMarkedPolicyWord prior d marked family, unary (markedModeIndex (mode, equator)).val,
    List.ofFn tags, List.ofFn twirl ++ [phase]]

/-- The same bounded-stack program writes the literal 54 control bits of
any marked continuation. The output is sufficient for the native selector. -/
theorem rspMarkedContinuationRecord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily)
        (mode : RSPComputationMode) (equator : Fin 4) {bits : ℕ} (tags : Qubits (tagSampleBits bits))
        (twirl : Qubits 19) (phase : Bool),
        let choice : MarkedContinuationSetting := ⟨sourceSubstitution prior d marked family,
          rspPreparationAxes mode equator (sampleRSPTagAxes bits tags), twirl, phase⟩
        f (rspMarkedContinuationInput prior d marked family mode equator tags twirl phase) = List.ofFn choice.record := by
  obtain ⟨policy, hPolicy, hp⟩ := rspMarkedPolicyFunction_polytime (fun p => List.ofFn (markedContinuationPolicyCode p))
  obtain ⟨axis, hAxis, ha⟩ := rspMarkedDefectAxesCode_polytime
  choose field hField hf using (fun j : Fin 4 => tupField_polytime j)
  let original (w : Str) := tup [field 1 w, tup [unary (0 : Fin 21).val, field 2 w]]
  have hZero : PolyTimeComputable (fun _ : Str => unary (0 : Fin 21).val) := by
    have hEq : StringTransducers.rewriteBits [] [] (fun _ => []) = (fun _ : Str => unary (0 : Fin 21).val) := by
      funext w
      simp [StringTransducers.rewriteBits, unary]
    exact hEq ▸ StringTransducers.rewriteBits_polytime ..
  have hOriginal : PolyTimeComputable original := (hField 1).tup2 (hZero.tup2 (hField 2))
  refine ⟨fun w => policy (field 0 w) ++ axis (original w) ++ field 3 w,
    ((hPolicy.comp (hField 0)).append (hAxis.comp hOriginal)).append (hField 3), ?_⟩
  intro prior d marked family mode equator bits tags twirl phase
  let input := rspMarkedContinuationInput prior d marked family mode equator tags twirl phase
  let t : MarkedContinuationSetting := ⟨sourceSubstitution prior d marked family,
    rspPreparationAxes mode equator (sampleRSPTagAxes bits tags), twirl, phase⟩
  have hRead (j : Fin 4) : field j input = (![rspMarkedPolicyWord prior d marked family,
      unary (markedModeIndex (mode, equator)).val, List.ofFn tags, List.ofFn twirl ++ [phase]] : Fin 4 → Str) j :=
    hf j ![rspMarkedPolicyWord prior d marked family, unary (markedModeIndex (mode, equator)).val,
      List.ofFn tags, List.ofFn twirl ++ [phase]]
  change policy (field 0 input) ++ axis (original input) ++ field 3 input = List.ofFn t.record
  rw [t.record_asList]
  simp only [original, hRead]
  change policy (rspMarkedPolicyWord prior d marked family) ++
      axis (tup [unary (markedModeIndex (mode, equator)).val, tup [unary (0 : Fin 21).val, List.ofFn tags]]) ++
      (List.ofFn twirl ++ [phase]) = _
  rw [hp, ha mode equator 0 bits tags]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceDefectPolarized


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

private def cvqcPrivate8_defectFlagEmbedding (n : ℕ) : Fin 1 ↪ Fin (regularTagWidth n) :=
  ⟨fun _ => retainedDefectWire n,fun i j _ => Subsingleton.elim i j⟩

private theorem cvqcPrivate8_defectFlag_update {n : ℕ} (x : Qubits (regularTagWidth n)) (b c : Bool) :
    Steane.replaceBits (cvqcPrivate8_defectFlagEmbedding n) (Function.update x (retainedDefectWire n) b) (fun _ => c) =
      Function.update x (retainedDefectWire n) c := by
  funext j
  by_cases h : j = retainedDefectWire n
  · subst j
    exact (Steane.replaceBits_inside (cvqcPrivate8_defectFlagEmbedding n) _ _ (0 : Fin 1)).trans (by simp only [Function.update_self])
  · have hj : j ∉ Set.range (cvqcPrivate8_defectFlagEmbedding n) := fun ⟨i,he⟩ => h he.symm
    rw [Steane.replaceBits_outside _ _ _ _ hj,Function.update_of_ne h,Function.update_of_ne h]

/-- The literal good/bad source marker implements both arms of the
paired defect on the same accepted output record. The two arms keep
the same encrypted reply and old decoded label before their common
postselected interference. -/
theorem nativeDefectSide_physical_polarized {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (input : QState n) (pair : Fin 3) (z : Fin 4) :
    let lab := oldSourceLabel S κ L first axes decode r
    let question := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ
      compiledCHSHFirstState S κ L (Question.frameWidth 9) first question input r)
    let marker := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
    let left := (sourceDefectPair pair).1
    let right := (sourceDefectPair pair).2
    let flag := cvqcPrivate8_defectFlagEmbedding n
    let circuit := nativeSourcePolarizationCircuit (marker++sourceAlignAcceptedFlags flag (fun _ => left))
        (marker++sourceAlignAcceptedFlags flag (fun _ => right)) z
    numInstr circuit ≤ 75*(2*numInstr marker+2)+7 ∧
    ∃ φ : QState (regularTagWidth n+1),
      runLayered circuit (choiceFresh (zeroControlInput ψ)) = choiceFresh φ ∧
      ∀ p : RetainedBasis n,
        let x := (retainedLayoutBasis n).symm p
        x (retainedDefectWire n) = false →
        φ (controlCons false (Function.update x (retainedDefectWire n) true)) =
          (2⁻¹ : ℂ)*((nativeDefectSideOperator S κ L first next anchor axes decode left r *ᵥ input) p+
            zPhase z*(nativeDefectSideOperator S κ L first next anchor axes decode right r *ᵥ input) p) := by
  intro lab question ψ marker left right flag circuit
  obtain ⟨hSize,φ,hRun,hAct⟩ := nativeSourcePolarization_alignedFlags marker marker flag (fun _ => left) (fun _ => right) z ψ
  change numInstr circuit ≤ 75*(numInstr marker+numInstr marker+2*1)+7 at hSize
  refine ⟨by omega,φ,hRun,?_⟩
  intro p x hx
  let a := Function.update x (retainedDefectWire n) true
  have hAct' := hAct a (fun _ => Function.update_self _ _ _)
  change φ (controlCons false a) = (2⁻¹ : ℂ)*(runLayered marker ψ (Steane.replaceBits flag a (fun _ => left))+
    zPhase z*runLayered marker ψ (Steane.replaceBits flag a (fun _ => right))) at hAct'
  have hLeft := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode left r input) p
  have hRight := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode right r input) p
  change (if x (retainedDefectWire n) then 0 else runLayered marker ψ (Function.update x (retainedDefectWire n) left)) = _ at hLeft
  change (if x (retainedDefectWire n) then 0 else runLayered marker ψ (Function.update x (retainedDefectWire n) right)) = _ at hRight
  simp only [hx,Bool.false_eq_true,if_false] at hLeft hRight
  have hReplaceL : Steane.replaceBits flag a (fun _ => left) = Function.update x (retainedDefectWire n) left := cvqcPrivate8_defectFlag_update x true left
  have hReplaceR : Steane.replaceBits flag a (fun _ => right) = Function.update x (retainedDefectWire n) right := cvqcPrivate8_defectFlag_update x true right
  rw [hReplaceL,hReplaceR,hLeft,hRight] at hAct'
  exact hAct'

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedRecordPorts


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeTapeTemplate Turing
open scoped Matrix
open BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- These are the actual value ports of the bounded-stack program's output,
with each presence bit omitted from the selector record. -/
noncomputable def markedProgramRecordPorts {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t)) (hFit : size ≤ cap) : Fin size ↪ Fin m :=
  (Fin.castLEEmb hFit).trans ((payloadWire cap).trans ((Padded.outputWire M.toTM2ComputableAux cap t).trans L.work))

/-- Running the actual reversible formatter installs a fixed-width private
record on its declared port embedding and preserves all outside wires. -/
theorem markedProgramRecord_basis_family {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hFit : size ≤ cap) (w : Template tape) (word : Str) (record : Qubits size)
    (hLength : word.length = w.length) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) (hOutput : f word = List.ofFn record) :
    ∃ z, ∀ x : Qubits m, (∀ j, x (L.work j) = false) → instantiate (x ∘ L.source) w = word →
      let y := Steane.replaceBits L.work x z
      runLayered (programCircuit M cap t L w) (basisAmplitudes x) = basisAmplitudes y ∧
        y ∘ markedProgramRecordPorts M L hFit = record ∧
        ∀ j, j ∉ Set.range L.work → y j = x j := by
  obtain ⟨z, hOut, hRun⟩ := programCircuit_basis_family M cap t L w word hLength hTime hCap
  refine ⟨z, fun x hx hWord => ⟨hRun x hx hWord, ?_, fun j hj => Steane.replaceBits_outside _ _ _ _ hj⟩⟩
  funext j
  let i : Fin cap := Fin.castLE hFit j
  let wire := Padded.outputWire M.toTM2ComputableAux cap t (payloadWire cap i)
  change Steane.replaceBits L.work x z (L.work wire) = record j
  rw [Steane.replaceBits_inside]
  have hRead := congrFun hOut (payloadWire cap i)
  change z wire = paddedBank cap (f word) (payloadWire cap i) at hRead
  have hIndex : i.val < (List.ofFn record).length := by
    change j.val < (List.ofFn record).length
    simpa only [List.length_ofFn] using j.isLt
  rw [hRead, paddedBank_payload, hOutput, List.getD_eq_getElem _ _ hIndex]
  simp only [i, List.getElem_ofFn, Fin.eta, Fin.val_castLE]

/-- An occupied formatter output reads the record of its own original
raw-history branch, even if other branches use different program words. -/
theorem markedProgramRecord_occupied {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hFit : size ≤ cap) (w : Template tape) (record : Qubits m → Qubits size)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (ψ : QState m) (hBlank : ∀ a, ψ a ≠ 0 → ∀ j, a (L.work j) = false)
    (hOutput : ∀ a, ψ a ≠ 0 → f (instantiate (a ∘ L.source) w) = List.ofFn (record a))
    (y : Qubits m) (hy : runLayered (programCircuit M cap t L w) ψ y ≠ 0) :
    let a := Steane.replaceBits L.work y (fun _ => false)
    ψ a ≠ 0 ∧ (∀ j, j ∉ Set.range L.work → y j = a j) ∧
      y ∘ markedProgramRecordPorts M L hFit = record a := by
  intro a
  obtain ⟨ha,hSame,hBank⟩ := programCircuit_occupied M L w hTime hCap ψ hBlank y hy
  refine ⟨ha,hSame,?_⟩
  funext j
  let k : Fin cap := Fin.castLE hFit j
  have hRead := congrFun hBank (payloadWire cap k)
  change y (markedProgramRecordPorts M L hFit j) =
    paddedBank cap (f (instantiate (a ∘ L.source) w)) (payloadWire cap k) at hRead
  change y (markedProgramRecordPorts M L hFit j) = record a j
  have hk : k.val < (List.ofFn (record a)).length := by
    change j.val < (List.ofFn (record a)).length
    simpa only [List.length_ofFn] using j.isLt
  rw [hRead,paddedBank_payload,hOutput a ha,List.getD_eq_getElem _ _ hk]
  simp only [k,List.getElem_ofFn,Fin.eta,Fin.val_castLE]

/-- On an arbitrary coherent input supported on a fixed private formatting
fiber, an occupied output has the exact selected record and a preimage
with the same complete spectator coordinates. -/
theorem markedProgramRecord_support {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hFit : size ≤ cap) (w : Template tape) (word : Str) (record : Qubits size)
    (hLength : word.length = w.length) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) (hOutput : f word = List.ofFn record)
    (ψ : QState m) (hSupport : ∀ a, ψ a ≠ 0 →
      (∀ j, a (L.work j) = false) ∧ instantiate (a ∘ L.source) w = word)
    (y : Qubits m) (hy : runLayered (programCircuit M cap t L w) ψ y ≠ 0) :
    y ∘ markedProgramRecordPorts M L hFit = record ∧
      ∃ a, ψ a ≠ 0 ∧ ∀ j, j ∉ Set.range L.work → y j = a j := by
  classical
  obtain ⟨z, hz⟩ := markedProgramRecord_basis_family M L hFit w word record hLength hTime hCap hOutput
  have hExpand : ψ = ∑ a : Qubits m, ψ a • basisAmplitudes a := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha
      exact if_neg ha.symm
    · simp
  have hNonzero : ∃ a : Qubits m, ψ a ≠ 0 ∧ y = Steane.replaceBits L.work a z := by
    by_contra hn
    apply hy
    have hRun : runLayered (programCircuit M cap t L w) ψ =
        ∑ a : Qubits m, ψ a • runLayered (programCircuit M cap t L w) (basisAmplitudes a) := by
      conv_lhs => rw [hExpand]
      rw [← nativeCircuitLinear_apply, map_sum]
      simp only [map_smul, nativeCircuitLinear_apply]
    rw [hRun, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : ψ a = 0
    · simp [ha]
    · obtain ⟨hc, hw⟩ := hSupport a ha
      have hBasis := (hz a hc hw).1
      rw [hBasis]
      simp only [Pi.smul_apply, smul_eq_mul, basisAmplitudes, if_neg (fun h => hn ⟨a, ha, h⟩), mul_zero]
  obtain ⟨a, ha, rfl⟩ := hNonzero
  obtain ⟨hc, hw⟩ := hSupport a ha
  obtain ⟨_, hRead, hKeep⟩ := hz a hc hw
  exact ⟨hRead, a, ha, hKeep⟩

/-- The marks, original requested axes and private twirl bits are installed
on precisely the input embedding of the native continuation selector. -/
theorem rspMarkedContinuationRecord_native {m tape cap t : ℕ}
    (a : NativeLabel.MarkedContinuationSetting) (w : Template tape) (msg : Str)
    (hLength : msg.length = w.length) (hFit : 54 ≤ cap)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (hCode : f msg = List.ofFn a.record) :
    ∃ z, ∀ x : Qubits m, (∀ j, x (L.work j) = false) → instantiate (x ∘ L.source) w = msg →
      let y := Steane.replaceBits L.work x z
      runLayered (programCircuit M cap t L w) (basisAmplitudes x) = basisAmplitudes y ∧
        y ∘ markedProgramRecordPorts M L hFit = a.record ∧
        ∀ j, j ∉ Set.range L.work → y j = x j :=
  markedProgramRecord_basis_family M L hFit w msg a.record hLength hTime hCap hCode

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedFormatter


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- Only the two uniform private formatting outputs feed this transfer.
Their flags, chosen family, and source ciphertext remain in their own records. -/
structure MarkedFormatterPorts (extra : ℕ) where
  defect : Fin 36 ↪ Fin extra
  continuation : Fin 54 ↪ Fin extra
  disjoint : ∀ i j, defect i ≠ continuation j

namespace MarkedFormatterPorts

private def cvqcPrivate10_source {extra : ℕ} (S : MarkedFormatterPorts extra) : (Fin 36 ⊕ Fin 54) ↪ Fin extra :=
  ⟨Sum.elim S.defect S.continuation, by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (S.defect.injective h)
    · exact (S.disjoint _ _ h).elim
    · exact (S.disjoint _ _ h.symm).elim
    · exact congrArg Sum.inr (S.continuation.injective h)⟩

private def cvqcPrivate10_target (n : ℕ) : (Fin 36 ⊕ Fin 54) ↪ Fin (width n) :=
  let out : (Fin 36 ⊕ Fin 54) → Fin (width n) := Sum.elim
    (fun j => (NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm j))) ((NativeMarkedKeepLayout.continuation n).record)
  ⟨out, by
    intro a b h
    cases a with
    | inl j =>
      cases b with
      | inl k =>
        have hs := Sum.inr.inj ((NativeMarkedKeepLayout.defect n).record.injective h)
        exact congrArg Sum.inl (markedDefectPayloadIndex.symm.injective hs)
      | inr k =>
        have hLeft : ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm j))).val < regularTagWidth n + 37 := by
          change regularTagWidth n + (defectRecordIndex.symm (.inr (markedDefectPayloadIndex.symm j))).val < _
          exact Nat.add_lt_add_left (defectRecordIndex.symm _).isLt _
        have hRight : regularTagWidth n + 87 ≤ ((NativeMarkedKeepLayout.continuation n).record k).val := by
          change regularTagWidth n + 87 ≤ regularTagWidth n + 87 + k.val
          omega
        have he := congrArg Fin.val h
        change ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm j))).val = ((NativeMarkedKeepLayout.continuation n).record k).val at he
        omega
    | inr j =>
      cases b with
      | inr k => exact congrArg Sum.inr ((NativeMarkedKeepLayout.continuation n).record.injective h)
      | inl k =>
        have hLeft : regularTagWidth n + 87 ≤ ((NativeMarkedKeepLayout.continuation n).record j).val := by
          change regularTagWidth n + 87 ≤ regularTagWidth n + 87 + j.val
          omega
        have hRight : ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm k))).val < regularTagWidth n + 37 := by
          change regularTagWidth n + (defectRecordIndex.symm (.inr (markedDefectPayloadIndex.symm k))).val < _
          exact Nat.add_lt_add_left (defectRecordIndex.symm _).isLt _
        have he := congrArg Fin.val h
        change ((NativeMarkedKeepLayout.continuation n).record j).val = ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm k))).val at he
        omega⟩

def layout {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) :
    NativeWireGather.Layout (arenaWidth n rounds extra) 90 90 where
  input := (finSumFinEquiv.symm.toEmbedding.trans S.cvqcPrivate10_source).trans (arenaTail n rounds extra)
  output := (finSumFinEquiv.symm.toEmbedding.trans (cvqcPrivate10_target n)).trans (attemptPlacement n rounds extra i)
  disjoint a b h := arenaTail_off_attempt n rounds extra i (S.cvqcPrivate10_source (finSumFinEquiv.symm a))
    ⟨cvqcPrivate10_target n (finSumFinEquiv.symm b), h.symm⟩
  route := some

theorem output_cases {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) (j : Fin 90) :
    (∃ q, (S.layout i).output j = attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) ∨
    (∃ q, (S.layout i).output j = attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.continuation n).record q)) := by
  rcases hq : (finSumFinEquiv.symm j : Fin 36 ⊕ Fin 54) with q | q
  · refine Or.inl ⟨markedDefectPayloadIndex.symm q,?_⟩
    change attemptPlacement n rounds extra i (cvqcPrivate10_target n (finSumFinEquiv.symm j)) = _
    rw [hq]
    rfl
  · refine Or.inr ⟨q,?_⟩
    change attemptPlacement n rounds extra i (cvqcPrivate10_target n (finSumFinEquiv.symm j)) = _
    rw [hq]
    rfl

theorem output_off_outcome {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (j : Fin 90) (w : NativeMarkedOutcome.Wire) :
    (S.layout i).output j ≠ attemptPlacement n rounds extra i (outcome n w) := by
  intro h
  obtain ⟨q,hq⟩ | ⟨q,hq⟩ := S.output_cases i j
  · exact defect_payload_off_outcome n q w ((attemptPlacement n rounds extra i).injective (hq.symm.trans h))
  · exact continuation_record_off_outcome n q w ((attemptPlacement n rounds extra i).injective (hq.symm.trans h))

/-- The diagnosis and continuation transfers address only the local
record banks, so they preserve the whole current extraction chart. -/
theorem output_off_chart {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) (j : Fin 90) :
    (S.layout i).output j ∉ Set.range ((NativeMarkedKeepLayout.defect n).data.trans
      (attemptPlacement n rounds extra i)) := by
  rintro ⟨k,hk⟩
  have he : (NativeMarkedKeepLayout.defect n).data k = cvqcPrivate10_target n (finSumFinEquiv.symm j) :=
    (attemptPlacement n rounds extra i).injective hk
  rcases hq : (finSumFinEquiv.symm j : Fin 36 ⊕ Fin 54) with a | a
  · rw [hq] at he
    exact (NativeMarkedKeepLayout.defect n).recordOff _ ⟨k,he⟩
  · rw [hq] at he
    exact (NativeMarkedKeepLayout.continuation n).recordOff a ⟨k,he⟩

/-- A fixed-size reversible transfer installs the exact formatter records
on the two native dispatcher layouts of the current attempt. -/
def circuit {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) : Layered (arenaWidth n rounds extra) :=
  NativeWireGather.circuit (S.layout i)

theorem circuit_size_le {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds) :
    numInstr (S.circuit (n := n) i) ≤ 90 := NativeWireGather.circuit_numInstr_le _

/-- The same transfer on arbitrary amplitudes preserves each basis fiber's
weight and moves the old record as an exact reversible basis permutation. -/
theorem circuit_apply {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (ψ : QState (arenaWidth n rounds extra)) (x : Qubits (arenaWidth n rounds extra)) :
    runLayered (S.circuit i) ψ (NativeWireGather.gatherBasis (S.layout i) x) = ψ x := by
  rw [circuit, NativeWireGather.run_circuit, NativeWireGather.gatherBasis_involution]

theorem formatter_keeps_tail {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (x : Qubits (arenaWidth n rounds extra)) (j : Fin extra) :
    NativeWireGather.gatherBasis (S.layout i) x (arenaTail n rounds extra j) = x (arenaTail n rounds extra j) := by
  apply NativeWireGather.gatherBasis_outside
  rintro ⟨k, hk⟩
  apply arenaTail_off_attempt n rounds extra i j
  exact ⟨cvqcPrivate10_target n (finSumFinEquiv.symm k), hk⟩

theorem gathered_records {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (x : Qubits (arenaWidth n rounds extra)) (measured : DefectSetting) (cont : MarkedContinuationSetting)
    (hZero : ∀ j, x ((S.layout (n := n) i).output j) = false)
    (hDefect : x ∘ arenaTail n rounds extra ∘ S.defect = markedDefectPayloadBits measured)
    (hCont : x ∘ arenaTail n rounds extra ∘ S.continuation = cont.record) :
    let y := NativeWireGather.gatherBasis (S.layout (n := n) i) x
    (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
        y (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) = defectRecordBit measured (.inr q)) ∧
      (y ∘ attemptPlacement n rounds extra i ∘ (NativeMarkedKeepLayout.continuation n).record = cont.record) := by
  let L := S.layout (n := n) i
  refine ⟨?_, ?_⟩
  · intro q
    let j := finSumFinEquiv (.inl (markedDefectPayloadIndex q) : Fin 36 ⊕ Fin 54)
    have hElem := NativeWireGather.gatherBasis_output L x j
    have hBlank : x (L.output j) = false := hZero j
    rw [hBlank, Bool.false_xor] at hElem
    have hIndex : finSumFinEquiv.symm j = (.inl (markedDefectPayloadIndex q) : Fin 36 ⊕ Fin 54) :=
      Equiv.symm_apply_apply _ _
    have hSrc : L.input j = arenaTail n rounds extra (S.defect (markedDefectPayloadIndex q)) := by
      change arenaTail n rounds extra (S.cvqcPrivate10_source (finSumFinEquiv.symm j)) = _
      rw [hIndex]
      rfl
    have hDst : L.output j = attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q)) := by
      change attemptPlacement n rounds extra i (cvqcPrivate10_target n (finSumFinEquiv.symm j)) = _
      rw [hIndex]
      change attemptPlacement n rounds extra i
        ((NativeMarkedKeepLayout.defect n).record (.inr (markedDefectPayloadIndex.symm (markedDefectPayloadIndex q)))) = _
      rw [Equiv.symm_apply_apply]
    have hRead := congrFun hDefect (markedDefectPayloadIndex q)
    change x (arenaTail n rounds extra (S.defect (markedDefectPayloadIndex q))) = _ at hRead
    rw [markedDefectPayloadBits, Equiv.symm_apply_apply] at hRead
    change NativeWireGather.gatherBasis L x (L.output j) = x (L.input j) at hElem
    rwa [hDst, hSrc, hRead] at hElem
  · funext q
    let j := finSumFinEquiv (.inr q : Fin 36 ⊕ Fin 54)
    have hElem := NativeWireGather.gatherBasis_output L x j
    have hBlank : x (L.output j) = false := hZero j
    rw [hBlank, Bool.false_xor] at hElem
    have hIndex : finSumFinEquiv.symm j = (.inr q : Fin 36 ⊕ Fin 54) := Equiv.symm_apply_apply _ _
    have hSrc : L.input j = arenaTail n rounds extra (S.continuation q) := by
      change arenaTail n rounds extra (S.cvqcPrivate10_source (finSumFinEquiv.symm j)) = _
      rw [hIndex]
      rfl
    have hDst : L.output j = attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.continuation n).record q) := by
      change attemptPlacement n rounds extra i (cvqcPrivate10_target n (finSumFinEquiv.symm j)) = _
      rw [hIndex]
      rfl
    have hRead := congrFun hCont q
    change x (arenaTail n rounds extra (S.continuation q)) = _ at hRead
    change NativeWireGather.gatherBasis L x (L.output j) = x (L.input j) at hElem
    rwa [hDst, hSrc, hRead] at hElem

theorem circuit_basis {n rounds extra : ℕ} (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (x : Qubits (arenaWidth n rounds extra)) (measured : DefectSetting) (cont : MarkedContinuationSetting)
    (hZero : ∀ j, x ((S.layout (n := n) i).output j) = false)
    (hDefect : x ∘ arenaTail n rounds extra ∘ S.defect = markedDefectPayloadBits measured)
    (hCont : x ∘ arenaTail n rounds extra ∘ S.continuation = cont.record) :
    ∃ y, runLayered (S.circuit i) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
        y (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) = defectRecordBit measured (.inr q)) ∧
      (y ∘ attemptPlacement n rounds extra i ∘ (NativeMarkedKeepLayout.continuation n).record = cont.record) := by
  obtain ⟨hd, hc⟩ := S.gathered_records i x measured cont hZero hDefect hCont
  exact ⟨_, NativeWireGather.run_basis _ _, hd, hc⟩

end MarkedFormatterPorts

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLocalPolarization


set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix ComplexOrder

/-- One phase-polarized physical source branch accepts the same raw
ciphertext reply and reconstructed label on both defect arms. -/
noncomputable def nativeFilteredPolarizedPair {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (label : Qubits 9) : Matrix (RetainedBasis n) (RetainedBasis n) ℂ :=
  ∑ r ∈ records, if label = preparationBits (oldSourceLabel S κ L first axes decode r) then
    let K := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r
    let J := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r
    let A := sourcePolarizedBranch K J z
    A * ρ * Aᴴ
  else 0

/-- Local polarization of a selected history gives its signed linear
source operation exactly, preserving the original packet filter. -/
theorem nativeSourceFilteredPair_localPolarization {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (pair : Fin 3) (label : Qubits 9) :
    nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair label =
      ∑ z : Fin 4, zPhase z • nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z ρ label := by
  simp only [nativeSourceFilteredPair,nativeFilteredPolarizedPair,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hv : label = preparationBits (oldSourceLabel S κ L first axes decode r)
  · simp only [if_pos hv]
    exact operator_polarization _ _ ρ
  · simp only [if_neg hv,smul_zero,Finset.sum_const_zero]

/-- The selected phase term is positive on any positive incoming
operator, even in the presence of arbitrary spectator entanglement. -/
theorem nativeFilteredPolarizedPair_pos {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : ρ.PosSemidef) (label : Qubits 9) :
    (nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z ρ label).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro r _
  split
  · exact hρ.mul_mul_conjTranspose_same _
  · exact Matrix.PosSemidef.zero

/-- On each physical record the phase-polarized matrix is the exact
native accepted ket, retaining the common normalized-marker slot. -/
theorem nativeDefectSide_physical_polarized_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (input : QState n) (pair : Fin 3) (z : Fin 4) :
    let lab := oldSourceLabel S κ L first axes decode r
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ
      compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r)
    let marker := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
    let left := (sourceDefectPair pair).1
    let right := (sourceDefectPair pair).2
    let flag : Fin 1 ↪ Fin (regularTagWidth n) := ⟨fun _ => retainedDefectWire n,fun i j _ => Subsingleton.elim i j⟩
    let circ := nativeSourcePolarizationCircuit (marker++sourceAlignAcceptedFlags flag (fun _ => left))
      (marker++sourceAlignAcceptedFlags flag (fun _ => right)) z
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode left r)
      (nativeDefectSideOperator S κ L first next anchor axes decode right r) z
    ∃ φ : QState (regularTagWidth n+1),
      runLayered circ (choiceFresh (zeroControlInput ψ)) = choiceFresh φ ∧
      ∀ v : RetainedBasis n,
        let x := (retainedLayoutBasis n).symm v
        x (retainedDefectWire n) = false →
        φ (controlCons false (Function.update x (retainedDefectWire n) true)) = (H *ᵥ input) v := by
  intro lab q ψ marker left right flag circ H
  obtain ⟨_,φ,hRun,hAct⟩ := nativeDefectSide_physical_polarized S κ L first next anchor axes decode r input pair z
  refine ⟨φ,hRun,?_⟩
  intro v x hx
  rw [hAct v hx]
  simp only [H,sourcePolarizedBranch,Matrix.smul_mulVec,Matrix.add_mulVec,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rfl

private theorem cvqcPrivate11_nativeWordChannel_complex_smul {n : ℕ} (g : Layered n) (z : ℂ)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) : nativeWordChannel g (z • ρ) = z • nativeWordChannel g ρ := by
  simp only [nativeWordChannel,LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_mul,Matrix.mul_smul]

private theorem cvqcPrivate11_forgetRetainedLabel_complex_smul (n : ℕ) (z : ℂ) (ρ : RetainedLabelBlocks n) :
    forgetRetainedLabel n (z • ρ) = z • forgetRetainedLabel n ρ := by
  ext x y
  simp only [forgetRetainedLabel,LinearMap.coe_mk,AddHom.coe_mk,Matrix.submatrix_apply,Pi.smul_apply,
    ← Finset.smul_sum,Matrix.smul_apply]

private theorem cvqcPrivate11_classicalReconstruction_complex_smul {n : ℕ} (axes : SourceAxisRequest)
    (z : ℂ) (ρ : RetainedDensity n) : classicalReconstruction axes (z • ρ) = z • classicalReconstruction axes ρ := by
  ext x y
  simp only [classicalReconstruction_apply,Matrix.smul_apply,cvqcPrivate11_nativeWordChannel_complex_smul]
  split <;> simp only [smul_zero]

private theorem cvqcPrivate11_measureRetainedLabel_complex_smul (n : ℕ) (axes : SourceAxisRequest) (z : ℂ) (ρ : RetainedDensity n) :
    measureRetainedLabel n axes (z • ρ) = z • measureRetainedLabel n axes ρ := by
  funext v
  change retainedAnswerBlock v (classicalReconstruction axes (z • ρ)) = z • retainedAnswerBlock v (classicalReconstruction axes ρ)
  rw [cvqcPrivate11_classicalReconstruction_complex_smul]
  unfold retainedAnswerBlock
  rw [show retainedReportDensity v (z • classicalReconstruction axes ρ) = z • retainedReportDensity v (classicalReconstruction axes ρ) from rfl,
    Matrix.mul_smul,Matrix.smul_mul]

private theorem cvqcPrivate11_defectOuterMap_complex_smul (n : ℕ) (axes : SourceAxisRequest) (i : Fin 19) (b : Bool) (z : ℂ)
    (ρ : RetainedDensity n) : defectOuterMap n axes i b (z • ρ) = z • defectOuterMap n axes i b ρ := by
  simp only [defectOuterMap,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    cvqcPrivate11_nativeWordChannel_complex_smul,← Finset.smul_sum,smul_comm ((1 / 2 : ℝ)^i.val) z _,cvqcPrivate11_measureRetainedLabel_complex_smul]

/-- The full local family may use old labels, reconstructed labels, or
forced-axis mixing and native twirl. Every such circuit uses the same
measured record on its two phase-polarized arms. -/
noncomputable def nativeSourceFilteredPolarizedFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (z : Fin 4) : RetainedLabelBlocks n :=
  match f.1.1 with
  | none =>
    let D := nativeFilteredPolarizedPair S κ L first next anchor axes decode (select (preparationQuestion 9 axes)) f.2 z ρ
    if f.1.2 then measureRetainedLabel n axes (forgetRetainedLabel n D) else D
  | some i =>
    let D := sourceAxisMean (fun W => forgetRetainedLabel n
      (nativeFilteredPolarizedPair S κ L first next anchor (forcedSourceAxes i W)
        decode (select (forcedSourceQuestion i W)) f.2 z ρ))
    defectOuterMap n axes i f.1.2 D

private theorem cvqcPrivate11_nativeSourceFilteredPair_localPolarization_blocks {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (pair : Fin 3) :
    nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair =
      ∑ z : Fin 4, zPhase z • nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z ρ := by
  funext label
  simp only [Finset.sum_apply,Pi.smul_apply]
  exact nativeSourceFilteredPair_localPolarization S κ L first next anchor axes decode records ρ pair label

/-- Each of the 120 signed families expands into four positive native
phase terms before the next prover round, with unchanged public support. -/
theorem nativeSourceFilteredFamily_localPolarization {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) :
    nativeSourceFilteredFamily S κ L first next anchor axes decode select ρ f =
      ∑ z : Fin 4, zPhase z • nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z := by
  have pairAct := fun a records pair => cvqcPrivate11_nativeSourceFilteredPair_localPolarization_blocks S κ L first next anchor a decode records ρ pair
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b <;> simp only [nativeSourceFilteredFamily,nativeSourceFilteredPolarizedFamily,Bool.false_eq_true,if_false,if_true,
      pairAct,map_sum,cvqcPrivate11_forgetRetainedLabel_complex_smul,cvqcPrivate11_measureRetainedLabel_complex_smul]
  | some i =>
    let D (W : SourceAxisRequest) (z : Fin 4) := forgetRetainedLabel n
      (nativeFilteredPolarizedPair S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) pair z ρ)
    let E := defectOuterMap n axes i b
    have hAct : (sourceAxisMean (fun W => forgetRetainedLabel n
        (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) ρ pair))) =
          ∑ z : Fin 4, zPhase z • sourceAxisMean (fun W => D W z) := by
      simp only [sourceAxisMean,pairAct,map_sum,cvqcPrivate11_forgetRetainedLabel_complex_smul,D,Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp only [smul_comm ((Fintype.card SourceAxisRequest : ℝ)⁻¹) (zPhase z) _]
    change E (sourceAxisMean _) = ∑ z : Fin 4, zPhase z • E (sourceAxisMean (fun W => D W z))
    rw [hAct,map_sum]
    simp only [E,cvqcPrivate11_defectOuterMap_complex_smul]

/-- Physical local phase maps preserve complex linearity on the operator
input so successive phases can be expanded before taking a real trace. -/
theorem nativeSourceFilteredPolarizedFamily_complex_smul {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (z : Fin 4) (c : ℂ) :
    nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select (c • ρ) f z =
      c • nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z := by
  have pairAct (a : SourceAxisRequest) (r : Finset (SourceRecord S κ L first)) (j : Fin 3) :
      nativeFilteredPolarizedPair S κ L first next anchor a decode r j z (c • ρ) =
        c • nativeFilteredPolarizedPair S κ L first next anchor a decode r j z ρ := by
    funext label
    simp only [nativeFilteredPolarizedPair,Pi.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp only [Matrix.mul_smul,Matrix.smul_mul,smul_zero]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b <;> simp only [nativeSourceFilteredPolarizedFamily,Bool.false_eq_true,if_false,if_true,pairAct,
      cvqcPrivate11_forgetRetainedLabel_complex_smul,cvqcPrivate11_measureRetainedLabel_complex_smul]
  | some i =>
    simp only [nativeSourceFilteredPolarizedFamily,pairAct,cvqcPrivate11_forgetRetainedLabel_complex_smul,sourceAxisMean,
      ← Finset.smul_sum,smul_comm ((Fintype.card SourceAxisRequest : ℝ)⁻¹) c _,cvqcPrivate11_defectOuterMap_complex_smul]

theorem nativeSourceFilteredFamilyMap_complex_smul {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (c : ℂ) :
    nativeSourceFilteredFamilyMap S κ L first next anchor axes decode select f (c • ρ) =
      c • nativeSourceFilteredFamilyMap S κ L first next anchor axes decode select f ρ := by
  simp only [nativeSourceFilteredFamilyMap_apply,nativeSourceFilteredFamily_localPolarization,
    nativeSourceFilteredPolarizedFamily_complex_smul,Finset.smul_sum,smul_comm (zPhase _) c _]

/-- The outcome-forgotten residual is complex-linear before applying the
final real part, so it can act between locally polarized physical calls. -/
theorem nativeSourceFilteredResidualMap_complex_smul {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (c : ℂ) :
    nativeSourceFilteredResidualMap S κ L first next anchor axes reference select (c • ρ) =
      c • nativeSourceFilteredResidualMap S κ L first next anchor axes reference select ρ := by
  have hState (q : Question 9) : nativeSourceFilteredQuestion S κ L first next anchor q (select q) (c • ρ) =
      c • nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ := by
    simp only [nativeSourceFilteredQuestion,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  have hTwirl (i : Fin 19) (X : RetainedDensity n) : sourceTwirlTerm (nativeTwirlGenerator n) i.val (c • X) =
    c • sourceTwirlTerm (nativeTwirlGenerator n) i.val X := by
    simp only [nativeSourceTwirlTerm_eq,cvqcPrivate11_nativeWordChannel_complex_smul,← Finset.smul_sum,
      smul_comm ((1 / 2 : ℝ)^i.val) c _,smul_comm (1 / 2 : ℝ) c _,← smul_sub]
  simp only [nativeSourceFilteredResidualMap_apply,hState,sourceAxisMean,← Finset.smul_sum,
    smul_comm ((Fintype.card SourceAxisRequest : ℝ)⁻¹) c _,← smul_sub,hTwirl,← smul_add,
    cvqcPrivate11_measureRetainedLabel_complex_smul]

theorem nativeSourceFilteredPolarizedFamily_add {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ σ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (z : Fin 4) :
    nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select (ρ+σ) f z =
      nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z +
        nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select σ f z := by
  have pairAct (a : SourceAxisRequest) (r : Finset (SourceRecord S κ L first)) (j : Fin 3) :
      nativeFilteredPolarizedPair S κ L first next anchor a decode r j z (ρ+σ) =
        nativeFilteredPolarizedPair S κ L first next anchor a decode r j z ρ +
          nativeFilteredPolarizedPair S κ L first next anchor a decode r j z σ := by
    funext label
    simp only [nativeFilteredPolarizedPair,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp only [Matrix.mul_add,Matrix.add_mul,zero_add]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b <;> simp only [nativeSourceFilteredPolarizedFamily,Bool.false_eq_true,if_false,if_true,pairAct,map_add]
  | some i =>
    simp only [nativeSourceFilteredPolarizedFamily,pairAct,map_add,sourceAxisMean,Finset.sum_add_distrib,smul_add]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedLabelHistory


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFiniteChoice

/-- A marked retained request exports either its own clipped decoded label
or the fresh reconstruction kept by the native reentry circuit. -/
def rspMarkedFinalLabelCode (policy : SourceSubstitution SourceDefectFamily) (oldLabel : Str) (newLabel : Qubits 9) : Str :=
  if markedReconstructsLabel policy then List.ofFn newLabel else markedDefectLabelCode oldLabel

theorem rspMarkedFinalLabelCode_read (policy : SourceSubstitution SourceDefectFamily) (oldLabel : Str)
    (newLabel : Qubits 9) (i : Fin 9) :
    (rspMarkedFinalLabelCode policy oldLabel newLabel).getD i.val false =
      if markedReconstructsLabel policy then newLabel i else markedDefectLabels oldLabel i := by
  unfold rspMarkedFinalLabelCode
  split
  · have hi : i.val < (List.ofFn newLabel).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    simp only [List.getElem_ofFn, Fin.eta]
  · exact markedDefectLabelCode_read oldLabel i

structure RSPMarkedAttemptRecord (S : QFHEScheme) (κ L bits : ℕ) where
  coins : RSPAttemptCoins S κ L bits
  raw : Str × Str
  policy : SourceSubstitution SourceDefectFamily
  reconstructed : Qubits 9

def rspReplayMarkedAttempt {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits) : RSPAttemptLog :=
  let request := rspAttemptRequest C₀ d modes log row.coins
  let decoded := match request with
    | .test _ => rspAttemptDecode decode request row.coins row.raw.1
    | .prepare _ => rspMarkedFinalLabelCode row.policy
        (rspMarkedFirstLabel decode request reference row.policy row.coins row.raw.1) row.reconstructed
  rspRecordAttempt modes.length log request decoded row.raw.2

def rspReplayMarkedAttempts {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (rows : List (RSPMarkedAttemptRecord S κ L bits)) : RSPAttemptLog :=
  rows.foldl (rspReplayMarkedAttempt decode C₀ d modes reference) log

theorem rspReplayMarkedAttempt_prepared {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits) (axes : Fin 9 → Axis)
    (hRequest : rspAttemptRequest C₀ d modes log row.coins = .prepare axes) (hRetained : log.retained.length < modes.length) :
    let old := rspMarkedFirstLabel decode (.prepare axes) reference row.policy row.coins row.raw.1
    let label := if markedReconstructsLabel row.policy then row.reconstructed else markedDefectLabels old
    (rspReplayMarkedAttempt decode C₀ d modes reference log row).retained =
      ⟨log.attempts, axes, label⟩ :: log.retained := by
  simp only [rspReplayMarkedAttempt, hRequest, rspRecordAttempt, hRetained, if_true]
  congr 2
  funext i
  have hRead := rspMarkedFinalLabelCode_read row.policy
    (rspMarkedFirstLabel decode (.prepare axes) reference row.policy row.coins row.raw.1) row.reconstructed i
  cases h : markedReconstructsLabel row.policy <;> simpa only [h, Bool.false_eq_true, if_false, if_true] using hRead

/-- The marked substitutions can change labels while preserving the
schedule, the test counters, and the requested axes of all retained slots. -/
def RSPAttemptLog.controlView (log : RSPAttemptLog) : ℕ × ℕ × ℕ × List (ℕ × (Fin 9 → Axis)) :=
  (log.attempts, log.tests, log.wins, log.retained.map (fun p => (p.attempt, p.axes)))

theorem rspReplayMarkedAttempt_controlView {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (marked plain : RSPAttemptLog) (hView : marked.controlView = plain.controlView)
    (row : RSPMarkedAttemptRecord S κ L bits) :
    (rspReplayMarkedAttempt decode C₀ d modes reference marked row).controlView =
      (rspReplayAttempt decode C₀ d modes plain row.coins row.raw).controlView := by
  have hAttempts : marked.attempts = plain.attempts := congrArg Prod.fst hView
  have hTests : marked.tests = plain.tests := congrArg (fun q => q.2.1) hView
  have hWins : marked.wins = plain.wins := congrArg (fun q => q.2.2.1) hView
  have hRetained : marked.retained.map (fun p => (p.attempt, p.axes)) = plain.retained.map (fun p => (p.attempt, p.axes)) :=
    congrArg (fun q => q.2.2.2) hView
  have hLength : marked.retained.length = plain.retained.length := by simpa only [List.length_map] using congrArg List.length hRetained
  have hRequest : rspAttemptRequest C₀ d modes marked row.coins = rspAttemptRequest C₀ d modes plain row.coins := by
    simp only [rspAttemptRequest, hLength]
  simp only [rspReplayMarkedAttempt, rspReplayAttempt, hRequest]
  cases h : rspAttemptRequest C₀ d modes plain row.coins with
  | test trial => simp only [rspRecordAttempt, RSPAttemptLog.controlView, hAttempts, hTests, hWins, hRetained]
  | prepare axes =>
    simp only [rspRecordAttempt, RSPAttemptLog.controlView, hAttempts, hTests, hWins, hLength]
    congr 1
    split <;> simp only [List.map_cons, hRetained]

theorem rspReplayMarkedAttempts_controlView {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (rows : List (RSPMarkedAttemptRecord S κ L bits)) (marked plain : RSPAttemptLog) (hView : marked.controlView = plain.controlView) :
    (rspReplayMarkedAttempts decode C₀ d modes reference marked rows).controlView =
      (rspReplayAttempts decode C₀ d modes plain (rows.map (fun row => (row.coins, row.raw)))).controlView := by
  induction rows generalizing marked plain with
  | nil => exact hView
  | cons row rows ih =>
    exact ih _ _ (rspReplayMarkedAttempt_controlView decode C₀ d modes reference marked plain hView row)

theorem rspReplayMarkedAttempts_checks {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (rows : List (RSPMarkedAttemptRecord S κ L bits)) :
    rspAttemptChecks C₀ d modes.length (rspReplayMarkedAttempts decode C₀ d modes reference .empty rows) =
      rspAttemptChecks C₀ d modes.length (rspReplayAttempts decode C₀ d modes .empty (rows.map (fun row => (row.coins, row.raw)))) := by
  have h := rspReplayMarkedAttempts_controlView decode C₀ d modes reference rows .empty .empty rfl
  have ht := congrArg (fun q => q.2.1) h
  have hw := congrArg (fun q => q.2.2.1) h
  have hk := congrArg (fun q => q.2.2.2.length) h
  simp only [RSPAttemptLog.controlView, List.length_map] at ht hw hk
  simp only [rspAttemptChecks, ht, hw, hk]

/-- The final label formatter reads the real private policy, the old
already-decrypted label, and the answer copied into protected history. -/
theorem rspMarkedFinalLabelCode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily) (oldLabel : Str) (newLabel : Qubits 9),
        f (tup [rspMarkedPolicyWord prior d marked family, oldLabel, List.ofFn newLabel]) =
          rspMarkedFinalLabelCode (sourceSubstitution prior d marked family) oldLabel newLabel := by
  obtain ⟨policy, hPolicy, hp⟩ := rspMarkedPolicyFunction_polytime (fun p => unary (markedReconstructsLabel p).toNat)
  choose take hTake hRead using (fun j : Fin 2 => tupField_polytime j)
  let fOld := markedDefectLabelCode ∘ take 0
  let choices : Fin 2 → Str → Str := ![fOld, take 1]
  obtain ⟨choose, hChoose, hc⟩ := finiteProgramChoice_polytime choices (by
    intro i
    fin_cases i
    · exact markedDefectLabelCode_polytime.comp (hTake 0)
    · exact hTake 1)
  choose field hField hf using (fun j : Fin 3 => tupField_polytime j)
  let term (w : Str) := tup [policy (field 0 w), tup [field 1 w, field 2 w]]
  have hTerm : PolyTimeComputable term := (hPolicy.comp (hField 0)).tup2 ((hField 1).tup2 (hField 2))
  refine ⟨choose ∘ term, hChoose.comp hTerm, ?_⟩
  intro prior d marked family oldLabel newLabel
  let control := rspMarkedPolicyWord prior d marked family
  let w := tup [control, oldLabel, List.ofFn newLabel]
  have hFieldRead (i : Fin 3) : field i w = (![control, oldLabel, List.ofFn newLabel] : Fin 3 → Str) i := hf i ![control, oldLabel, List.ofFn newLabel]
  change choose (term w) = _
  simp only [term, hFieldRead]
  change choose (tup [policy control, tup [oldLabel, List.ofFn newLabel]]) = _
  rw [hp prior d marked family]
  cases h : markedReconstructsLabel (sourceSubstitution prior d marked family)
  · rw [show unary false.toNat = unary (0 : Fin 2).val from rfl, hc]
    simp only [rspMarkedFinalLabelCode, h, Bool.false_eq_true, if_false]
    exact congrArg markedDefectLabelCode (hRead 0 ![oldLabel, List.ofFn newLabel])
  · rw [show unary true.toNat = unary (1 : Fin 2).val from rfl, hc]
    simp only [rspMarkedFinalLabelCode, h, if_true]
    exact hRead 1 ![oldLabel, List.ofFn newLabel]

private theorem cvqcPrivate12_rspMarkedFinalLabelWithDecoder_polytime (old : Str → Str) (hOld : PolyTimeComputable old) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily) (input : Str) (replacement : Qubits 9),
        f (tup [rspMarkedPolicyWord prior d marked family, input, List.ofFn replacement]) =
          rspMarkedFinalLabelCode (sourceSubstitution prior d marked family) (old input) replacement := by
  obtain ⟨finish, hFinish, hh⟩ := rspMarkedFinalLabelCode_polytime
  choose field hField hf using (fun j : Fin 3 => tupField_polytime j)
  let components : List (Str → Str) := [field 0, old ∘ field 1, field 2]
  let unpack (w : Str) := tup (components.map fun g => g w)
  have hUnpack : PolyTimeComputable unpack := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro g h
    simp only [components, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hField 0
    · exact hOld.comp (hField 1)
    · exact hField 2
  refine ⟨finish ∘ unpack, hFinish.comp hUnpack, ?_⟩
  intro prior d marked family input replacement
  let control := rspMarkedPolicyWord prior d marked family
  let w := tup [control, input, List.ofFn replacement]
  have hRead (j : Fin 3) : field j w = (![control, input, List.ofFn replacement] : Fin 3 → Str) j :=
    hf j ![control, input, List.ofFn replacement]
  have hPack : unpack w = tup [control, old input, List.ofFn replacement] := by
    simp only [unpack, components, List.map_cons, List.map_nil, Function.comp_apply, hRead]
    rfl
  change finish (unpack w) = _
  rw [hPack]
  exact hh prior d marked family (old input) replacement

/-- Decode the original protected old report using the key and ciphertext
actually sent, then read either that label or the reconstructed label. -/
theorem rspMarkedIndexedFinalLabel_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (replacement : Qubits 9),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let policy := sourceSubstitution prior d marked family
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        let request := rspIndexedRequest C₀ d modes coins i
        let input := tup [rspMarkedIndexedInput C₀ d κ L bits i modes tape policy, code, raw]
        let old := rspMarkedFirstLabel (sourceFirstDecoder code) request reference policy (coins i) raw
        f (tup [rspMarkedPolicyWord prior d marked family, input, List.ofFn replacement]) =
          rspMarkedFinalLabelCode policy old replacement := by
  obtain ⟨old, hOld, ho⟩ := rspMarkedIndexedFirstLabel_polytime hS reference
  obtain ⟨finish, hFinish, hf⟩ := cvqcPrivate12_rspMarkedFinalLabelWithDecoder_polytime old hOld
  refine ⟨finish, hFinish, ?_⟩
  intro C₀ d κ L bits i prior modes tape code raw marked family replacement hC hd hK policy coins request input oldLabel
  have hOldLabel : old input = oldLabel := ho C₀ d κ L bits i modes tape code raw policy hC hd hK
  exact (hf prior d marked family input replacement).trans
    (congrArg (fun label => rspMarkedFinalLabelCode policy label replacement) hOldLabel)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceDefectSpectators


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix Classical

private theorem cvqcPrivate13_update_replace_body {k d : ℕ} (e : Fin k ↪ Fin d)
    (x : Qubits d) (y : Qubits k) (i : Fin k) (b : Bool) :
    Steane.replaceBits e x (Function.update y i b) =
      Function.update (Steane.replaceBits e x y) (e i) b := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨h,rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    by_cases he : h = i
    · subst h
      simp only [Function.update_self]
    · rw [Function.update_of_ne he,Function.update_of_ne (e.injective.ne he),Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hj,Function.update_of_ne (fun h => hj ⟨i,h.symm⟩),
      Steane.replaceBits_outside _ _ _ _ hj]

/-- The retained local projectors preserve each spectator amplitude
under the concrete chart placement. -/
theorem applySiteEffects_replaceFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (R : RotationLayout k) (S : RotationLayout d)
    (hData : ∀ i, e (R.data i) = S.data i) (hControl : e R.control = S.control)
    (axes : SourceAxisRequest) (v : Qubits 9) (ψ : QState d)
    (sites : List (Fin 9)) (x : Qubits d) (y : Qubits k) :
    applySiteEffects S axes v ψ sites (Steane.replaceBits e x y) =
      applySiteEffects R axes v (fun z => ψ (Steane.replaceBits e x z)) sites y := by
  induction sites generalizing y with
  | nil => rfl
  | cons i sites ih =>
    simp only [applySiteEffects,siteMix,apply1]
    rw [← hData i,← hControl,Steane.replaceBits_inside,Steane.replaceBits_inside]
    simp only [← cvqcPrivate13_update_replace_body,ih]

private theorem cvqcPrivate13_retainedDataPlacement {k d : ℕ} (e : Fin k ↪ Fin d) (i : Fin 9) :
    retainedChartPlacement e (retainedDataEmbedding k i) = retainedDataEmbedding d i :=
  retainedChartPlacement_selector e _

private theorem cvqcPrivate13_retainedFlagPlacement {k d : ℕ} (e : Fin k ↪ Fin d) :
    retainedChartPlacement e (retainedFlagWire k) = retainedFlagWire d :=
  retainedChartPlacement_selector e 0

private theorem cvqcPrivate13_retainedMarkerPlacement {k d : ℕ} (e : Fin k ↪ Fin d) :
    retainedChartPlacement e (retainedDefectWire k) = retainedDefectWire d :=
  retainedChartPlacement_clean e 1

/-- The physical G/B marker of the larger source column gives the
same local selected branch on each arbitrary reference fiber. -/
theorem retainedDefectCircuit_replaceFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (axes : SourceAxisRequest) (v : Qubits 9) (ψ : QState (regularTagWidth d))
    (hClean : ∀ x j, x (cleanWire (d+1) regularTagCount j) = true → ψ x = 0)
    (b : Bool) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let f := retainedChartPlacement e
    let φ : QState (regularTagWidth k) := fun z => ψ (Steane.replaceBits f x z)
    runLayered (defectCircuit (retainedDefectLayout d v) axes) ψ
      (Steane.replaceBits f x (Function.update y (retainedDefectWire k) b)) =
      runLayered (defectCircuit (retainedDefectLayout k v) axes) φ (Function.update y (retainedDefectWire k) b) := by
  intro f φ
  have hCleanSmall (u : Qubits (regularTagWidth k)) (j : Fin regularTagCount)
      (h : u (cleanWire (k+1) regularTagCount j) = true) : φ u = 0 := by
    apply hClean _ j
    rw [← retainedChartPlacement_clean e j]
    exact (Steane.replaceBits_inside f x u _).trans h
  rw [cvqcPrivate13_update_replace_body,cvqcPrivate13_retainedMarkerPlacement e,retainedDefectCircuit_slice axes v ψ hClean b,
    retainedDefectCircuit_slice axes v φ hCleanSmall b,← cvqcPrivate13_retainedMarkerPlacement e,← cvqcPrivate13_update_replace_body]
  have hG := applySiteEffects_replaceFiber f (retainedDefectLayout k v).rotation (retainedDefectLayout d v).rotation
    (cvqcPrivate13_retainedDataPlacement e) (cvqcPrivate13_retainedFlagPlacement e) axes v ψ (List.finRange 9) x
    (Function.update y (retainedDefectWire k) false)
  cases b
  · simp only [Bool.false_eq_true,if_false,Pi.sub_apply,hG]
    rfl
  · exact hG

/-- The branch operators in the growing source algebra are the
literal small G/B experiments on the original prover placement,
including any entangled live memory from earlier calls. -/
theorem nativeDefectSideOperator_chartFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep k) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (ψ : QState d)
    (b : Bool) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let input : QState k := fun z => ψ ((wireSubsetBasisEquiv e).symm (z,retainedChartSpectator e x))
    let big := nativeDefectSideOperator S κ L (placeSourceRound e first) (placeSourceRound e next) anchor axes decode b
      (placeFirstRecord e S κ L (Question.frameWidth 9) first r)
    let small := nativeDefectSideOperator S κ L first next anchor axes decode b r
    (big *ᵥ ψ) (retainedLayoutBasis d (Steane.replaceBits (retainedChartPlacement e) x y)) =
      (small *ᵥ input) (retainedLayoutBasis k y) := by
  intro input big small
  let f := retainedChartPlacement e
  let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  let r' := placeFirstRecord e S κ L (Question.frameWidth 9) first r
  let u := sourceSignedDilation (placeSourceRound e next) anchor *ᵥ
    compiledCHSHFirstState S κ L (Question.frameWidth 9) (placeSourceRound e first) q ψ r'
  let v := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
  let ζ := retainedSignedDataChart d u
  let ξ := retainedSignedDataChart k v
  let l := preparationBits (oldSourceLabel S κ L first axes decode r)
  let l' := preparationBits (oldSourceLabel S κ L (placeSourceRound e first) axes decode r')
  have hLab : l' = l :=
    congrArg preparationBits (decodedLabel_placeFirstRecord e S κ L (Question.frameWidth 9) first r q decode)
  have hξ : (fun z => ζ (Steane.replaceBits f x z)) = ξ :=
    funext (retainedRawChart_replaceFiber e S κ L (Question.frameWidth 9) first next anchor q r ψ x)
  let a := Steane.replaceBits f x y
  have ha : a (retainedDefectWire d) = y (retainedDefectWire k) := by
    rw [← cvqcPrivate13_retainedMarkerPlacement e]
    exact Steane.replaceBits_inside f x y _
  have hB := congrFun (nativeDefectSideOperator_physical S κ L (placeSourceRound e first)
    (placeSourceRound e next) anchor axes decode b r' ψ) (retainedLayoutBasis d a)
  have hS := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode b r input)
    (retainedLayoutBasis k y)
  change (if (retainedLayoutBasis d).symm (retainedLayoutBasis d a) (retainedDefectWire d) then 0
    else runLayered (defectCircuit (retainedDefectLayout d l') axes) ζ
      (Function.update ((retainedLayoutBasis d).symm (retainedLayoutBasis d a)) (retainedDefectWire d) b)) =
      (big *ᵥ ψ) (retainedLayoutBasis d a) at hB
  change (if (retainedLayoutBasis k).symm (retainedLayoutBasis k y) (retainedDefectWire k) then 0
    else runLayered (defectCircuit (retainedDefectLayout k l) axes) ξ
      (Function.update ((retainedLayoutBasis k).symm (retainedLayoutBasis k y)) (retainedDefectWire k) b)) =
      (small *ᵥ input) (retainedLayoutBasis k y) at hS
  have hBranch := retainedDefectCircuit_replaceFiber e axes l ζ (retainedSignedDataChart_clean u) b x y
  change runLayered (defectCircuit (retainedDefectLayout d l) axes) ζ
      (Steane.replaceBits f x (Function.update y (retainedDefectWire k) b)) =
    runLayered (defectCircuit (retainedDefectLayout k l) axes) (fun z => ζ (Steane.replaceBits f x z))
      (Function.update y (retainedDefectWire k) b) at hBranch
  rw [hξ,cvqcPrivate13_update_replace_body,cvqcPrivate13_retainedMarkerPlacement e] at hBranch
  rw [← hB,← hS]
  simp only [Equiv.symm_apply_apply,ha,hLab,hBranch,a]


end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentMarkedLabelReplay


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel

/-- The diagnosis reads the actual raw reply against the corrected
forced plaintext and its own encrypted public record. -/
def independentMarkedFirstLabel {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (A : RSPAttemptRequest) (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) (seed : RSPAttemptCoins S κ L bits) (raw : Str) : Str :=
  let sk := (S.gen κ L (List.ofFn seed.keygen)).1
  decode S sk ((independentMarkedFirstQuestion A reference policy fresh).fixedCode (Question.frameWidth 9))
    (independentMarkedFirstPacket A reference policy fresh seed) raw

theorem independentMarkedFirstQuestion_when_old_answer (A : RSPAttemptRequest) (reference : Question 9)
    (policy : SourceSubstitution SourceDefectFamily) (fresh : Fin 8 → Axis)
    (h : markedReconstructsLabel policy = false) :
    independentMarkedFirstQuestion A reference policy fresh = rspMarkedFirstQuestion A reference policy := by
  cases A with
  | test t => rfl
  | prepare W =>
    cases policy with
    | real => rfl
    | abort => rfl
    | ideal => cases h
    | paired f =>
      rcases f with ⟨⟨i,b⟩,p⟩
      cases i
      · rfl
      · cases h

/-- A forced family always exports its fresh reconstructed answer.
When an old decoded answer is exported, the old and the corrected
request have the same plaintext and physical packet. -/
theorem independentMarkedFinalLabel_eq {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (A : RSPAttemptRequest) (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) (seed : RSPAttemptCoins S κ L bits) (raw : Str) (new : Qubits 9) :
    rspMarkedFinalLabelCode policy (independentMarkedFirstLabel decode A reference policy fresh seed raw) new =
      rspMarkedFinalLabelCode policy (rspMarkedFirstLabel decode A reference policy seed raw) new := by
  by_cases h : markedReconstructsLabel policy = true
  · simp only [rspMarkedFinalLabelCode,h,if_true]
  · have hFalse : markedReconstructsLabel policy = false := Bool.eq_false_iff.mpr h
    have hQuestion := independentMarkedFirstQuestion_when_old_answer A reference policy fresh hFalse
    have hPacket : independentMarkedFirstPacket A reference policy fresh seed = rspMarkedFirstPacket A reference policy seed := by
      let keys := S.gen κ L (List.ofFn seed.keygen)
      change tup [keys.2,S.enc κ keys.1
        ((independentMarkedFirstQuestion A reference policy fresh).fixedCode (Question.frameWidth 9)) (List.ofFn seed.encrypt)] =
        tup [keys.2,S.enc κ keys.1 ((rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9)) (List.ofFn seed.encrypt)]
      rw [hQuestion]
    simp only [rspMarkedFinalLabelCode,hFalse,Bool.false_eq_true,if_false,independentMarkedFirstLabel,hQuestion,hPacket,
      rspMarkedFirstLabel]

/-- This is the actual verifier replay for a fixed marked attempt
using the separate fair auxiliary field. It exports the same
reconstructed-label interface as the original transcript replay. -/
def replayIndependentMarkedAttempt {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits) (fresh : Fin 8 → Axis) : RSPAttemptLog :=
  let A := rspAttemptRequest C₀ d modes log row.coins
  let label := match A with
    | .test _ => rspAttemptDecode decode A row.coins row.raw.1
    | .prepare _ => rspMarkedFinalLabelCode row.policy
        (independentMarkedFirstLabel decode A reference row.policy fresh row.coins row.raw.1) row.reconstructed
  rspRecordAttempt modes.length log A label row.raw.2

/-- Correcting the independent inner request does not change the
verifier's checked replay on fixed raw and reconstructed records,
including the private retained labels that feed later gates. -/
theorem replayIndependentMarkedAttempt_eq {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits) (fresh : Fin 8 → Axis) :
    replayIndependentMarkedAttempt decode C₀ d modes reference log row fresh =
      rspReplayMarkedAttempt decode C₀ d modes reference log row := by
  unfold replayIndependentMarkedAttempt rspReplayMarkedAttempt
  cases h : rspAttemptRequest C₀ d modes log row.coins with
  | test t => rfl
  | prepare W =>
    exact congrArg (fun label => rspRecordAttempt modes.length log (.prepare W) label row.raw.2)
      (independentMarkedFinalLabel_eq decode (.prepare W) reference row.policy fresh row.coins row.raw.1 row.reconstructed)

/-- The corrected forced-axis law therefore plugs into the original
chronological score and retained-axes computation for any malicious raw
transcript, without using fresh auxiliary labels as the outer request. -/
theorem replayIndependentMarkedAttempts_eq {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (rows : List (RSPMarkedAttemptRecord S κ L bits × (Fin 8 → Axis))) :
    rows.foldl (fun state row => replayIndependentMarkedAttempt decode C₀ d modes reference state row.1 row.2) log =
      rspReplayMarkedAttempts decode C₀ d modes reference log (rows.map Prod.fst) := by
  induction rows generalizing log with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.foldl_cons,List.map_cons,rspReplayMarkedAttempts]
    rw [replayIndependentMarkedAttempt_eq]
    exact ih _

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceExtractionPlacement


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket ExtendedPauli

theorem retainedChartPlacement_eq_placement {n m : ℕ} (e : Fin n ↪ Fin m) :
    retainedChartPlacement e = placement (nativeAnchoredBodyPlacement e) regularTagCount := by
  apply Function.Embedding.ext
  intro j
  rcases selector_body_clean_cover (n + 1) regularTagCount j with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [retainedChartPlacement_selector,placement_selectorWire]
  · rw [retainedChartPlacement_body,placement_bodyWire]
  · rw [retainedChartPlacement_clean,placement_cleanWire]

private theorem cvqcPrivate15_centralFlagBasis_place {n m : ℕ} (e : Fin n ↪ Fin m) :
    centralFlagBasis m 9 = Steane.embedCircuit (retainedChartPlacement e) (centralFlagBasis n 9) := by
  let wires (d : ℕ) : Fin 2 ↪ Fin (regularTagWidth d) := headPhaseWires (width (d + 1) (headTagTail 9))
  have hWires : (wires n).trans (retainedChartPlacement e) = wires m := by
    apply Function.Embedding.ext
    intro i
    let j : Fin regularTagCount := Fin.castLE (by decide : 2 ≤ regularTagCount) i
    have h (d : ℕ) : wires d i = selectorWire (d + 1) regularTagCount j := Fin.ext rfl
    change retainedChartPlacement e (wires n i) = wires m i
    rw [h n,h m,retainedChartPlacement_selector]
  change Steane.embedCircuit (wires m) headPhaseBasis =
    Steane.embedCircuit (retainedChartPlacement e) (Steane.embedCircuit (wires n) headPhaseBasis)
  rw [native_embedCircuit_trans,hWires]

/-- The actual extractor lifts gate by gate across the earlier source history. -/
theorem nativeMarkedExtraction_place {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (B : RoundStep n) (anchor : Fin 9) :
    nativeMarkedExtraction (placeSourceRound e B) anchor =
      Steane.embedCircuit (retainedChartPlacement e) (nativeMarkedExtraction B anchor) := by
  let f := retainedChartPlacement e
  have hHead : headedPauliDilation (placeSourceRound e B) anchor =
      Steane.embedCircuit f (headedPauliDilation B anchor) := by
    rw [show f = placement (nativeAnchoredBodyPlacement e) regularTagCount from retainedChartPlacement_eq_placement e]
    unfold headedPauliDilation
    rw [← uniformDilation_place]
    apply congrArg (uniformDilation regularTagCount)
    funext y
    exact compiledPauliWord_place B (placeSourceRound e B) anchor _ e (nativeAnchoredBodyPlacement e)
      (nativeAnchoredBodyPlacement_data e) (nativeAnchoredBodyPlacement_tag e)
      (placeSourceRound_pauliNormalWord e he B _) (placeSourceRound_pauliPhaseWord e he B anchor)
  have hData : (selectorWire (n + 1) regularTagCount).trans f = selectorWire (m + 1) regularTagCount :=
    Function.Embedding.ext (retainedChartPlacement_selector e)
  have hAnchor : Steane.embedCircuit (bodyWire (m + 1) regularTagCount) [[.x (packetWire m 1 0)]] =
      Steane.embedCircuit f (Steane.embedCircuit (bodyWire (n + 1) regularTagCount) [[.x (packetWire n 1 0)]]) := by
    change [[Instr.x (bodyWire (m + 1) regularTagCount (packetWire m 1 0))]] =
      [[Instr.x (retainedChartPlacement e (bodyWire (n + 1) regularTagCount (packetWire n 1 0)))]]
    rw [retainedChartPlacement_anchor]
  simp only [nativeMarkedExtraction,nativeDephasingReadoutWord_tag,native_embedCircuit_append,
    hHead,hAnchor,cvqcPrivate15_centralFlagBasis_place e,native_embedCircuit_trans,hData,f]

/-- The actual inverse extractor and original second response only act on
the current chart. Older retained registers may be entangled and arbitrary. -/
theorem nativeMarkedSecondLinear_place {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (B : RoundStep n) (anchor : Fin 9) (msg : Str) (raw : Qubits B.outW.length)
    (ψ : QState (regularTagWidth m)) (x : Qubits (regularTagWidth m)) :
    nativeMarkedSecondLinear (placeSourceRound e B) anchor msg
        (raw ∘ Fin.cast (placeSourceRound_report_length e B)) ψ x =
      nativeMarkedSecondLinear B anchor msg raw (fun y => ψ (Steane.replaceBits (retainedChartPlacement e) x y))
        (x ∘ retainedChartPlacement e) := by
  let R := placeSourceRound e B
  let f := retainedChartPlacement e
  let g := regularTagInputWire n
  let F := regularTagInputWire m
  let cast := Fin.cast (placeSourceRound_report_length e B)
  have hCore : g.trans f = e.trans F := Function.Embedding.ext (retainedChartPlacement_originalData e)
  have hWire (i : Fin R.outW.length) : F (R.outW.get i) = f (g (B.outW.get (cast i))) := by
    rw [retainedChartPlacement_originalData e]
    apply congrArg F
    change (B.outW.map e)[i.val]'(show i.val < (B.outW.map e).length from i.isLt) =
      e (B.outW[i.val]'(show i.val < B.outW.length from (cast i).isLt))
    exact List.getElem_map (f := e)
  have hRead : (∀ i : Fin R.outW.length, x (F (R.outW.get i)) = raw (cast i)) ↔
      ∀ j : Fin B.outW.length, (x ∘ f) (g (B.outW.get j)) = raw j := by
    simp only [hWire,Function.comp_apply]
    constructor
    · intro h j
      let i := Fin.cast (placeSourceRound_report_length e B).symm j
      exact (show cast i = j from Fin.ext rfl) ▸ h i
    · intro h i
      exact h (cast i)
  let word := inverseNativeCircuit (nativeMarkedExtraction B anchor) ++ Steane.embedCircuit g (B.nativeResponse msg)
  have hWord : inverseNativeCircuit (nativeMarkedExtraction R anchor) ++ Steane.embedCircuit F (R.nativeResponse msg) =
      Steane.embedCircuit f word := by
    simp only [R,word,nativeMarkedExtraction_place e he,inverseNativeCircuit_embed,
      placeSourceRound_nativeResponse e he,native_embedCircuit_append,native_embedCircuit_trans,hCore,f,g,F]
  simp only [nativeMarkedSecondLinear_apply,nativeChartResponse_apply]
  change (if ∀ i : Fin R.outW.length, x (F (R.outW.get i)) = raw (cast i) then
      runLayered (Steane.embedCircuit F (R.nativeResponse msg))
        (runLayered (inverseNativeCircuit (nativeMarkedExtraction R anchor)) ψ) x else 0) = _
  by_cases h : ∀ j : Fin B.outW.length, (x ∘ f) (g (B.outW.get j)) = raw j
  · rw [if_pos (hRead.mpr h),if_pos h]
    have hRun {d : ℕ} (a b : Layered d) (ξ : QState d) :
        runLayered (a ++ b) ξ = runLayered b (runLayered a ξ) := List.foldl_append ..
    calc
      _ = runLayered (inverseNativeCircuit (nativeMarkedExtraction R anchor) ++
          Steane.embedCircuit F (R.nativeResponse msg)) ψ x := (congrFun (hRun _ _ _) x).symm
      _ = runLayered (Steane.embedCircuit f word) ψ x := congrArg (fun c => runLayered c ψ x) hWord
      _ = runLayered word (fun y => ψ (Steane.replaceBits f x y)) (x ∘ f) :=
        Steane.runEmbedded_apply f word ψ x
      _ = _ := congrFun (hRun _ _ _) (x ∘ f)
  · rw [if_neg (fun hr => h (hRead.mp hr)),if_neg h]

theorem nativeSourceLiveCore_strictMono (n k : ℕ) : StrictMono (nativeSourceLiveCore n k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih =>
    have hWire (d : ℕ) : StrictMono (regularTagInputWire d) := by
      intro i j hij
      change regularTagCount + i.val < regularTagCount + j.val
      exact Nat.add_lt_add_left hij _
    exact (hWire _).comp ih

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceReconstructionSpectators


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Classical Matrix

theorem retainedReportPlacement {k d : ℕ} (e : Fin k ↪ Fin d) (i : Fin 9) :
    retainedChartPlacement e ((retainedLabelLayout k).report i) = (retainedLabelLayout d).report i :=
  retainedChartPlacement_clean e ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)) i.succ)

theorem replace_localChart_report {k d : ℕ} (e : Fin k ↪ Fin d)
    (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) (v : Qubits 9) :
    Steane.replaceBits (retainedLabelLayout d).report (Steane.replaceBits (retainedChartPlacement e) x y) v =
      Steane.replaceBits (retainedChartPlacement e) x (Steane.replaceBits (retainedLabelLayout k).report y v) := by
  let f := retainedChartPlacement e
  let A := (retainedLabelLayout k).report
  let B := (retainedLabelLayout d).report
  have hb (j : Fin 9) : f (A j) = B j := retainedReportPlacement e j
  funext i
  by_cases hi : i ∈ Set.range B
  · obtain ⟨j,rfl⟩ := hi
    rw [Steane.replaceBits_inside,← hb j,Steane.replaceBits_inside,Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hi]
    by_cases hj : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hj
      have h : j ∉ Set.range A := fun ⟨q,hq⟩ => hi ⟨q,(hb q).symm.trans (congrArg f hq)⟩
      rw [Steane.replaceBits_inside,Steane.replaceBits_inside,Steane.replaceBits_outside _ _ _ _ h]
    · rw [Steane.replaceBits_outside _ _ _ _ hj,Steane.replaceBits_outside _ _ _ _ hj]

private theorem cvqcPrivate16_reconstruct_eq_localProjection {n : ℕ} (axes : SourceAxisRequest) (v : Qubits 9)
    (ψ : QState (regularTagWidth n)) (hClean : ∀ a j, a (cleanWire (n+1) regularTagCount j) = true → ψ a = 0)
    (x : Qubits (regularTagWidth n)) :
    let L := retainedLabelLayout n
    reportSlice L v (runLayered (reconstructionCircuit L axes) ψ) x =
      applySiteEffects L.rotation axes v (reportSlice L (fun _ => false) ψ) (List.finRange 9) x := by
  intro L
  let v₀ := reportSlice L (fun _ => false) ψ
  have hRec := retainedReconstruction_projector axes ψ v hClean
  have hEffects := retainedSiteEffects_projector axes v v₀
  have h := congrFun (hRec.trans hEffects.symm) (retainedLayoutBasis n x)
  simpa only [Equiv.symm_apply_apply] using h

/-- The measured native fresh label and its restored workspace agree
on every body spectrum, including arbitrary entanglement with earlier
source outputs. The original output coordinates determine the report
without measuring any spectator. -/
theorem retainedReconstruction_replaceFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (axes : SourceAxisRequest) (v : Qubits 9)
    (ψ : QState (regularTagWidth d)) (hClean : ∀ a j, a (cleanWire (d+1) regularTagCount j) = true → ψ a = 0)
    (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let f := retainedChartPlacement e
    let φ : QState (regularTagWidth k) := fun z => ψ (Steane.replaceBits f x z)
    retainedRecordedKet v (runLayered (reconstructionCircuit (retainedLabelLayout d) axes) ψ)
      (retainedLayoutBasis d (Steane.replaceBits f x y)) =
      retainedRecordedKet v (runLayered (reconstructionCircuit (retainedLabelLayout k) axes) φ)
        (retainedLayoutBasis k y) := by
  intro f φ
  let A := retainedLabelLayout k
  let B := retainedLabelLayout d
  have hCleanSmall (a : Qubits (regularTagWidth k)) (j : Fin regularTagCount)
      (hj : a (cleanWire (k+1) regularTagCount j) = true) : φ a = 0 := by
    apply hClean _ j
    rw [← retainedChartPlacement_clean e j]
    exact (Steane.replaceBits_inside f x a _).trans hj
  have hReport (i : Fin 9) : Steane.replaceBits f x y (B.report i) = y (A.report i) :=
    (congrArg (Steane.replaceBits f x y) (retainedReportPlacement e i)).symm.trans
      (Steane.replaceBits_inside f x y (A.report i))
  have hSlice : (fun z => reportSlice B (fun _ => false) ψ (Steane.replaceBits f x z)) =
      reportSlice A (fun _ => false) φ := by
    funext z
    exact congrArg ψ (replace_localChart_report e x z (fun _ => false))
  have hData (i : Fin 9) : f (A.rotation.data i) = B.rotation.data i := retainedChartPlacement_selector e _
  have hControl : f A.rotation.control = B.rotation.control := retainedChartPlacement_selector e 0
  have hProject := applySiteEffects_replaceFiber f A.rotation B.rotation hData hControl axes v
    (reportSlice B (fun _ => false) ψ) (List.finRange 9) x y
  rw [hSlice] at hProject
  have hRec : reportSlice B v (runLayered (reconstructionCircuit B axes) ψ) (Steane.replaceBits f x y) =
      reportSlice A v (runLayered (reconstructionCircuit A axes) φ) y :=
    (cvqcPrivate16_reconstruct_eq_localProjection axes v ψ hClean _).trans
      (hProject.trans (cvqcPrivate16_reconstruct_eq_localProjection axes v φ hCleanSmall y).symm)
  simp only [retainedRecordedKet,Equiv.symm_apply_apply]
  change (if ∀ i, Steane.replaceBits f x y (B.report i) = false then
    reportSlice B v (runLayered (reconstructionCircuit B axes) ψ) (Steane.replaceBits f x y) else 0) =
    if ∀ i, y (A.report i) = false then reportSlice A v (runLayered (reconstructionCircuit A axes) φ) y else 0
  simp only [hReport,hRec]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceWindowLog


set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The recorded real or marked transcript determines exactly the original
verification log. The test bit and retained label are private inputs to
this replay rather than outgoing prover messages. -/
def nativeSourceWindowLogStep (K : ℕ) (state : RSPAttemptLog) (req : RSPAttemptRequest)
    (record : NativeSourcePublicRecord) : RSPAttemptLog :=
  match req with
  | .test _ =>
    { state with
      attempts := state.attempts + 1
      tests := state.tests + 1
      wins := state.wins + (record.2.2 0).toNat }
  | .prepare _ => rspRecordAttempt K state req (List.ofFn record.2.2) []

private theorem cvqcPrivate17_listOfRawBits_getD {k : ℕ} (r : Qubits k) (i : Fin k) :
    (List.ofFn r).getD i.val false = r i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt]
  rfl

/-- On an original test the recorded verdict is the exact decrypted
first answer and actual second raw answer check. -/
theorem nativeSourceWindowLogStep_test {S : QFHEScheme} {κ L bits n : ℕ}
    (first second : RoundStep n) (decode : RSPFirstDecoder) (K : ℕ) (state : RSPAttemptLog)
    (trial : Trial 9) (seed : RSPAttemptCoins S κ L bits) (a : Qubits first.outW.length) (b : Qubits second.outW.length) :
    nativeSourceWindowLogStep K state (.test trial)
      (nativeUnretainedPublicRecord S κ L first second decode (.test trial) ((seed.keygen,seed.encrypt,a),b)) =
    rspRecordAttempt K state (.test trial) (rspAttemptDecode decode (.test trial) seed (List.ofFn a)) (List.ofFn b) := by
  rw [rspAttemptDecode_eq_original]
  rfl

/-- The only extra preparation attempts are surplus once the retained
bank is full. Their original two physical responses remain in the history,
while the verifier's original replay leaves the retained bank intact. -/
theorem nativeSourceWindowLogStep_surplus (K : ℕ) (state : RSPAttemptLog)
    (axes : SourceAxisRequest) (record : NativeSourcePublicRecord) (decoded second : Str)
    (hFull : K ≤ state.retained.length) :
    nativeSourceWindowLogStep K state (.prepare axes) record =
      rspRecordAttempt K state (.prepare axes) decoded second := by
  simp only [nativeSourceWindowLogStep,rspRecordAttempt,if_neg (Nat.not_lt.mpr hFull)]

/-- A retained real record exports exactly the original decrypted source
label, with the original protocol's zero padding if the reply was short. -/
theorem nativeSourceWindowLogStep_realPrepare {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (decode : RSPFirstDecoder) (K : ℕ) (state : RSPAttemptLog)
    (axes : SourceAxisRequest) (seed : RSPAttemptCoins S κ L bits)
    (raw : Qubits first.outW.length) (second : Str) :
    let packet := rspAttemptFirstPacket (.prepare axes) seed
    let v := preparationBits (oldSourceLabel S κ L first axes decode (seed.keygen,seed.encrypt,raw))
    nativeSourceWindowLogStep K state (.prepare axes) (packet,tup [List.ofFn raw,second],v) =
      rspRecordAttempt K state (.prepare axes) (rspAttemptDecode decode (.prepare axes) seed (List.ofFn raw)) second := by
  intro packet v
  have hOld := rspAttemptDecode_eq_original decode (.prepare axes) seed raw
  change rspAttemptDecode decode (.prepare axes) seed (List.ofFn raw) =
    oldSourceLabel S κ L first axes decode (seed.keygen,seed.encrypt,raw) at hOld
  rw [hOld]
  unfold nativeSourceWindowLogStep rspRecordAttempt
  simp only [cvqcPrivate17_listOfRawBits_getD,v,preparationBits]

/-- A fixed reconstructed label for the corrected marked recorder feeds
the same preparation log as the original marked replay. -/
theorem nativeSourceWindowLogStep_markedPrepare {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (K : ℕ) (state : RSPAttemptLog) (reference : Question 9)
    (axes : SourceAxisRequest) (row : RSPMarkedAttemptRecord S κ L bits) (fresh : Fin 8 → Axis) :
    let old := rspMarkedFirstLabel decode (.prepare axes) reference row.policy row.coins row.raw.1
    let current := independentMarkedFirstLabel decode (.prepare axes) reference row.policy fresh row.coins row.raw.1
    let label := rspMarkedFinalLabelCode row.policy current row.reconstructed
    let packet := independentMarkedFirstPacket (.prepare axes) reference row.policy fresh row.coins
    nativeSourceWindowLogStep K state (.prepare axes) (packet,tup [row.raw.1,row.raw.2],preparationBits label) =
      rspRecordAttempt K state (.prepare axes) (rspMarkedFinalLabelCode row.policy old row.reconstructed) row.raw.2 := by
  intro old current label packet
  have hLabel : label = rspMarkedFinalLabelCode row.policy old row.reconstructed :=
    independentMarkedFinalLabel_eq decode (.prepare axes) reference row.policy fresh row.coins row.raw.1 row.reconstructed
  dsimp only [nativeSourceWindowLogStep,rspRecordAttempt]
  simp only [cvqcPrivate17_listOfRawBits_getD,preparationBits,hLabel]

/-- Read the exact source checks and retained labels directly from the
chronological public-packet and private-verdict records. -/
def nativeSourceWindowPrefixLog (K : ℕ) (req : ℕ → RSPAttemptRequest)
    (record : ℕ → NativeSourcePublicRecord) : ℕ → RSPAttemptLog
  | 0 => RSPAttemptLog.empty
  | i+1 => nativeSourceWindowLogStep K (nativeSourceWindowPrefixLog K req record i) (req i) (record i)

/-- The record of a literal source reply pair. The original ciphertext
packet and both raw replies are kept. The output bits retain the
private test verdict or the actual decoded label of a retained call. -/
def nativeSourceIndexedRecord {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) : NativeSourcePublicRecord :=
  let req := rspIndexedRequest C₀ d modes coins i
  let decoded := rspAttemptDecode decode req (coins i) (reply i).1
  let bits := match req with
    | .test trial => fun j : Fin 9 => decide (j.val = 0) && trial.acceptsReport decoded (reply i).2
    | .prepare _ =>
      if (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length < modes.length
      then preparationBits decoded else fun _ => false
  (rspAttemptFirstPacket req (coins i),tup [(reply i).1,(reply i).2],bits)

/-- The native recorded prefix decodes to exactly the original indexed
source verifier log. The first-response cryptographic seeds influence
that log only through the retained verdict and label bits. -/
theorem nativeSourceWindowPrefixLog_indexed {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) :
    nativeSourceWindowPrefixLog modes.length (rspIndexedRequest C₀ d modes coins)
      (nativeSourceIndexedRecord decode C₀ d modes coins reply) i =
      rspIndexedLog decode C₀ d modes coins reply i := by
  induction i with
  | zero => simp [nativeSourceWindowPrefixLog,rspIndexedLog,RSPAttemptLog.empty,rspKeptIndices]
  | succ i ih =>
    rw [nativeSourceWindowPrefixLog,ih,rspIndexedLog_succ]
    let log := rspIndexedLog decode C₀ d modes coins reply i
    let req := rspIndexedRequest C₀ d modes coins i
    let answer := rspAttemptDecode decode req (coins i) (reply i).1
    have hCount : log.retained.length = (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length := by
      simp only [log,rspIndexedLog,List.length_reverse,List.length_map]
    have hReq : rspAttemptRequest C₀ d modes log (coins i) = req := by
      unfold rspAttemptRequest req rspIndexedRequest
      rw [hCount]
    change nativeSourceWindowLogStep modes.length log req (nativeSourceIndexedRecord decode C₀ d modes coins reply i) =
      rspReplayAttempt decode C₀ d modes log (coins i) (reply i)
    unfold rspReplayAttempt
    rw [hReq]
    change _ = rspRecordAttempt modes.length log req answer (reply i).2
    cases h : req with
    | test trial =>
      simp [nativeSourceWindowLogStep,nativeSourceIndexedRecord,← show req = rspIndexedRequest C₀ d modes coins i from rfl,
        h,rspRecordAttempt,answer]
    | prepare axes =>
      by_cases hk : log.retained.length < modes.length
      · have hk' : (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length < modes.length := hCount ▸ hk
        simp only [nativeSourceWindowLogStep,nativeSourceIndexedRecord,
          ← show req = rspIndexedRequest C₀ d modes coins i from rfl,h,hk',if_true,rspRecordAttempt,hk]
        simp only [cvqcPrivate17_listOfRawBits_getD,preparationBits,answer,h]
      · exact nativeSourceWindowLogStep_surplus modes.length log axes _ answer _ (Nat.le_of_not_gt hk)

/-- This is the concrete state used to form the terminal tag challenge
and check its Bell replies in the actual source verifier. -/
theorem nativeSourceWindowPrefixLog_verifier (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    let reply := fun i => (rspCompletedReplies raw).getD i ([],[])
    nativeSourceWindowPrefixLog modes.length (rspIndexedRequest C₀ d modes coins)
        (nativeSourceIndexedRecord decode C₀ d modes coins reply) (raw.length/2) =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw := by
  intro coins reply
  rw [nativeSourceWindowPrefixLog_indexed,rspVerifierPrefixLog_eq_indexed]

/-- Once the literal attempts are complete, the outgoing tag request
is computed from the grouped records. -/
theorem rspVerifierNext_after_windowLog (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hLength : raw.length = 2*rspAttemptCount C₀ modes.length d) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    let reply := fun i => (rspCompletedReplies raw).getD i ([],[])
    let n := rspAttemptCount C₀ modes.length d
    let log := nativeSourceWindowPrefixLog modes.length (rspIndexedRequest C₀ d modes coins)
      (nativeSourceIndexedRecord decode C₀ d modes coins reply) n
    rspVerifierNext S κ L bits C₀ d r modes decode tape raw =
      if rspAttemptChecks C₀ d modes.length log then rspVerifierTagMessage r log else [] := by
  intro coins reply n log
  have hDiv : raw.length / 2 = n := by omega
  have hLog : log = rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw := by
    rw [← nativeSourceWindowPrefixLog_verifier]
    dsimp only [log]
    rw [hDiv]
  have hCount := rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw
  rw [hDiv] at hCount
  rw [hLog]
  simp only [rspVerifierNext, hCount, n, lt_self_iff_false, if_false, hLength, true_and]

/-- After the original tag reply, all source acceptance checks depend
on the grouped chronological records and that reply. -/
theorem rspVerifierAccepted_after_windowLog (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hLength : raw.length = 2*rspAttemptCount C₀ modes.length d) (tag : Str) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    let reply := fun i => (rspCompletedReplies raw).getD i ([],[])
    let n := rspAttemptCount C₀ modes.length d
    let log := nativeSourceWindowPrefixLog modes.length (rspIndexedRequest C₀ d modes coins)
      (nativeSourceIndexedRecord decode C₀ d modes coins reply) n
    rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw ++ [tag]) =
      (rspAttemptChecks C₀ d modes.length log && rspTagReplyAccepted r log tag) := by
  intro coins reply n log
  have hDiv : raw.length / 2 = n := by omega
  have hLog : log = rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw := by
    rw [← nativeSourceWindowPrefixLog_verifier]
    dsimp only [log]
    rw [hDiv]
  rw [hLog]
  simp only [rspVerifierAccepted, List.length_append,List.length_singleton,hLength,decide_true]
  rw [← hLength, List.take_left, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceContinuationPlacement


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag
open scoped Classical

private theorem cvqcPrivate18_markedMemoryWord_place {n m : ℕ} (e : Fin n ↪ Fin m)
    (policy : SourceSubstitution SourceDefectFamily) (tape : Qubits 19) (phase : Bool) :
    nativeMarkedMemoryWord m policy tape phase = Steane.embedCircuit (retainedChartPlacement e)
      (nativeMarkedMemoryWord n policy tape phase) := by
  cases policy with
  | real | abort => rfl
  | paired family =>
    cases h : family.1.1 with
    | none => simp only [nativeMarkedMemoryWord,h,Option.elim_none,Steane.embedCircuit,List.map_nil]
    | some j =>
      simpa only [nativeMarkedMemoryWord,h,Option.elim_some,nativeTwirlOuterTapeWord] using
        (nativeTwirlOuterWord_chartPlacement e j family.1.2 (nativeTwirlTapePrefix j tape)).symm
  | ideal =>
    have hPhase : bitPhaseWord (retainedFlagWire m) =
        Steane.embedCircuit (retainedChartPlacement e) (bitPhaseWord (retainedFlagWire n)) := by
      have h := retainedChartPlacement_selector e 0
      change retainedChartPlacement e (retainedFlagWire n) = retainedFlagWire m at h
      change [[Instr.s (retainedFlagWire m)],[Instr.s (retainedFlagWire m)]] =
        [[Instr.s (retainedChartPlacement e (retainedFlagWire n))],
          [Instr.s (retainedChartPlacement e (retainedFlagWire n))]]
      rw [h]
    cases phase <;> simp only [nativeMarkedMemoryWord,nativeIdealMarkedMemoryWord,nativeTwirlOuterTapeWord,
      Bool.false_eq_true,if_false,if_true,List.append_nil,native_embedCircuit_append,
      nativeTwirlOuterWord_chartPlacement,hPhase]

theorem MarkedContinuationSetting.word_place {n m : ℕ} (e : Fin n ↪ Fin m) (t : MarkedContinuationSetting) :
    t.word m = Steane.embedCircuit (retainedChartPlacement e) (t.word n) := by
  let A := retainedLabelLayout n
  let B := retainedLabelLayout m
  let f := retainedChartPlacement e
  have hRec : reconstructionCircuit B t.axes = Steane.embedCircuit f (reconstructionCircuit A t.axes) :=
    reconstructionCircuit_place f A B (fun j => retainedChartPlacement_selector e _) (retainedChartPlacement_selector e 0)
      (retainedChartPlacement_clean e 0) (retainedReportPlacement e) t.axes
  change (nativeMarkedMemoryWord m t.policy t.tape t.phase ++
      (if markedReconstructsLabel t.policy then reconstructionCircuit B t.axes else [])) = _
  cases h : markedReconstructsLabel t.policy <;>
    simp only [MarkedContinuationSetting.word,nativeMarkedContinuationWord,h,Bool.false_eq_true,if_false,if_true,
      List.append_nil,native_embedCircuit_append,cvqcPrivate18_markedMemoryWord_place e,hRec,A,B,f]

private theorem cvqcPrivate18_replaceChart_fixSpectator {n m : ℕ} (f : Fin n ↪ Fin m) (x : Qubits m) (y z : Qubits n) :
    Steane.replaceBits f (Steane.replaceBits f x y) z = Steane.replaceBits f x z := by
  funext j
  by_cases h : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    simp only [Steane.replaceBits_inside]
  · simp only [Steane.replaceBits_outside _ _ _ _ h]

/-- The local continuation and measured answer copy preserve every earlier fiber. -/
theorem markedContinuationReport_fiber {n m : ℕ} (e : Fin n ↪ Fin m)
    (t : MarkedContinuationSetting) (label : Qubits 9) (ψ : QState (regularTagWidth m))
    (x : Qubits (regularTagWidth m)) :
    let f := retainedChartPlacement e
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits f x z)
    (fun y => resetMarkedReport (n := m) label (runLayered (t.word m) ψ) (Steane.replaceBits f x y)) =
      resetMarkedReport (n := n) label (runLayered (t.word n) φ) := by
  intro f φ
  let A := retainedLabelLayout n
  let R := retainedLabelLayout m
  have hRun (y : Qubits (regularTagWidth n)) :
      runLayered (t.word m) ψ (Steane.replaceBits f x y) = runLayered (t.word n) φ y := by
    have hWord : t.word m = Steane.embedCircuit f (t.word n) := t.word_place e
    rw [hWord,Steane.runEmbedded_apply]
    have hFiber : (fun z => ψ (Steane.replaceBits f (Steane.replaceBits f x y) z)) = φ := by
      funext z
      exact congrArg ψ (cvqcPrivate18_replaceChart_fixSpectator f x y z)
    rw [hFiber,show Steane.replaceBits f x y ∘ f = y from funext (Steane.replaceBits_inside f x y)]
  funext y
  have hRead : Steane.replaceBits f x y ∘ R.report = y ∘ A.report := by
    funext j
    change Steane.replaceBits f x y (R.report j) = y (A.report j)
    rw [← retainedReportPlacement e j,Steane.replaceBits_inside]
  have hReport : Steane.replaceBits R.report (Steane.replaceBits f x y) label =
      Steane.replaceBits f x (Steane.replaceBits A.report y label) := replace_localChart_report e x y label
  simp only [resetMarkedReport,reportSlice]
  change (if Steane.replaceBits f x y ∘ R.report = (fun _ => false) then
      runLayered (t.word m) ψ (Steane.replaceBits R.report (Steane.replaceBits f x y) label) else 0) =
    if y ∘ A.report = (fun _ => false) then runLayered (t.word n) φ (Steane.replaceBits A.report y label) else 0
  simp only [hRead,hReport,hRun]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeWindowFrontReplay


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord NativeFixedTranscript

/-- A placed MBQC copy uses only raw replies at or after its own first
round. Earlier source packets are represented by its input keys. -/
theorem mbqcCopyReplay_eq_of_suffix (L : MBQCCopyLayout) (C : MBQCCopyChoice)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str) (left right : Transcript)
    (start : ℕ) (hStart : start ≤ L.firstRound)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    L.replay C keys maskTape V x left = L.replay C keys maskTape V x right := by
  unfold MBQCCopyLayout.replay
  congr 1
  funext row col
  exact hRaw _ (hStart.trans (Nat.le_add_right ..))

/-- For every placed copy the complete replay is fixed by the source
key list, its masks, and the subsequent raw reports. -/
theorem mbqcVerifierCopies_replay_eq_of_suffix (start : ℕ) (plans : List MBQCCopyPlan)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str) (left right : Transcript)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false)
    (i : Fin (mbqcVerifierCopies 0 0 start plans).length) :
    let q := (mbqcVerifierCopies 0 0 start plans)[i]
    q.layout.replay q.choice keys maskTape V x left = q.layout.replay q.choice keys maskTape V x right := by
  intro q
  apply mbqcCopyReplay_eq_of_suffix q.layout q.choice keys maskTape V x left right start _ hRaw
  change start ≤ (mbqcVerifierCopies 0 0 start plans)[i].layout.firstRound
  rw [mbqcVerifierCopies_at_zero start plans i]
  exact Nat.le_add_right ..

/-- After the tag round, the original preparation verifier issues the
same graph or terminal command when the grouped source log, later
replies, and private MBQC tape agree. -/
theorem RSPMBQCFrontNextSpec.message_eq_of_computationLabels {S : QFHEScheme} {setup : Str → Str}
    {V : ClassicalVerifier} {x leftTape rightTape keyTape maskTape : Str}
    {left right : Transcript} {sourceRounds : ℕ} {p : RSPPublicSetup}
    {plans : List MBQCCopyPlan} {leftMsg rightMsg : Str}
    (hLeft : RSPMBQCFrontNextSpec S setup V x leftTape keyTape maskTape left sourceRounds p plans leftMsg)
    (hRight : RSPMBQCFrontNextSpec S setup V x rightTape keyTape maskTape right sourceRounds p plans rightMsg)
    (hValid : p.Valid) (hLeftSetup : setup (V.view x leftTape (left.take sourceRounds)) = p.encode)
    (hRightSetup : setup (V.view x rightTape (right.take sourceRounds)) = p.encode)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hPlans : ∀ q ∈ plans, q.Valid) (hLen : left.length = right.length)
    (hSource : sourceRounds ≤ left.length)
    (hDone : left.length < sourceRounds+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum)
    (hRaw : ∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    p.modes.length ≤ (log leftTape left).retained.length →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    leftMsg = rightMsg := by
  intro log hKeep hLog
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let m := mbqcPlanVertices plans
  let first := sourceRounds+mbqcPlanEdgeRounds plans
  have hKeepRight : p.modes.length ≤ (log rightTape right).retained.length := by
    have he := congrArg List.length hLog
    simp only [RSPAttemptLog.computationLabels,List.length_map,List.length_reverse] at he
    exact he ▸ hKeep
  obtain ⟨hEdgeL,hTerminalL⟩ := (hLeft hValid).2 hLeftSetup hKeep hModes hPlans
  obtain ⟨hEdgeR,hTerminalR⟩ := (hRight hValid).2 hRightSetup hKeepRight hModes hPlans
  have hReplay (i : Fin copies.length) :
      let q := copies[i]
      q.layout.replay q.choice (rspMBQCKeyList (log leftTape left) m keyTape) maskTape V x left =
        q.layout.replay q.choice (rspMBQCKeyList (log rightTape right) m keyTape) maskTape V x right := by
    rw [← rspMBQCKeyList_eq_of_computationLabels (log leftTape left) (log rightTape right) m keyTape hLog]
    exact mbqcVerifierCopies_replay_eq_of_suffix sourceRounds plans _ maskTape V x left right hRaw i
  by_cases hEdge : left.length < first
  · obtain ⟨i,e,hIL,hEL,hML⟩ := hEdgeL hSource hEdge
    obtain ⟨j,f,hIR,hER,hMR⟩ := hEdgeR (by omega) (by omega)
    rw [← hLen] at hIR hER
    have hij : i = j := Fin.ext (hIL.symm.trans hIR)
    subst j
    have hef := Option.some.inj (hEL.symm.trans hER)
    subst f
    rw [hML,hMR,hReplay i]
  · have hFirst : first ≤ left.length := Nat.le_of_not_gt hEdge
    have hWithin : left.length-first < (copies.map MBQCVerifierCopy.terminalRounds).sum := by
      change left.length < first + (copies.map MBQCVerifierCopy.terminalRounds).sum at hDone
      omega
    obtain ⟨i,row,hIL,hML⟩ := hTerminalL hFirst hWithin
    obtain ⟨j,col,hIR,hMR⟩ := hTerminalR (by omega) (by rw [← hLen]; exact hWithin)
    rw [← hLen] at hIR
    have hPair := Prod.mk.inj (hIL.symm.trans hIR)
    have hij : i = j := Fin.ext hPair.1
    subst j
    obtain rfl := hPair.2
    dsimp only at hML hMR
    rw [hML,hMR,hReplay i]

/-- Equality of all original retained labels implies the same preparation command. -/
theorem RSPMBQCFrontNextSpec.message_eq_of_retainedLabels {S : QFHEScheme} {setup : Str → Str}
    {V : ClassicalVerifier} {x leftTape rightTape keyTape maskTape : Str}
    {left right : Transcript} {sourceRounds : ℕ} {p : RSPPublicSetup}
    {plans : List MBQCCopyPlan} {leftMsg rightMsg : Str}
    (hLeft : RSPMBQCFrontNextSpec S setup V x leftTape keyTape maskTape left sourceRounds p plans leftMsg)
    (hRight : RSPMBQCFrontNextSpec S setup V x rightTape keyTape maskTape right sourceRounds p plans rightMsg)
    (hValid : p.Valid) (hLeftSetup : setup (V.view x leftTape (left.take sourceRounds)) = p.encode)
    (hRightSetup : setup (V.view x rightTape (right.take sourceRounds)) = p.encode)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hPlans : ∀ q ∈ plans, q.Valid) (hLen : left.length = right.length)
    (hSource : sourceRounds ≤ left.length)
    (hDone : left.length < sourceRounds+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum)
    (hRaw : ∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    p.modes.length ≤ (log leftTape left).retained.length →
    (log leftTape left).retainedLabels = (log rightTape right).retainedLabels →
    leftMsg = rightMsg := by
  intro log hKeep hLog
  exact hLeft.message_eq_of_computationLabels hRight hValid hLeftSetup hRightSetup hModes hPlans hLen hSource hDone hRaw
    hKeep (rspComputationLabels_eq_of_retainedLabels (log leftTape left) (log rightTape right) hLog)

/-- After the tag round, the original preparation verifier issues the
same graph or terminal command when the grouped source log, later
replies, and private MBQC tape agree. -/
theorem RSPMBQCFrontNextSpec.message_eq_of_sourceLog {S : QFHEScheme} {setup : Str → Str}
    {V : ClassicalVerifier} {x leftTape rightTape keyTape maskTape : Str}
    {left right : Transcript} {sourceRounds : ℕ} {p : RSPPublicSetup}
    {plans : List MBQCCopyPlan} {leftMsg rightMsg : Str}
    (hLeft : RSPMBQCFrontNextSpec S setup V x leftTape keyTape maskTape left sourceRounds p plans leftMsg)
    (hRight : RSPMBQCFrontNextSpec S setup V x rightTape keyTape maskTape right sourceRounds p plans rightMsg)
    (hValid : p.Valid) (hLeftSetup : setup (V.view x leftTape (left.take sourceRounds)) = p.encode)
    (hRightSetup : setup (V.view x rightTape (right.take sourceRounds)) = p.encode)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hPlans : ∀ q ∈ plans, q.Valid) (hLen : left.length = right.length)
    (hSource : sourceRounds ≤ left.length)
    (hDone : left.length < sourceRounds+mbqcPlanEdgeRounds plans+
      ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum)
    (hRaw : ∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    p.modes.length ≤ (log leftTape left).retained.length →
    log leftTape left = log rightTape right →
    leftMsg = rightMsg := by
  intro log hKeep hLog
  exact hLeft.message_eq_of_retainedLabels hRight hValid hLeftSetup hRightSetup hModes hPlans hLen hSource hDone hRaw
    hKeep (congrArg RSPAttemptLog.retainedLabels hLog)

/-- Source ciphertext history cannot affect the terminal pad record
once the grouped source keys, masks and following raw reports agree. -/
theorem mbqcTerminalKeyAt_eq_of_sourceLog (start : ℕ) (plans : List MBQCCopyPlan)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str)
    (left right : Transcript)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false)
    (slot : ℕ) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let first := start+mbqcPlanEdgeRounds plans
    slot < (copies.map MBQCVerifierCopy.terminalRounds).sum →
    mbqcTerminalKeyAt first copies keys maskTape V x left slot =
      mbqcTerminalKeyAt first copies keys maskTape V x right slot := by
  intro copies first hSlot
  let sizes := copies.map MBQCVerifierCopy.terminalRounds
  let addr := mbqcCopyAtRound sizes slot
  obtain ⟨j,hIndex,_⟩ := mbqcCopyAtRound_within hSlot
  let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
  have hi : addr.1 < copies.length := hIndex.symm ▸ i.isLt
  have hCopy :
      copies.getD addr.1 ⟨⟨0,0,0,0,0⟩,.trap false⟩ = copies[i] := by
    rw [List.getD_eq_getElem _ _ hi]
    congr
  have hPrefix (a : ℕ) (ha : start ≤ a) :
      (((left.take (first+slot)).getD a ([],[])).2.take (V.msgBound x)).getD 0 false =
      (((right.take (first+slot)).getD a ([],[])).2.take (V.msgBound x)).getD 0 false := by
    by_cases h : a < first+slot
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,h,if_true] using hRaw a ha
    · simp [List.getD_eq_getElem?_getD,h]
  have hReplay := mbqcVerifierCopies_replay_eq_of_suffix start plans keys maskTape V x
    (left.take (first+slot)) (right.take (first+slot)) hPrefix i
  unfold mbqcTerminalKeyAt
  dsimp only
  rw [show mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) slot = addr from rfl,hCopy]
  dsimp only at hReplay
  rw [hReplay]

/-- The verifier's complete terminal key log is fixed by the same
grouped source key list and subsequent raw measurements. -/
theorem mbqcTerminalKeyLog_eq_of_sourceLog (start : ℕ) (plans : List MBQCCopyPlan)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str)
    (left right : Transcript)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let first := start+mbqcPlanEdgeRounds plans
    let slots := List.range (copies.map MBQCVerifierCopy.terminalRounds).sum
    slots.map (mbqcTerminalKeyAt first copies keys maskTape V x left) =
      slots.map (mbqcTerminalKeyAt first copies keys maskTape V x right) := by
  intro copies first slots
  apply List.map_congr_left
  intro slot hx
  exact mbqcTerminalKeyAt_eq_of_sourceLog start plans keys maskTape V x left right hRaw slot (List.mem_range.mp hx)

/-- Once the original source tag decision is fixed, the original
preparation verdict is also a function of the grouped source keys and
the rest of the clipped raw measurements. -/
theorem mbqcPreparationChecks_eq_of_sourceLog (start : ℕ) (plans : List MBQCCopyPlan)
    (keys : List Key) (maskTape : Str) (V : ClassicalVerifier) (x : Str)
    (left right : Transcript)
    (hRaw : ∀ j, start ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) :
    let copies := mbqcVerifierCopies 0 0 start plans
    (copies.map (fun q => (q.layout.replay q.choice keys maskTape V x left).accepts q.layout.columns)).all id =
      (copies.map (fun q => (q.layout.replay q.choice keys maskTape V x right).accepts q.layout.columns)).all id := by
  intro copies
  apply congrArg (fun flags : List Bool => flags.all id)
  apply List.map_congr_left
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
  subst q
  exact congrArg (fun r => r.accepts copies[i].layout.columns)
    (mbqcVerifierCopies_replay_eq_of_suffix start plans keys maskTape V x left right hRaw ⟨i,hi⟩)

end QSampVerif.HNTest

end


