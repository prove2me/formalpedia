-- Prove2me | Definitions.hex_cf.hex_07.Def_CVQC_StatePreparation_6ed65f16c2
-- name    : CVQC_StatePreparation_6ed65f16c2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:16:08.152524+00:00
-- url     : https://prove2.me/theorems/cf070491-9eb4-52ac-b966-f9c76e662303
-- title:
--   Source Scheduled Fair Prefix
-- statement:
--   - **Source Scheduled Fair Prefix.** With fixed fair input bits, the actual ticket and original message prepass returns a basis state carrying the same protected assignment.
--   - **Source Core Chronology.** The original preparation axes when the keep pattern selects this attempt. Only a preparation request can occur at a retained position.
--   - **Source Marked Pair Paths.** Each branch shares a public history and carries its two independently evolved states. Its nonnegative classical weight includes only common draws.
--   - **Source Literal Attempt Replay.** The literal original pair of raw replies at this attempt.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceScheduledFairPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceScheduledFairPrefix.lean), [Lem_QSampVerif_NativeSourceCoreChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceCoreChronology.lean), [Lem_QSampVerif_NativeSourceMarkedPairPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedPairPaths.lean), [Lem_QSampVerif_NativeSourceLiteralAttemptReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLiteralAttemptReplay.lean), [Lem_QSampVerif_NativeSourceMarkedPairChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedPairChronology.lean), [Lem_QSampVerif_NativeSourceFixedAttemptCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFixedAttemptCircuit.lean), [Lem_QSampVerif_NativeSourceMarkedPairMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedPairMass.lean), [Lem_QSampVerif_NativeSourcePhaseFormatter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePhaseFormatter.lean), [Lem_QSampVerif_NativeSourceStoppedMarkedMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceStoppedMarkedMass.lean), [Lem_QSampVerif_NativeSourceTapeVote](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeVote.lean), [Lem_QSampVerif_NativeSourceStoppedMarkLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceStoppedMarkLaw.lean), [Lem_QSampVerif_NativeSourceTapeStages](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeStages.lean), [Lem_QSampVerif_NativeSourceTapeSlicePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeSlicePlacement.lean), [Lem_QSampVerif_NativeSourceTapePlacedStage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapePlacedStage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceScheduledFairPrefix.lean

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

import Definitions.hex_0a.hex_48.Def_CVQC_StatePreparation_63e1b17c21
import Definitions.hex_4f.hex_54.Def_CVQC_StatePreparation_3ccdb01c50
import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
import Definitions.hex_43.hex_27.Def_CVQC_QuantumCircuits_69a35964f8
import Definitions.hex_1e.hex_90.Def_CVQC_StatePreparation_292ddfb37f
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_a9.hex_42.Def_CVQC_StatePreparation_5ca6de3dab
import Definitions.hex_4e.hex_d2.Def_CVQC_StatePreparation_5313239582
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_0a.hex_5b.Def_CVQC_StatePreparation_d566297e38
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceScheduledFairPrefix


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open MarkedRuntimeAttempt SourceMarkNativeTicket Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def placedFairCoins (n original rounds K bits diagnosis continuation policy reserved : ℕ) :
    Fin (protectedWidth original rounds bits + K*(bits+bits)) ↪
      Fin (arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy+reserved)) :=
  (fairCoins original rounds K bits).trans (initialPlace n original rounds K bits diagnosis continuation policy reserved)

noncomputable def scheduledAfterFair {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let base := baseWidth original rounds modes.length bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    Layered (arenaWidth P.n rounds (base+reserved)) :=
  let base := baseWidth original rounds modes.length bits diagnosis continuation policy
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  Steane.embedCircuit (initialPlace P.n original rounds modes.length bits diagnosis continuation policy reserved)
      (markedTicketTapeCircuit (ticketBank original rounds modes.length bits) d) ++
    programListCircuit M cap time (scheduledMessageLayout (time := time) P rounds base M hWidth)
      (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes)

theorem scheduledCircuit_eq_fair_append {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let e := placedFairCoins P.n original rounds modes.length bits diagnosis continuation policy reserved
    scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth =
      fairTapeCircuit e ++
        scheduledAfterFair (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth := by
  intro reserved e
  simp only [scheduledCircuit,placedCircuit,circuit,scheduledAfterFair,native_embedCircuit_append,
    fairTapeCircuit_embed,placedFairCoins,e,List.append_assoc]
  rfl

/-- With fixed fair input bits, the actual ticket and original message
prepass returns a basis state carrying the same protected assignment. -/
theorem scheduledAfterFair_basis {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let e := placedFairCoins P.n original rounds K bits diagnosis continuation policy reserved
    ∀ a : Qubits (protectedWidth original rounds bits + K*(bits+bits)),
    let input := Steane.replaceBits e (fun _ => false) a
    ∃ y, runLayered (scheduledAfterFair (time := time) P original rounds bits diagnosis continuation policy
      C₀ d κ L modes M hWidth) (basisAmplitudes input) = basisAmplitudes y ∧ y ∘ e = a := by
  intro K reserved e a input
  let base := baseWidth original rounds K bits diagnosis continuation policy
  let extra := base+reserved
  let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
  let localFair := fairCoins original rounds K bits
  let localInput := Steane.replaceBits localFair (fun _ => false) a
  let bank := ticketBank original rounds K bits
  let program := scheduledMessageLayout (time := time) P rounds base M hWidth
  have hInput : input ∘ place = localInput := by
    funext k
    by_cases hk : k ∈ Set.range localFair
    · obtain ⟨j,rfl⟩ := hk
      change Steane.replaceBits e (fun _ => false) a (e j) =
        Steane.replaceBits localFair (fun _ => false) a (localFair j)
      rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
    · have hOff : place k ∉ Set.range e := fun ⟨j,hj⟩ => hk ⟨j,place.injective hj⟩
      exact (Steane.replaceBits_outside e (fun _ => false) a _ hOff).trans
        (Steane.replaceBits_outside localFair (fun _ => false) a k hk).symm
  obtain ⟨sample,hs,hRead⟩ := markedSourceFairArray_basis bank (protectedCoins original rounds K bits)
    (protectedCoins_off_ticketBank original rounds K bits) d hd a
  let sampler := Steane.embedCircuit place (markedTicketTapeCircuit bank d)
  let sampled := Steane.replaceBits place input sample
  have hSample : runLayered sampler (basisAmplitudes input) = basisAmplitudes sampled :=
    Steane.runEmbedded_basis place _ input sample (by rw [hInput]; exact hs)
  have hProtected (j : Fin (width original rounds K bits)) : place j ∉ Set.range program.workspace := by
    rintro ⟨v,hv⟩
    exact program.disjoint (initialInBase original rounds K bits diagnosis continuation policy j) v hv.symm
  have hBlank (i j : _) : sampled ((program.slot i).work j) = false := by
    have hOff : (program.slot i).work j ∉ Set.range place := fun ⟨k,hk⟩ => hProtected k ⟨(i,j),hk.symm⟩
    rw [show sampled ((program.slot i).work j) = input ((program.slot i).work j) from
      Steane.replaceBits_outside place input sample _ hOff]
    exact Steane.replaceBits_outside e (fun _ => false) a _ (fun ⟨k,hk⟩ => hOff ⟨localFair k,hk⟩)
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  obtain ⟨y,hy,hSame,_⟩ := scheduledMessageLayout_basis P rounds base M hWidth words sampled hBlank hTime hCap
  refine ⟨y,?_,?_⟩
  · change runLayered (sampler ++ programListCircuit M cap time program words) (basisAmplitudes input) = _
    rw [show ∀ u v : Layered (arenaWidth P.n rounds extra), runLayered (u++v) (basisAmplitudes input) =
      runLayered v (runLayered u (basisAmplitudes input)) from fun _ _ => List.foldl_append ..,hSample,hy]
  · funext j
    change y (place (localFair j)) = a j
    rw [hSame _ (hProtected (localFair j)),show sampled (place (localFair j)) = sample (localFair j) from
      Steane.replaceBits_inside place input sample (localFair j)]
    exact congrFun hRead j

/-- Every individual prepared fair history is in the actual coherent
prepass, with its original amplitude. The protected fair bits make all
of the initialized workspaces disjoint. -/
theorem scheduledAfterFair_basisFamily {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)
    let e := placedFairCoins P.n original rounds K bits diagnosis continuation policy reserved
    let t := protectedWidth original rounds bits + K*(bits+bits)
    let post := scheduledAfterFair (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∃ record : Qubits t → Qubits area,
      (∀ a, runLayered post (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) = basisAmplitudes (record a)) ∧
      (∀ a, record a ∘ e = a) ∧
      (runLayered prepass (zeroState area) = ∑ a : Qubits t, (uniformFactor ^ t) • basisAmplitudes (record a)) ∧
      ∀ a, runLayered prepass (zeroState area) (record a) = uniformFactor ^ t := by
  intro K reserved area e t post prepass
  classical
  have hPrepare (a : Qubits t) := scheduledAfterFair_basis P original rounds bits diagnosis continuation policy C₀ d κ L
    modes M hWidth hd hTime hCap a
  choose record hRun hRead using hPrepare
  have hAppend : prepass = fairTapeCircuit e ++ post :=
    scheduledCircuit_eq_fair_append P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
  have hCoh : runLayered prepass (zeroState area) = ∑ a : Qubits t, (uniformFactor ^ t) • basisAmplitudes (record a) := by
    calc
      _ = nativeCircuitLinear post (runLayered (fairTapeCircuit e) (zeroState area)) := by
        rw [hAppend, nativeCircuitLinear_apply]
        exact List.foldl_append ..
      _ = ∑ a : Qubits t, nativeCircuitLinear post ((uniformFactor ^ t) • basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) := by
        rw [fairTapeCircuit_basis_sum,map_sum]
      _ = _ := Finset.sum_congr rfl (fun a _ => by rw [map_smul,nativeCircuitLinear_apply,hRun a])
  refine ⟨record,hRun,hRead,hCoh,fun a => ?_⟩
  rw [hCoh, Finset.sum_apply,Finset.sum_eq_single a]
  · simp [basisAmplitudes]
  · intro b _ hb
    have h : record a ≠ record b := fun he => hb ((hRead b).symm.trans ((congrArg (fun z => z ∘ e) he).symm.trans (hRead a)))
    simp [basisAmplitudes,h]
  · simp

/-- The Born mass of any event on an actual scheduled prefix is the
uniform average over its literal independent fair input assignments.
All earlier original reports and the extractor may remain coherent. -/
theorem scheduledPrefix_fair_expectation {cap time privateWidth : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) (t : ℕ) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let fairInBase := (fairCoins original rounds K bits).trans
      (initialInBase original rounds K bits diagnosis continuation policy)
    ∀ (work : Fin rounds → Fin privateWidth ↪ Fin base)
      (_hOff : ∀ i j, fairInBase j ∉ Set.range (work i))
      (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire))
      (anchors : Fin rounds → Fin 9) (event : Qubits area → Bool),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchors i)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    let after := scheduledAfterFair (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    let e := placedFairCoins P.n original rounds K bits diagnosis continuation policy reserved
    let ψ := prefixState A prepass t
    (∑ y : Qubits area, if event y then ‖ψ y‖^2 else 0) =
      (2^(protectedWidth original rounds bits + K*(bits+bits)) : ℝ)⁻¹ *
        ∑ a : Qubits (protectedWidth original rounds bits + K*(bits+bits)),
          ∑ y : Qubits area, if event y then ‖runLayered (prefixCircuit A after t)
            (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) y‖^2 else 0 := by
  intro K base W reserved area baseWire fairInBase work hOff formats anchors event A prepass after e ψ
  have hStage (φ : QState area) : runLayered (prefixCircuit A after t) φ =
      runLayered (prefixCircuit A [] t) (runLayered after φ) := by
    rw [prefixCircuit_run_from,prefixCircuit_run_from]
    rfl
  have hPreserve (a : Qubits (protectedWidth original rounds bits + K*(bits+bits))) (y : Qubits area)
      (hy : runLayered (prefixCircuit A after t) (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) y ≠ 0) :
      y ∘ e = a := by
    let input := basisAmplitudes (Steane.replaceBits e (fun _ => false) a)
    let initial := runLayered after input
    obtain ⟨z,hz,hRead⟩ := scheduledAfterFair_basis P original rounds bits diagnosis continuation policy C₀ d κ L
      modes M hWidth hd hTime hCap a
    have hInitial (x : Qubits area) (hx : initial x ≠ 0) : x ∘ e = a := by
      have he : x = z := by
        by_contra hne
        change runLayered after input x ≠ 0 at hx
        rw [show runLayered after input = basisAmplitudes z from hz] at hx
        exact hx (by simp [basisAmplitudes,hne])
      exact he.symm ▸ hRead
    have hComm (b : Qubits (protectedWidth original rounds bits + K*(bits+bits))) :
        markedHistoryFiber (fun x => x ∘ e) b (runLayered (prefixCircuit A [] t) initial) =
        runLayered (prefixCircuit A [] t) (markedHistoryFiber (fun x => x ∘ e) b initial) :=
      scheduledPrefix_baseFiber (time := time) P base M hWidth work fairInBase hOff id b t formats anchors initial
    rw [hStage] at hy
    exact historySupport_of_commutes (prefixCircuit A [] t) (fun x => x ∘ e) (fun a' => a' = a)
      initial hComm hInitial y hy
  have hRun : ψ = runLayered (prefixCircuit A after t) (runLayered (fairTapeCircuit e) (zeroState area)) := by
    change prefixState A prepass t = _
    rw [← prefixCircuit_run A prepass t,prefixCircuit_run_from,prefixCircuit_run_from]
    have hPrepass : prepass = fairTapeCircuit e ++ after :=
      scheduledCircuit_eq_fair_append P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    rw [hPrepass]
    exact congrArg (fun φ => ((List.finRange rounds).take t).foldl (fun ψ i => runLayered ((A i).circuit i) ψ) φ)
      (List.foldl_append ..)
  rw [hRun]
  exact fairTapeCircuit_event e (prefixCircuit A after t) (fun y => y ∘ e) event hPreserve

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceCoreChronology


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The original preparation axes when the keep pattern selects this
attempt. Only a preparation request can occur at a retained position. -/
def sourceRequestAxes : RSPAttemptRequest → SourceAxisRequest
  | .prepare axes => axes
  | .test _ => fun _ => Z

/-- A literal chronological core step. Nonretained attempts keep their
original test or surplus preparation response without adding a chart. -/
noncomputable def nativeSourceCoreTaggedStep (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (tag : ℕ × Bool) : NativeSourceKetHistory P.n 0 →ₗ[ℝ] NativeSourceKetHistory P.n 0 :=
  let first := markedOriginalStep P (2*tag.1)
  let next := markedOriginalStep P (2*tag.1+1)
  if tag.2 then nativeSourceCoreRetainedStep S κ L first next (sourceRequestAxes ∘ request tag.1) decode
  else nativeUnretainedKetStep 0 S κ L first next decode (request tag.1)

private theorem cvqcPrivate2_dependentChronologicalApply_constant {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (initial : V) (K : Fin n → V →ₗ[ℝ] V) :
    dependentChronologicalApply (fun _ => V) initial n K =
      (List.finRange n).foldl (fun state i => K i state) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dependentChronologicalApply_succ,List.finRange_succ_last,List.foldl_append,List.foldl_map]
    rw [ih]
    rfl

/-- Running the original fixed keep windows on the live core is
identical to following the single tagged list of native attempts. -/
theorem nativeSourceCoreWindowPaths_eq_tagged (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) (ψ : QState P.n)
    (hReq : ∀ (k : Fin windows.before.length) h,
      request (windows.before.get k).2 h = .prepare (axes k.val h)) :
    nativeSourceCoreWindowPaths P S κ L windows decode request axes ψ =
      windows.tagged.foldl (fun state tag => nativeSourceCoreTaggedStep P S κ L decode request tag state)
        (Finsupp.single ([],ψ) 1) := by
  let x : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  let call := nativeSourceCoreTaggedStep P S κ L decode request
  let step (state : NativeSourceKetHistory P.n 0) (tag : ℕ × Bool) := call tag state
  let tags (row : List ℕ × ℕ) := row.1.map (fun j => (j,false)) ++ [(row.2,true)]
  let fixed i := nativeUnretainedKetStep 0 S κ L (markedOriginalStep P (2*i))
    (markedOriginalStep P (2*i+1)) decode (request i)
  have hFixed (is : List ℕ) (ρ : NativeSourceKetHistory P.n 0) :
      nativeAttemptWindow fixed is ρ = (is.map (fun j => (j,false))).foldl step ρ := by
    rw [nativeAttemptWindow_apply,List.foldl_map]
    rfl
  have hRetain (k : Fin windows.before.length) :
      let i := (windows.before.get k).2
      nativeSourceCoreRetainedStep S κ L (markedOriginalStep P (2*i)) (markedOriginalStep P (2*i+1))
        (axes k.val) decode = call (i,true) := by
    intro i
    have hAxes : axes k.val = sourceRequestAxes ∘ request i := by
      funext h
      change axes k.val h = sourceRequestAxes (request i h)
      rw [hReq k h]
      rfl
    unfold call nativeSourceCoreTaggedStep
    simp only [if_true,hAxes]
  let K (k : Fin windows.before.length) :=
    (nativeSourceCoreRetainedStep S κ L (markedOriginalStep P (2*(windows.before.get k).2))
      (markedOriginalStep P (2*(windows.before.get k).2+1)) (axes k.val) decode).comp
        (nativeAttemptWindow fixed (windows.before.get k).1)
  change nativeAttemptWindow fixed windows.after
    (dependentChronologicalApply (fun _ => NativeSourceKetHistory P.n 0) x windows.before.length K) = _
  rw [cvqcPrivate2_dependentChronologicalApply_constant]
  rw [hFixed]
  unfold RSPKeepWindows.tagged
  change _ = ((windows.before.flatMap tags) ++ windows.after.map (fun j => (j,false))).foldl step x
  rw [List.foldl_append,List.foldl_flatMap]
  congr 1
  have hAt (state : NativeSourceKetHistory P.n 0) (k : Fin windows.before.length) :
      (nativeSourceCoreRetainedStep S κ L (markedOriginalStep P (2*(windows.before.get k).2))
          (markedOriginalStep P (2*(windows.before.get k).2+1)) (axes k.val) decode)
        (nativeAttemptWindow fixed (windows.before.get k).1 state) = (tags (windows.before.get k)).foldl step state := by
    rw [hRetain k,hFixed]
    simp only [tags,List.foldl_append,List.foldl_cons,List.foldl_nil,step]
  simp only [K,LinearMap.comp_apply,hAt]
  rw [← List.foldl_map]
  rw [show (fun i => tags (windows.before.get i)) = tags ∘ windows.before.get from rfl,
    ← List.map_map,List.map_get_finRange,List.foldl_map]

/-- A fixed source setup gives one original chronological replay
through all attempts, with the real core calls selected by its kept list. -/
theorem nativeSourceCoreWindowPaths_eq_originalOrder {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d attempts : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (decode : RSPFirstDecoder) (ψ : QState P.n) :
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length attempts
    let request := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
    let axes := fun k h => sourceRequestAxes (request ((windows.before[k]?).getD ([],0)).2 h)
    nativeSourceCoreWindowPaths P S κ L windows decode request axes ψ =
      (List.range attempts).foldl
        (fun state i => nativeSourceCoreTaggedStep P S κ L decode request
          (i,decide (i ∈ rspKeptIndices choose modes.length attempts)) state)
        (Finsupp.single ([],ψ) 1) := by
  intro choose windows request axes
  rw [nativeSourceCoreWindowPaths_eq_tagged P S κ L windows decode request axes ψ]
  · change (rspSourceKeepWindows choose modes.length attempts).tagged.foldl _ _ = _
    rw [rspSourceKeepWindows_tagged,List.foldl_map]
  · intro k h
    obtain ⟨a,ha⟩ := rspSourceKeepWindows_request_prepare C₀ d attempts modes coins k
    have hGet : (windows.before[k.val]?).getD ([],0) = windows.before.get k := by
      rw [List.getElem?_eq_getElem k.isLt,Option.getD_some]
      rfl
    change rspIndexedRequest C₀ d modes coins (windows.before.get k).2 =
      .prepare (sourceRequestAxes (rspIndexedRequest C₀ d modes coins ((windows.before[k.val]?).getD ([],0)).2))
    rw [hGet,ha]
    rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedPairPaths


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Each branch shares a public history and carries its two independently
evolved states. Its nonnegative classical weight includes only common draws. -/
abbrev NativeSourcePairedHistory (n k : ℕ) :=
  (List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) ×
    QState (nativeSourceWidth n k))) →₀ ℝ

noncomputable def nativeSourcePairedDensity (n k : ℕ) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePublicState n k :=
  Finsupp.linearCombination ℝ fun r => Finsupp.single r.1 (Matrix.vecMulVec r.2.1 (star r.2.2))

/-- Select one positive state at the same public record, summing the
weights of all refinements that give it the same state. -/
noncomputable def nativeSourcePairedSide (n k : ℕ) (right : Bool) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourceKetHistory n k :=
  Finsupp.lmapDomain ℝ ℝ fun p => (p.1,if right then p.2.2 else p.2.1)

theorem nativeSourcePairedSide_single {n k : ℕ} (right : Bool) (h : List NativeSourcePublicRecord)
    (u v : QState (nativeSourceWidth n k)) (weight : ℝ) :
    nativeSourcePairedSide n k right (Finsupp.single (h,(u,v)) weight) =
      Finsupp.single (h,if right then v else u) weight := by
  simp only [nativeSourcePairedSide,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

private noncomputable def cvqcPrivate3_nativeSourceMarkedSideKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (axes : SourceAxisRequest)
    (r : SourceRecord S κ L first) (good : Bool) (ψ : QState n) : QState (regularTagWidth n) :=
  let label := preparationBits (oldSourceLabel S κ L first axes c.decode r)
  let code := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  MarkedKeepLayout.signedBranch next c.anchor (axes,label) true good
    (compiledCHSHFirstState S κ L (Question.frameWidth 9) first code ψ r)

/-- The two sides of a marked call start from their own input and apply
their chosen G/B alternatives to the same literal encrypted reply. -/
noncomputable def nativeSourceMarkedPairKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (ψ φ : QState n) :
    QState (regularTagWidth n) × QState (regularTagWidth n) :=
  let pair := sourceDefectPair f.2
  (cvqcPrivate3_nativeSourceMarkedSideKet S κ L first next c axes r pair.1 ψ,
   cvqcPrivate3_nativeSourceMarkedSideKet S κ L first next c axes r pair.2 φ)

private abbrev cvqcPrivate3_NonnegativeSourceWeights (A : Type*) := {f : A →₀ ℝ // ∀ p, 0 ≤ f p}

private def cvqcPrivate3_zeroWeights {A : Type*} : cvqcPrivate3_NonnegativeSourceWeights A := ⟨0,fun _ => le_rfl⟩

private noncomputable def cvqcPrivate3_singleWeight {A : Type*} (p : A) : cvqcPrivate3_NonnegativeSourceWeights A :=
  ⟨Finsupp.single p 1,fun q => by rw [Finsupp.single_apply]; exact ite_nonneg zero_le_one le_rfl⟩

private noncomputable def cvqcPrivate3_sumWeights {A I : Type*} (s : Finset I)
    (f : I → cvqcPrivate3_NonnegativeSourceWeights A) : cvqcPrivate3_NonnegativeSourceWeights A :=
  ⟨∑ i ∈ s, (f i).val,fun p => by
    rw [Finset.sum_apply']
    exact Finset.sum_nonneg fun i _ => (f i).property p⟩

private noncomputable def cvqcPrivate3_scaleWeights {A : Type*} (c : ℝ) (hc : 0 ≤ c)
    (f : cvqcPrivate3_NonnegativeSourceWeights A) : cvqcPrivate3_NonnegativeSourceWeights A :=
  ⟨c • f.val,fun p => mul_nonneg hc (f.property p)⟩

private noncomputable def cvqcPrivate3_markedReadWeights {n : ℕ} {A : Type*} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (r : NativeSourcePublicRecord)
    (save : Qubits 9 → SourceAxisRequest → SourceRecord S κ L first → Qubits 19 → cvqcPrivate3_NonnegativeSourceWeights A) :
    cvqcPrivate3_NonnegativeSourceWeights A :=
  let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
  let read (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
    if markedReconstructsLabel (.paired f) then save r.2.2 axes s twirl
    else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
      save (fun _ => false) axes s twirl else cvqcPrivate3_zeroWeights
  match f.1.1 with
  | none => cvqcPrivate3_sumWeights (select (preparationQuestion 9 c.axes)) fun s => read c.axes s (fun _ => false)
  | some i => cvqcPrivate3_scaleWeights ((5 : ℝ)^8)⁻¹ (inv_nonneg.mpr (pow_nonneg (by norm_num) 8)) <|
      cvqcPrivate3_sumWeights (Finset.univ : Finset (Fin 8 → Axis)) fun tags =>
        let axes := independentForcedAxes i tags
        cvqcPrivate3_sumWeights (select (preparationQuestion 9 axes)) fun s =>
          cvqcPrivate3_scaleWeights ((1 / 2 : ℝ)^19) (pow_nonneg (by norm_num) 19) <|
            cvqcPrivate3_sumWeights (Finset.univ : Finset (Qubits 19)) fun twirl => read axes s twirl

private noncomputable def cvqcPrivate3_nativeSourceMarkedPairWeights {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) :
    cvqcPrivate3_NonnegativeSourceWeights (List NativeSourcePublicRecord × (QState (nativeSourceWidth n (k+1)) ×
      QState (nativeSourceWidth n (k+1)))) :=
  let w := nativeSourceWidth n k
  cvqcPrivate3_markedReadWeights S κ L first c f r fun label axes s twirl =>
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
    let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
    cvqcPrivate3_singleWeight (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
      retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w))

/-- Refine a selected signed family into its literal pair histories. The
unused forced settings occur only on families that physically sample them. -/
noncomputable def nativeSourceMarkedPairPacketPaths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) : NativeSourcePairedHistory n (k+1) :=
  (cvqcPrivate3_nativeSourceMarkedPairWeights k S κ L first next c f h r ψ φ).val

private theorem cvqcPrivate3_sumWeights_off_point {A I : Type*} (s : Finset I) (f : I → cvqcPrivate3_NonnegativeSourceWeights A)
    (p : A) (h : ∀ i ∈ s, (f i).val p = 0) : (cvqcPrivate3_sumWeights s f).val p = 0 := by
  unfold cvqcPrivate3_sumWeights
  exact (Finset.sum_apply' p).trans (Finset.sum_eq_zero h)

private theorem cvqcPrivate3_scaleWeights_off_point {A : Type*} (w : ℝ) (hw : 0 ≤ w)
    (f : cvqcPrivate3_NonnegativeSourceWeights A) (p : A) (h : f.val p = 0) : (cvqcPrivate3_scaleWeights w hw f).val p = 0 := by
  simp only [cvqcPrivate3_scaleWeights,Finsupp.smul_apply,h,smul_zero]

private theorem cvqcPrivate3_markedReadWeights_off_point {n : ℕ} {A : Type*} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (r : NativeSourcePublicRecord)
    (save : Qubits 9 → SourceAxisRequest → SourceRecord S κ L first → Qubits 19 → cvqcPrivate3_NonnegativeSourceWeights A)
    (p : A) (hSave : ∀ label axes s w, (save label axes s w).val p = 0) :
    (cvqcPrivate3_markedReadWeights S κ L first c f r save).val p = 0 := by
  let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
  let read (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (w : Qubits 19) :=
    if markedReconstructsLabel (.paired f) then save r.2.2 axes s w
    else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
      save (fun _ => false) axes s w else cvqcPrivate3_zeroWeights
  have hRead (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (w : Qubits 19) :
      (read axes s w).val p = 0 := by
    unfold read
    split
    · exact hSave _ _ _ _
    · split
      · exact hSave _ _ _ _
      · exact Finsupp.zero_apply
  let stage (i : Fin 19) (tags : Fin 8 → Axis) :=
    let axes := independentForcedAxes i tags
    cvqcPrivate3_sumWeights (select (preparationQuestion 9 axes)) fun s =>
      cvqcPrivate3_scaleWeights ((1 / 2 : ℝ)^19) (pow_nonneg (by norm_num) 19) <|
        cvqcPrivate3_sumWeights (Finset.univ : Finset (Qubits 19)) fun w => read axes s w
  let paths := match f.1.1 with
    | none => cvqcPrivate3_sumWeights (select (preparationQuestion 9 c.axes)) fun s => read c.axes s (fun _ => false)
    | some i => cvqcPrivate3_scaleWeights ((5 : ℝ)^8)⁻¹ (inv_nonneg.mpr (pow_nonneg (by norm_num) 8)) <|
        cvqcPrivate3_sumWeights (Finset.univ : Finset (Fin 8 → Axis)) (stage i)
  change paths.val p = 0
  unfold paths
  split
  · exact cvqcPrivate3_sumWeights_off_point _ _ p (fun s _ => hRead c.axes s _)
  · rename_i i hi
    apply cvqcPrivate3_scaleWeights_off_point
    apply cvqcPrivate3_sumWeights_off_point
    intro tags _
    unfold stage
    apply cvqcPrivate3_sumWeights_off_point
    intro s _
    apply cvqcPrivate3_scaleWeights_off_point
    exact cvqcPrivate3_sumWeights_off_point _ _ p (fun w _ => hRead (independentForcedAxes i tags) s w)

/-- Every refinement of one marked packet appends exactly that public
record to the existing shared history. -/
theorem nativeSourceMarkedPairPacketPaths_off_record {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k))
    (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth n (k+1)) × QState (nativeSourceWidth n (k+1))))
    (hp : p.1 ≠ h ++ [r]) :
    nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ p = 0 := by
  let save (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
    let w := nativeSourceWidth n k
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
    let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
    cvqcPrivate3_singleWeight (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
      retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w))
  have hSave (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (w : Qubits 19) :
      (save label axes s w).val p = 0 := by
    unfold save cvqcPrivate3_singleWeight
    rw [Finsupp.single_eq_of_ne]
    exact fun he => hp (congrArg Prod.fst he)
  exact cvqcPrivate3_markedReadWeights_off_point S κ L first c f r save p hSave

/-- The exact choice of inherited or freshly drawn native settings on
a fixed public packet. The reading function receives the complete
compatible raw record and native twirl. -/
noncomputable def nativeSourceMarkedRecordFold {R Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (force : Option (Fin 19)) (axes : SourceAxisRequest) (select : SourceAxisRequest → Finset R)
    (read : SourceAxisRequest → R → Qubits 19 → Y) : Y :=
  match force with
  | none => ∑ s ∈ select axes, read axes s (fun _ => false)
  | some i => ((5 : ℝ)^8)⁻¹ • ∑ tags : Fin 8 → Axis,
      let W := independentForcedAxes i tags
      ∑ s ∈ select W, (1 / 2 : ℝ)^19 • ∑ twirl : Qubits 19, read W s twirl

theorem nativeSourceMarkedRecordFold_map {R Y Z : Type*}
    [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid Z] [Module ℝ Z]
    (force : Option (Fin 19)) (axes : SourceAxisRequest) (select : SourceAxisRequest → Finset R)
    (read : SourceAxisRequest → R → Qubits 19 → Y) (f : Y →ₗ[ℝ] Z) :
    f (nativeSourceMarkedRecordFold force axes select read) =
      nativeSourceMarkedRecordFold force axes select (fun a s t => f (read a s t)) := by
  cases force <;> simp only [nativeSourceMarkedRecordFold,map_sum,map_smul]

/-- Resolve a marked packet at its original public record. Both sides of
each alternative share the complete raw response and the exact
auxiliary axes, reconstruction label and native twirl coins. -/
theorem nativeSourceMarkedPairPacketPaths_fold {n : ℕ} {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (k : ℕ) (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep (nativeSourceWidth n k))
    (c : NativeSourceChoice) (f : SourceDefectFamily) (h : List NativeSourcePublicRecord)
    (r : NativeSourcePublicRecord) (ψ φ : QState (nativeSourceWidth n k))
    (read : NativeSourcePairedHistory n (k+1) →ₗ[ℝ] Y) :
    let w := nativeSourceWidth n k
    let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
    let consume (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
      let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
      let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
      read (Finsupp.single (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
        retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w)) 1)
    let raw (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
      if markedReconstructsLabel (.paired f) then consume r.2.2 axes s twirl
      else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
        consume (fun _ => false) axes s twirl else 0
    read (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
      match f.1.1 with
      | none => ∑ s ∈ select (preparationQuestion 9 c.axes), raw c.axes s (fun _ => false)
      | some i => ((5 : ℝ)^8)⁻¹ • ∑ tags : Fin 8 → Axis,
          let axes := independentForcedAxes i tags
          ∑ s ∈ select (preparationQuestion 9 axes), (1 / 2 : ℝ)^19 • ∑ twirl : Qubits 19, raw axes s twirl := by
  intro w select consume raw
  let save (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
    let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
    cvqcPrivate3_singleWeight (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
      retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w))
  have hRaw (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :
      read ((if markedReconstructsLabel (.paired f) then save r.2.2 axes s twirl
        else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
          save (fun _ => false) axes s twirl else cvqcPrivate3_zeroWeights).val) = raw axes s twirl := by
    unfold raw
    split
    · rfl
    · split
      · rfl
      · exact map_zero read
  cases hF : f.1.1 with
  | none =>
    simp only [nativeSourceMarkedPairPacketPaths, cvqcPrivate3_nativeSourceMarkedPairWeights, cvqcPrivate3_markedReadWeights,
      hF, cvqcPrivate3_sumWeights, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact hRaw c.axes s _
  | some i =>
    simp only [nativeSourceMarkedPairPacketPaths, cvqcPrivate3_nativeSourceMarkedPairWeights, cvqcPrivate3_markedReadWeights,
      hF, cvqcPrivate3_scaleWeights, cvqcPrivate3_sumWeights, map_smul, map_sum]
    apply congrArg (fun z : Y => ((5 : ℝ)^8)⁻¹ • z)
    apply Finset.sum_congr rfl
    intro tags _
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun z : Y => (1 / 2 : ℝ)^19 • z)
    apply Finset.sum_congr rfl
    intro twirl _
    exact hRaw _ s twirl

theorem nativeSourceMarkedPairPacketPaths_fold_exact {n : ℕ} {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (k : ℕ) (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep (nativeSourceWidth n k))
    (c : NativeSourceChoice) (f : SourceDefectFamily) (h : List NativeSourcePublicRecord)
    (r : NativeSourcePublicRecord) (ψ φ : QState (nativeSourceWidth n k))
    (read : NativeSourcePairedHistory n (k+1) →ₗ[ℝ] Y) :
    let w := nativeSourceWidth n k
    let select (U : SourceAxisRequest) := nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 U)
    let consume (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
      let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
      let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
      read (Finsupp.single (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
        retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w)) 1)
    let raw (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
      if markedReconstructsLabel (.paired f) then consume r.2.2 axes s twirl
      else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
        consume (fun _ => false) axes s twirl else 0
    read (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
      nativeSourceMarkedRecordFold f.1.1 c.axes select raw :=
  nativeSourceMarkedPairPacketPaths_fold k S κ L first next c f h r ψ φ read

private theorem cvqcPrivate3_sourceWeights_ite_val {A : Type*} (p : Prop) [Decidable p] (a b : cvqcPrivate3_NonnegativeSourceWeights A) :
    (if p then a else b).val = if p then a.val else b.val := by split <;> rfl

private theorem cvqcPrivate3_markedReadWeights_map_eq {n : ℕ} {A B : Type*} [AddCommMonoid B] [Module ℝ B]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (r : NativeSourcePublicRecord) (T : (A →₀ ℝ) →ₗ[ℝ] B)
    (a b : Qubits 9 → SourceAxisRequest → SourceRecord S κ L first → Qubits 19 → cvqcPrivate3_NonnegativeSourceWeights A)
    (h : ∀ label axes s twirl, T (a label axes s twirl).val = T (b label axes s twirl).val) :
    T (cvqcPrivate3_markedReadWeights S κ L first c f r a).val = T (cvqcPrivate3_markedReadWeights S κ L first c f r b).val := by
  rcases f with ⟨⟨i,reconstruct⟩,pair⟩
  cases i with
  | none =>
    simp only [cvqcPrivate3_markedReadWeights,cvqcPrivate3_sumWeights,cvqcPrivate3_sourceWeights_ite_val,cvqcPrivate3_zeroWeights,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    split
    · exact h _ _ _ _
    · split
      · exact h _ _ _ _
      · rfl
  | some i =>
    simp only [cvqcPrivate3_markedReadWeights,cvqcPrivate3_sumWeights,cvqcPrivate3_scaleWeights,cvqcPrivate3_sourceWeights_ite_val,cvqcPrivate3_zeroWeights,map_smul,map_sum]
    apply congrArg (fun x : B => ((5 : ℝ)^8)⁻¹ • x)
    apply Finset.sum_congr rfl
    intro tags _
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun x : B => ((1 / 2 : ℝ)^19) • x)
    apply Finset.sum_congr rfl
    intro twirl _
    split
    · exact h _ _ _ _
    · split
      · exact h _ _ _ _
      · rfl

theorem nativeSourceMarkedPairPacketPaths_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) :
    let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
    nativeSourcePairedDensity n (k+1) (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
      Finsupp.single (h++[r]) (Matrix.reindex e e
        (nativeSourceFilteredFamily S κ L first next c.anchor c.axes c.decode
          (nativeSourcePublicSelection S κ L first (r.1,r.2.1)) (Matrix.vecMulVec ψ (star φ)) f r.2.2)) := by
  intro e
  let w := nativeSourceWidth n k
  let lift := (Finsupp.lsingle (h++[r])).comp
    (Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap
  let D := nativeSourcePairedDensity n (k+1)
  let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
  let ρ := Matrix.vecMulVec ψ (star φ)
  have hSave (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :
      let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
      let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
      D (Finsupp.single (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
        retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w)) 1) =
        lift (markedAnswerRead label (nativeWordChannel C (nativeMarkedRawCross S κ L first next c.anchor
          axes c.decode s f.2 ρ))) := by
    intro pair C
    rw [show nativeMarkedRawCross S κ L first next c.anchor axes c.decode s f.2 ρ =
      Matrix.vecMulVec pair.1 (star pair.2) from
      nativeMarkedRawCross_actual S κ L first next c.anchor axes c.decode s f.2 ψ φ]
    rw [nativeWordChannel_dyad,markedAnswerRead_apply,retainedAnswerBlock_vecMulVec]
    simp only [D,nativeSourcePairedDensity,Finsupp.linearCombination_single,one_smul,lift,
      LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv,Finsupp.lsingle_apply]
    rfl
  change D (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
    lift (nativeSourceFilteredFamily S κ L first next c.anchor c.axes c.decode select ρ f r.2.2)
  rw [nativeSourceFilteredFamily_eq_markedRecords]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    simp only [nativeSourceMarkedPairPacketPaths,cvqcPrivate3_nativeSourceMarkedPairWeights,cvqcPrivate3_markedReadWeights,nativeMarkedFamilyRecordValue,
      cvqcPrivate3_sumWeights,cvqcPrivate3_sourceWeights_ite_val,cvqcPrivate3_singleWeight,cvqcPrivate3_zeroWeights,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    split
    · exact hSave _ _ _ _
    · split
      · exact hSave _ _ _ _
      · simp only [map_zero]
  | some i =>
    simp only [nativeSourceMarkedPairPacketPaths,cvqcPrivate3_nativeSourceMarkedPairWeights,cvqcPrivate3_markedReadWeights,nativeMarkedFamilyRecordValue,
      cvqcPrivate3_sumWeights,cvqcPrivate3_scaleWeights,cvqcPrivate3_sourceWeights_ite_val,cvqcPrivate3_singleWeight,cvqcPrivate3_zeroWeights,map_smul,map_sum]
    apply congrArg (fun x : NativeSourcePublicState n (k+1) => ((5 : ℝ)^8)⁻¹ • x)
    apply Finset.sum_congr rfl
    intro tags _
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun x : NativeSourcePublicState n (k+1) => (1 / 2 : ℝ)^19 • x)
    apply Finset.sum_congr rfl
    intro twirl _
    exact hSave _ _ _ _

theorem nativeSourceMarkedPairPacketPaths_nonneg {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) :
    ∀ p, 0 ≤ nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ p :=
  (cvqcPrivate3_nativeSourceMarkedPairWeights k S κ L first next c f h r ψ φ).property

private theorem cvqcPrivate3_nativeSourceMarkedPairKet_side_congr {w : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep w) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (axes : SourceAxisRequest) (record : SourceRecord S κ L first) (ψ φ ψ' φ' : QState w) (right : Bool)
    (hInput : (if right then φ else ψ) = (if right then φ' else ψ')) :
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes record
    (if right then (pair ψ φ).2 else (pair ψ φ).1) =
      (if right then (pair ψ' φ').2 else (pair ψ' φ').1) := by
  intro pair
  cases right with
  | false =>
    simp only [Bool.false_eq_true,if_false] at hInput
    exact congrArg (cvqcPrivate3_nativeSourceMarkedSideKet S κ L first next c axes record (sourceDefectPair f.2).1) hInput
  | true =>
    simp only [if_true] at hInput
    exact congrArg (cvqcPrivate3_nativeSourceMarkedSideKet S κ L first next c axes record (sourceDefectPair f.2).2) hInput

/-- The positive marginal on a fixed marked family is independent of
the incoming state on the other side of the signed term. -/
theorem nativeSourceMarkedPairPacketPaths_side_congr {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ ψ' φ' : QState (nativeSourceWidth n k)) (right : Bool)
    (hInput : (if right then φ else ψ) = (if right then φ' else ψ')) :
    nativeSourcePairedSide n (k+1) right
      (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
    nativeSourcePairedSide n (k+1) right
      (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ' φ') := by
  let w := nativeSourceWidth n k
  let side := nativeSourcePairedSide n (k+1) right
  let save (a b : QState w) (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first)
      (twirl : Qubits 19) : cvqcPrivate3_NonnegativeSourceWeights
        (List NativeSourcePublicRecord × (QState (nativeSourceWidth n (k+1)) × QState (nativeSourceWidth n (k+1)))) :=
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes s a b
    let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
    let ket (v : QState (regularTagWidth w)) := retainedRecordedKet label (runLayered C v) ∘ retainedLayoutBasis w
    cvqcPrivate3_singleWeight (h++[r],(ket pair.1,ket pair.2))
  change side (cvqcPrivate3_markedReadWeights S κ L first c f r (save ψ φ)).val =
    side (cvqcPrivate3_markedReadWeights S κ L first c f r (save ψ' φ')).val
  apply cvqcPrivate3_markedReadWeights_map_eq
  intro label axes s twirl
  let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
  let ket (a : QState (regularTagWidth w)) : QState (nativeSourceWidth n (k+1)) :=
    retainedRecordedKet label (runLayered C a) ∘ retainedLayoutBasis w
  let pair := nativeSourceMarkedPairKet S κ L first next c f axes s
  have hSingle (a b : QState (nativeSourceWidth n (k+1))) :
      side (Finsupp.single (h++[r],(a,b)) 1) =
        Finsupp.single (h++[r],if right then b else a) 1 :=
    nativeSourcePairedSide_single (n := n) (k := k+1) right (h++[r]) a b 1
  change side (Finsupp.single (h++[r],(ket (pair ψ φ).1,ket (pair ψ φ).2)) 1) =
    side (Finsupp.single (h++[r],(ket (pair ψ' φ').1,ket (pair ψ' φ').2)) 1)
  rw [hSingle,hSingle]
  have hSelect := cvqcPrivate3_nativeSourceMarkedPairKet_side_congr S κ L first next c f axes s ψ φ ψ' φ' right hInput
  have hRecorded := congrArg (fun a => Finsupp.single (h++[r],ket a) (1 : ℝ)) hSelect
  simpa only [apply_ite] using hRecorded

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLiteralAttemptReplay


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The literal original pair of raw replies at this attempt. -/
abbrev NativeSourceAttemptRaw (P : Prover) (i : ℕ) :=
  Outcome P.steps[2*i]? × Outcome P.steps[2*i+1]?

private def cvqcPrivate4_nativeSourceAttemptChoiceEquiv (P : Prover) (i : ℕ) (S : QFHEScheme) (κ L : ℕ) :
    (RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P i) ≃
      NativeUnretainedAttemptRecord S κ L (markedOriginalStep P (2*i)) (markedOriginalStep P (2*i+1)) where
  toFun v := ((v.1.1,v.1.2,originalStepOutcomeEquiv P (2*i) v.2.1),originalStepOutcomeEquiv P (2*i+1) v.2.2)
  invFun r := ((r.1.1,r.1.2.1),((originalStepOutcomeEquiv P (2*i)).symm r.1.2.2,(originalStepOutcomeEquiv P (2*i+1)).symm r.2))
  left_inv := by rintro ⟨⟨g,c⟩,⟨a,b⟩⟩; simp
  right_inv := by rintro ⟨⟨g,c,a⟩,b⟩; simp

/-- The literal two-round response on the original verifier tape,
including its opaque sent packet and the grouped verdict or label. -/
noncomputable def nativeSourceLiteralAttempt {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (i : ℕ) (kept : Bool) (request : RSPAttemptRequest) (decode : RSPFirstDecoder)
    (seed : RSPAttemptCoins S κ L bits) (raw : NativeSourceAttemptRaw P i)
    (p : List NativeSourcePublicRecord × QState P.n) : List NativeSourcePublicRecord × QState P.n :=
  let A := if kept then RSPAttemptRequest.prepare (sourceRequestAxes request) else request
  let sent := rspAttemptFirstPacket A seed
  let a := reply P.steps[2*i]? raw.1
  let b := reply P.steps[2*i+1]? raw.2
  let decoded := rspAttemptDecode decode A seed a
  let label : Qubits 9 := match A with
    | .test trial => fun j => decide (j.val=0) && trial.acceptsReport decoded b
    | .prepare _ => if kept then preparationBits decoded else fun _ => false
  let φ := sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? sent p.2 raw.1
  let ψ := response P.steps[2*i+1]? A.secondMessage φ raw.2
  (p.1 ++ [(sent,tup [a,b],label)],ψ)

/-- The pure real core call sums exactly the original cryptographic seed
choices and both actual native raw replies, including omitted rounds. -/
theorem nativeSourceCoreTaggedStep_literal (P : Prover) (S : QFHEScheme) (κ L bits i : ℕ) (kept : Bool)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (setup : RSPAttemptSetupCoins bits) (p : List NativeSourcePublicRecord × QState P.n) :
    nativeSourceCoreTaggedStep P S κ L decode request (i,kept) (Finsupp.single p 1) =
      ∑ z : RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P i,
        Finsupp.single (nativeSourceLiteralAttempt P i kept (request i p.1) decode
          (rspAttemptCoinsFromSections setup z.1) z.2 p) 1 := by
  let first := markedOriginalStep P (2*i)
  let next := markedOriginalStep P (2*i+1)
  let E := cvqcPrivate4_nativeSourceAttemptChoiceEquiv P i S κ L
  cases kept with
  | false =>
    let A := request i p.1
    let q := A.first.fixedCode (Question.frameWidth 9)
    let branch (r : NativeUnretainedAttemptRecord S κ L first next) : NativeSourceKetHistory P.n 0 :=
      Finsupp.single (p.1 ++ [nativeUnretainedPublicRecord S κ L first next decode A r],
        response (some next) A.secondMessage
          (compiledCHSHFirstState S κ L (Question.frameWidth 9) first q p.2 r.1)
          (show Outcome (some next) from r.2)) 1
    simp only [nativeSourceCoreTaggedStep,Bool.false_eq_true,if_false,nativeUnretainedKetStep,
      Finsupp.linearCombination_single,one_smul]
    change (∑ r, branch r) = _
    rw [← E.sum_comp branch]
    apply Finset.sum_congr rfl
    intro z _
    let seed := rspAttemptCoinsFromSections setup z.1
    have hFirst : compiledCHSHFirstState S κ L (Question.frameWidth 9) first q p.2
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) =
        sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) p.2 z.2.1 :=
      compiledOriginalSourceFirstReply P i A seed z.2.1 p.2
    have hSecond (φ : QState P.n) : response (some next) A.secondMessage φ
        (show Outcome (some next) from originalStepOutcomeEquiv P (2*i+1) z.2.2) =
      response P.steps[2*i+1]? A.secondMessage φ z.2.2 :=
      originalStepOutcomeEquiv_response P (2*i+1) A.secondMessage z.2.2 φ
    have hWord₁ := originalStepOutcomeEquiv_word P (2*i) z.2.1
    have hWord₂ := originalStepOutcomeEquiv_word P (2*i+1) z.2.2
    have hLabel : compiledCHSHFirstLabel S κ L (Question.frameWidth 9)
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) (A.first.fixedCode (Question.frameWidth 9)) decode =
      rspAttemptDecode decode A seed (List.ofFn (originalStepOutcomeEquiv P (2*i) z.2.1)) :=
      (rspAttemptDecode_eq_original decode A seed (originalStepOutcomeEquiv P (2*i) z.2.1)).symm
    unfold branch nativeSourceLiteralAttempt nativeUnretainedPublicRecord nativeSourceOriginalPacket
    dsimp only [E,cvqcPrivate4_nativeSourceAttemptChoiceEquiv,Equiv.coe_fn_mk]
    rw [hFirst,hSecond,hLabel,hWord₁,hWord₂]
    cases h : request i p.1 <;> simp [A,h,rspAttemptFirstPacket,rspAttemptCoinsFromSections,seed]
  | true =>
    let axes := sourceRequestAxes (request i p.1)
    let A := RSPAttemptRequest.prepare axes
    let q := preparationQuestion 9 axes
    let branch (z : NativeUnretainedAttemptRecord S κ L first next) : NativeSourceKetHistory P.n 0 :=
      let packet := nativeSourceOriginalPacket S κ L first q z.1
      Finsupp.single
        (p.1 ++ [(packet.1,tup [packet.2,List.ofFn z.2],preparationBits (oldSourceLabel S κ L first axes decode z.1))],
          response (some next) [] (compiledCHSHFirstState S κ L (Question.frameWidth 9) first
            (q.fixedCode (Question.frameWidth 9)) p.2 z.1) (show Outcome (some next) from z.2)) 1
    simp only [nativeSourceCoreTaggedStep,if_true,nativeSourceCoreRetainedStep,Finsupp.linearCombination_single,one_smul]
    change (∑ r, ∑ a, branch (r,a)) = _
    rw [← Fintype.sum_prod_type,← E.sum_comp branch]
    apply Finset.sum_congr rfl
    intro z _
    let seed := rspAttemptCoinsFromSections setup z.1
    have hFirst : compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) p.2
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) =
        sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) p.2 z.2.1 :=
      compiledOriginalSourceFirstReply P i A seed z.2.1 p.2
    have hSecond (φ : QState P.n) : response (some next) [] φ
        (show Outcome (some next) from originalStepOutcomeEquiv P (2*i+1) z.2.2) =
      response P.steps[2*i+1]? [] φ z.2.2 :=
      originalStepOutcomeEquiv_response P (2*i+1) [] z.2.2 φ
    have hWord₁ := originalStepOutcomeEquiv_word P (2*i) z.2.1
    have hWord₂ := originalStepOutcomeEquiv_word P (2*i+1) z.2.2
    have hLabel : compiledCHSHFirstLabel S κ L (Question.frameWidth 9)
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) (A.first.fixedCode (Question.frameWidth 9)) decode =
      rspAttemptDecode decode A seed (List.ofFn (originalStepOutcomeEquiv P (2*i) z.2.1)) :=
      (rspAttemptDecode_eq_original decode A seed (originalStepOutcomeEquiv P (2*i) z.2.1)).symm
    have hLabel' : decodedLabel S κ L (Question.frameWidth 9)
        (z.1.1,z.1.2,originalStepOutcomeEquiv P (2*i) z.2.1) (q.fixedCode (Question.frameWidth 9)) decode =
      rspAttemptDecode decode A seed (List.ofFn (originalStepOutcomeEquiv P (2*i) z.2.1)) := hLabel
    unfold branch nativeSourceLiteralAttempt nativeSourceOriginalPacket oldSourceLabel
    dsimp only [E,cvqcPrivate4_nativeSourceAttemptChoiceEquiv,Equiv.coe_fn_mk]
    rw [hFirst,hSecond,hLabel',hWord₁,hWord₂]
    rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedPairChronology


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate5_PairedRecord (n k : ℕ) :=
  List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) × QState (nativeSourceWidth n k))

private noncomputable def cvqcPrivate5_pairedDensityRecord {n k : ℕ} (p : cvqcPrivate5_PairedRecord n k) : NativeSourcePublicState n k :=
  Finsupp.single p.1 (Matrix.vecMulVec p.2.1 (star p.2.2))

private theorem cvqcPrivate5_pairedDensity_step {n k l : ℕ} (f : cvqcPrivate5_PairedRecord n k → NativeSourcePairedHistory n l)
    (g : NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n l)
    (h : ∀ p, nativeSourcePairedDensity n l (f p) = g (cvqcPrivate5_pairedDensityRecord p))
    (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n l (Finsupp.linearCombination ℝ f x) = g (nativeSourcePairedDensity n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    have hInput : nativeSourcePairedDensity n k (Finsupp.single p c) = c • cvqcPrivate5_pairedDensityRecord p := by
      simp only [nativeSourcePairedDensity,Finsupp.linearCombination_single,cvqcPrivate5_pairedDensityRecord]
    simp only [Finsupp.linearCombination_single,map_smul,hInput,h p]

private noncomputable def cvqcPrivate5_unretainedPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n k :=
  Finsupp.linearCombination ℝ fun p => ∑ r : NativeUnretainedAttemptRecord S κ L first next,
    let A := request p.1
    let op := (nativeUnretainedAttempt S κ L first next A).op r
    Finsupp.single (p.1++[nativeUnretainedPublicRecord S κ L first next decode A r],(op *ᵥ p.2.1,op *ᵥ p.2.2)) 1

private theorem cvqcPrivate5_unretainedPairStep_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n k (cvqcPrivate5_unretainedPairStep k S κ L first next decode request x) =
      nativeUnretainedPublicTransform k S κ L first next decode request (nativeSourcePairedDensity n k x) := by
  unfold cvqcPrivate5_unretainedPairStep
  apply cvqcPrivate5_pairedDensity_step
  intro p
  rw [cvqcPrivate5_pairedDensityRecord,nativeUnretainedPublicTransform_single]
  simp only [map_sum,nativeSourcePairedDensity,Finsupp.linearCombination_single,one_smul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

private noncomputable def cvqcPrivate5_preparationPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r : Qubits 9 × NativePreparationRecord S κ L first,
    let op := (nativeCompleteSourceCall S κ L first next (choose p.1)).op r
    Finsupp.single (p.1++[nativeSourcePublicRecord S κ L first (choose p.1) r],(op *ᵥ p.2.1,op *ᵥ p.2.2)) 1

private theorem cvqcPrivate5_preparationPairStep_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n (k+1) (cvqcPrivate5_preparationPairStep k S κ L (first k) (next k) (choose k) x) =
      nativeSourcePublicTransform S κ L first next choose k (nativeSourcePairedDensity n k x) := by
  unfold cvqcPrivate5_preparationPairStep
  apply cvqcPrivate5_pairedDensity_step
  intro p
  rw [cvqcPrivate5_pairedDensityRecord,nativeSourcePublicTransform_single]
  simp only [map_sum,nativeSourcePairedDensity,Finsupp.linearCombination_single,one_smul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

private noncomputable def cvqcPrivate5_secondPairStep {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) : NativeSourcePairedHistory n (k+1) →ₗ[ℝ] NativeSourcePairedHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r : Qubits next.outW.length,
    let op := (nativeMarkedSecondLinear next anchor [] r).toMatrix'
    Finsupp.single (recordRetainedSecond p.1 (List.ofFn r),(op *ᵥ p.2.1,op *ᵥ p.2.2)) 1

private theorem cvqcPrivate5_secondPairStep_density {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (x : NativeSourcePairedHistory n (k+1)) :
    nativeSourcePairedDensity n (k+1) (cvqcPrivate5_secondPairStep k next anchor x) =
      nativeRetainedSecondTransform k next anchor (nativeSourcePairedDensity n (k+1) x) := by
  unfold cvqcPrivate5_secondPairStep
  apply cvqcPrivate5_pairedDensity_step
  intro p
  rw [cvqcPrivate5_pairedDensityRecord,nativeRetainedSecondTransform,Finsupp.lsum_single]
  simp only [nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk,map_sum,nativeSourcePairedDensity,
    Finsupp.linearCombination_single,one_smul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

private noncomputable def cvqcPrivate5_markedPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k))
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r ∈ nativeSourceQuestionSupport S κ L first (choose p.1).reference,
    nativeSourceMarkedPairPacketPaths k S κ L first next (choose p.1) f p.1 r p.2.1 p.2.2

private theorem cvqcPrivate5_markedPairStep_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily)
    (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n (k+1) (cvqcPrivate5_markedPairStep k S κ L (first k) (next k) (choose k) f x) =
      nativeSourceFamilyTransform S κ L first next choose k f (nativeSourcePairedDensity n k x) := by
  unfold cvqcPrivate5_markedPairStep
  apply cvqcPrivate5_pairedDensity_step
  intro p
  rw [cvqcPrivate5_pairedDensityRecord,nativeSourceFamilyTransform_single,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [nativeSourceFilteredFamilyMap_apply] using
    nativeSourceMarkedPairPacketPaths_density k S κ L (first k) (next k) (choose k p.1) f p.1 r p.2.1 p.2.2

private theorem cvqcPrivate5_unretainedPairWindow_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : ℕ → RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (window : List ℕ)
    (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n k (nativeAttemptWindow (fun i =>
      cvqcPrivate5_unretainedPairStep k S κ L (first i) (next i) decode (request i)) window x) =
      nativeAttemptWindow (fun i =>
        nativeUnretainedPublicTransform k S κ L (first i) (next i) decode (request i)) window
        (nativeSourcePairedDensity n k x) := by
  simp only [nativeAttemptWindow_apply]
  induction window generalizing x with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons,ih,cvqcPrivate5_unretainedPairStep_density]

/-- The complete original chronology of a signed source branch, with
its shared test and raw-answer histories and two native amplitudes. -/
noncomputable def nativeSourceMarkedPairWindows (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) :
    NativeSourcePairedHistory P.n windows.before.length :=
  let n := windows.before.length
  let first := nativeOriginalRetainedStep P windows false
  let second := nativeOriginalRetainedStep P windows true
  let unretained k j := cvqcPrivate5_unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let kept (i : Fin n) := match mode i with
    | .inl b => cvqcPrivate5_preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b})
    | .inr f => cvqcPrivate5_markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f
  let initial : NativeSourcePairedHistory P.n 0 := Finsupp.single ([],(ψ,φ)) 1
  nativeAttemptWindow (unretained n) windows.after
    (dependentChronologicalApply (NativeSourcePairedHistory P.n) initial n fun i =>
      ((cvqcPrivate5_secondPairStep i.val (second i.val) (anchor i.val)).comp (kept i)).comp
        (nativeAttemptWindow (unretained i.val) (windows.before.get i).1))

/-- The paired paths realize the original stopped expansion on any
fixed real, ideal, and marked choices, with the same interleaved tests. -/
theorem nativeSourceMarkedPairWindows_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) :
    let first := nativeOriginalRetainedStep P windows false
    let second := nativeOriginalRetainedStep P windows true
    nativeSourcePairedDensity P.n windows.before.length
      (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode) =
      nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star φ)) windows anchor decode request
        (fun i => match mode i with
          | .inl b => nativeSourcePublicTransform S κ L first second (fun j h => {choose j h with ideal := b}) i.val
          | .inr f => nativeSourceFamilyTransform S κ L first second choose i.val f) := by
  intro first second
  let n := windows.before.length
  let K (i : Fin n) := match mode i with
    | .inl b => cvqcPrivate5_preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b})
    | .inr f => cvqcPrivate5_markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f
  let R (i : Fin n) := match mode i with
    | .inl b => nativeSourcePublicTransform S κ L first second (fun j h => {choose j h with ideal := b}) i.val
    | .inr f => nativeSourceFamilyTransform S κ L first second choose i.val f
  let UK k j := cvqcPrivate5_unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let UR k j := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let initial : NativeSourcePairedHistory P.n 0 := Finsupp.single ([],(ψ,φ)) 1
  let KP (i : Fin n) := ((cvqcPrivate5_secondPairStep i.val (second i.val) (anchor i.val)).comp (K i)).comp
    (nativeAttemptWindow (UK i.val) (windows.before.get i).1)
  let RP (i : Fin n) := ((nativeRetainedSecondTransform i.val (second i.val) (anchor i.val)).comp (R i)).comp
    (nativeAttemptWindow (UR i.val) (windows.before.get i).1)
  have hInit : nativeSourcePairedDensity P.n 0 initial = Finsupp.single [] (Matrix.vecMulVec ψ (star φ)) := by
    simp only [nativeSourcePairedDensity,initial,Finsupp.linearCombination_single,one_smul]
  change nativeSourcePairedDensity P.n n
    (nativeAttemptWindow (UK n) windows.after (dependentChronologicalApply (NativeSourcePairedHistory P.n) initial n KP)) = _
  rw [cvqcPrivate5_unretainedPairWindow_density,nativeSourceOriginalWindows_apply]
  change nativeAttemptWindow (UR n) windows.after
      (nativeSourcePairedDensity P.n n (dependentChronologicalApply (NativeSourcePairedHistory P.n) initial n KP)) =
    nativeAttemptWindow (UR n) windows.after
      (dependentChronologicalApply (NativeSourcePublicState P.n) (Finsupp.single [] (Matrix.vecMulVec ψ (star φ))) n RP)
  apply congrArg (nativeAttemptWindow (UR n) windows.after)
  rw [← hInit]
  apply dependentChronologicalApply_map (nativeSourcePairedDensity P.n)
  intro i x
  simp only [KP,RP,LinearMap.comp_apply]
  let prior := nativeAttemptWindow (UK i.val) (windows.before.get i).1 x
  rw [cvqcPrivate5_secondPairStep_density (n := P.n) i.val (second i.val) (anchor i.val) (K i prior)]
  have hPrior : nativeSourcePairedDensity P.n i.val prior =
      nativeAttemptWindow (UR i.val) (windows.before.get i).1 (nativeSourcePairedDensity P.n i.val x) :=
    cvqcPrivate5_unretainedPairWindow_density i.val S κ L _ _ decode request _ x
  rw [← hPrior]
  congr 1
  cases hm : mode i with
  | inl b =>
    simp only [K,R,hm]
    exact cvqcPrivate5_preparationPairStep_density i.val S κ L first second (fun j h => {choose j h with ideal := b}) prior
  | inr f =>
    simp only [K,R,hm]
    exact cvqcPrivate5_markedPairStep_density i.val S κ L first second choose f prior

private theorem cvqcPrivate5_pairedStep_nonneg {n k l : ℕ} (f : cvqcPrivate5_PairedRecord n k → NativeSourcePairedHistory n l)
    (h : ∀ p r, 0 ≤ f p r) (x : NativeSourcePairedHistory n k) (hx : ∀ p, 0 ≤ x p) :
    ∀ p, 0 ≤ Finsupp.linearCombination ℝ f x p := by
  intro p
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hx r) (h r p)

private theorem cvqcPrivate5_pairedSingle_nonneg {n k : ℕ} (q p : cvqcPrivate5_PairedRecord n k) :
    0 ≤ Finsupp.single q (1 : ℝ) p := by
  rw [Finsupp.single_apply]
  split <;> norm_num

theorem nativeSourceMarkedPairWindows_nonneg (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) :
    ∀ p, 0 ≤ nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode p := by
  unfold nativeSourceMarkedPairWindows
  dsimp only
  let m := windows.before.length
  let before k j := cvqcPrivate5_unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  have hWindow (k : ℕ) (w : List ℕ) (x : NativeSourcePairedHistory P.n k) (hx : ∀ p, 0 ≤ x p) :
      ∀ p, 0 ≤ nativeAttemptWindow (before k) w x p := by
    simp only [nativeAttemptWindow_apply]
    induction w generalizing x with
    | nil => exact hx
    | cons j w ih =>
      simp only [List.foldl_cons]
      apply ih
      unfold before cvqcPrivate5_unretainedPairStep
      apply cvqcPrivate5_pairedStep_nonneg _ _ _ hx
      intro p r
      simp only [Finset.sum_apply']
      exact Finset.sum_nonneg fun _ _ => cvqcPrivate5_pairedSingle_nonneg _ _
  apply hWindow
  have hChron (n : ℕ) (K : ∀ i : Fin n, NativeSourcePairedHistory P.n i.val →ₗ[ℝ]
      NativeSourcePairedHistory P.n (i.val+1))
      (hK : ∀ i x, (∀ p, 0 ≤ x p) → ∀ p, 0 ≤ K i x p) :
      ∀ p, 0 ≤ dependentChronologicalApply (NativeSourcePairedHistory P.n) (Finsupp.single ([],(ψ,φ)) 1) n K p := by
    induction n with
    | zero => exact cvqcPrivate5_pairedSingle_nonneg _
    | succ n ih =>
      rw [dependentChronologicalApply_succ]
      exact hK (Fin.last n) _ (ih (fun i => K i.castSucc) (fun i => hK i.castSucc))
  apply hChron
  intro i x hx
  simp only [LinearMap.comp_apply]
  unfold cvqcPrivate5_secondPairStep
  apply cvqcPrivate5_pairedStep_nonneg
  · intro p r
    simp only [Finset.sum_apply']
    exact Finset.sum_nonneg fun _ _ => cvqcPrivate5_pairedSingle_nonneg _ _
  · have hPrior := hWindow i.val (windows.before.get i).1 x hx
    cases mode i with
    | inl b =>
      unfold cvqcPrivate5_preparationPairStep
      apply cvqcPrivate5_pairedStep_nonneg _ _ _ hPrior
      intro p r
      simp only [Finset.sum_apply']
      exact Finset.sum_nonneg fun _ _ => cvqcPrivate5_pairedSingle_nonneg _ _
    | inr f =>
      unfold cvqcPrivate5_markedPairStep
      apply cvqcPrivate5_pairedStep_nonneg _ _ _ hPrior
      intro p r
      simp only [Finset.sum_apply']
      exact Finset.sum_nonneg fun record _ => nativeSourceMarkedPairPacketPaths_nonneg i.val S κ L
        _ _ (choose i.val p.1) f p.1 record p.2.1 p.2.2 r

private abbrev cvqcPrivate5_SideRecord (n k : ℕ) := List NativeSourcePublicRecord × QState (nativeSourceWidth n k)

private def cvqcPrivate5_pairedSideRecord {n k : ℕ} (right : Bool) (p : cvqcPrivate5_PairedRecord n k) : cvqcPrivate5_SideRecord n k :=
  (p.1,if right then p.2.2 else p.2.1)

private def cvqcPrivate5_repeatSideRecord {n k : ℕ} (p : cvqcPrivate5_SideRecord n k) : cvqcPrivate5_PairedRecord n k := (p.1,(p.2,p.2))

private noncomputable def cvqcPrivate5_positiveSideStep {n k l : ℕ} (right : Bool)
    (T : NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n l) :
    NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n l :=
  Finsupp.linearCombination ℝ fun p =>
    nativeSourcePairedSide n l right (T (Finsupp.single (cvqcPrivate5_repeatSideRecord p) 1))

private theorem cvqcPrivate5_positiveSideStep_project {n k l : ℕ} (right : Bool)
    (T : NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n l)
    (h : ∀ p : cvqcPrivate5_PairedRecord n k,
      nativeSourcePairedSide n l right (T (Finsupp.single p 1)) =
        nativeSourcePairedSide n l right (T (Finsupp.single (cvqcPrivate5_repeatSideRecord (cvqcPrivate5_pairedSideRecord right p)) 1)))
    (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedSide n l right (T x) =
      cvqcPrivate5_positiveSideStep right T (nativeSourcePairedSide n k right x) := by
  have he : (nativeSourcePairedSide n l right).comp T =
      (cvqcPrivate5_positiveSideStep right T).comp (nativeSourcePairedSide n k right) := by
    apply Finsupp.lhom_ext
    rintro ⟨history,u,v⟩ weight
    rw [LinearMap.comp_apply,LinearMap.comp_apply,nativeSourcePairedSide_single]
    rw [cvqcPrivate5_positiveSideStep,Finsupp.linearCombination_single]
    change nativeSourcePairedSide n l right (T (Finsupp.single (history,(u,v)) weight)) =
      weight • nativeSourcePairedSide n l right
        (T (Finsupp.single (cvqcPrivate5_repeatSideRecord (cvqcPrivate5_pairedSideRecord right (history,(u,v)))) 1))
    rw [← Finsupp.smul_single_one, T.map_smul, (nativeSourcePairedSide n l right).map_smul, h]
  exact LinearMap.congr_fun he x

private theorem cvqcPrivate5_projectedCommonBranch {n k l : ℕ} (right : Bool)
    (history : List NativeSourcePublicRecord)
    (B : QState (nativeSourceWidth n k) → QState (nativeSourceWidth n l))
    (u v : QState (nativeSourceWidth n k)) :
    let q := if right then v else u
    nativeSourcePairedSide n l right (Finsupp.single (history,(B u,B v)) 1) =
      nativeSourcePairedSide n l right (Finsupp.single (history,(B q,B q)) 1) := by
  intro q
  simp only [nativeSourcePairedSide_single (n := n) (k := l)]
  cases right <;> simp only [Bool.false_eq_true,if_false,if_true,q]

private theorem cvqcPrivate5_projectedUnretainedPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (right : Bool)
    (x : NativeSourcePairedHistory n k) :
    let T := cvqcPrivate5_unretainedPairStep k S κ L first next decode request
    nativeSourcePairedSide n k right (T x) = cvqcPrivate5_positiveSideStep right T (nativeSourcePairedSide n k right x) := by
  intro T
  apply cvqcPrivate5_positiveSideStep_project
  intro p
  simp only [T,cvqcPrivate5_unretainedPairStep,Finsupp.linearCombination_single,one_smul,map_sum,cvqcPrivate5_repeatSideRecord,cvqcPrivate5_pairedSideRecord]
  apply Finset.sum_congr rfl
  intro r _
  exact cvqcPrivate5_projectedCommonBranch (n := n) (k := k) (l := k) right _
    (fun u => (nativeUnretainedAttempt S κ L first next (request p.1)).op r *ᵥ u) p.2.1 p.2.2

private theorem cvqcPrivate5_projectedPreparationPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (x : NativeSourcePairedHistory n k) :
    let T := cvqcPrivate5_preparationPairStep k S κ L first next choose
    nativeSourcePairedSide n (k+1) right (T x) = cvqcPrivate5_positiveSideStep right T (nativeSourcePairedSide n k right x) := by
  intro T
  apply cvqcPrivate5_positiveSideStep_project
  intro p
  simp only [T,cvqcPrivate5_preparationPairStep,Finsupp.linearCombination_single,one_smul,map_sum,cvqcPrivate5_repeatSideRecord,cvqcPrivate5_pairedSideRecord]
  apply Finset.sum_congr rfl
  intro r _
  exact cvqcPrivate5_projectedCommonBranch (n := n) (k := k) (l := k+1) right _
    (fun u => (nativeCompleteSourceCall S κ L first next (choose p.1)).op r *ᵥ u) p.2.1 p.2.2

private theorem cvqcPrivate5_projectedSecondPairStep {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (right : Bool) (x : NativeSourcePairedHistory n (k+1)) :
    let T := cvqcPrivate5_secondPairStep k next anchor
    nativeSourcePairedSide n (k+1) right (T x) = cvqcPrivate5_positiveSideStep right T (nativeSourcePairedSide n (k+1) right x) := by
  intro T
  apply cvqcPrivate5_positiveSideStep_project
  intro p
  simp only [T,cvqcPrivate5_secondPairStep,Finsupp.linearCombination_single,one_smul,map_sum,cvqcPrivate5_repeatSideRecord,cvqcPrivate5_pairedSideRecord]
  apply Finset.sum_congr rfl
  intro r _
  exact cvqcPrivate5_projectedCommonBranch (n := n) (k := k+1) (l := k+1) right _
    (fun u => (nativeMarkedSecondLinear next anchor [] r).toMatrix' *ᵥ u) p.2.1 p.2.2

private theorem cvqcPrivate5_projectedMarkedPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (x : NativeSourcePairedHistory n k) :
    let T := cvqcPrivate5_markedPairStep k S κ L first next choose f
    nativeSourcePairedSide n (k+1) right (T x) = cvqcPrivate5_positiveSideStep right T (nativeSourcePairedSide n k right x) := by
  intro T
  apply cvqcPrivate5_positiveSideStep_project
  intro p
  simp only [T,cvqcPrivate5_markedPairStep,Finsupp.linearCombination_single,one_smul,map_sum,cvqcPrivate5_repeatSideRecord,cvqcPrivate5_pairedSideRecord]
  apply Finset.sum_congr rfl
  intro r _
  let u := if right then p.2.2 else p.2.1
  have hInput : (if right then p.2.2 else p.2.1) = (if right then u else u) := by
    simp only [ite_self,u]
  exact nativeSourceMarkedPairPacketPaths_side_congr k S κ L first next (choose p.1) f p.1 r
    p.2.1 p.2.2 u u right hInput

/-- The complete positive marked side through the original test,
preparation, and raw reply chronology. Each step consumes only the
positive side already carried from the preceding attempt. -/
noncomputable def nativeSourceMarkedSideWindows (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily)
    (right : Bool) : NativeSourceKetHistory P.n windows.before.length :=
  let n := windows.before.length
  let first := nativeOriginalRetainedStep P windows false
  let second := nativeOriginalRetainedStep P windows true
  let U k j := cvqcPrivate5_positiveSideStep right (cvqcPrivate5_unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j))
  let K (i : Fin n) := match mode i with
    | .inl b => cvqcPrivate5_positiveSideStep right (cvqcPrivate5_preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b}))
    | .inr f => cvqcPrivate5_positiveSideStep right (cvqcPrivate5_markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f)
  let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  nativeAttemptWindow (U n) windows.after
    (dependentChronologicalApply (NativeSourceKetHistory P.n) initial n fun i =>
      ((cvqcPrivate5_positiveSideStep right (cvqcPrivate5_secondPairStep i.val (second i.val) (anchor i.val))).comp (K i)).comp
        (nativeAttemptWindow (U i.val) (windows.before.get i).1))

theorem nativeSourceMarkedPairWindows_ensemble (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) :
    nativeSourcePairedSide P.n windows.before.length right
      (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode) =
      nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose (if right then φ else ψ) mode right := by
  let n := windows.before.length
  let first := nativeOriginalRetainedStep P windows false
  let second := nativeOriginalRetainedStep P windows true
  let U k j := cvqcPrivate5_unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let V k j := cvqcPrivate5_positiveSideStep right (U k j)
  let K (i : Fin n) := match mode i with
    | .inl b => cvqcPrivate5_preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b})
    | .inr f => cvqcPrivate5_markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f
  let M (i : Fin n) := match mode i with
    | .inl b => cvqcPrivate5_positiveSideStep right (cvqcPrivate5_preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b}))
    | .inr f => cvqcPrivate5_positiveSideStep right (cvqcPrivate5_markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f)
  let G (i : Fin n) := ((cvqcPrivate5_secondPairStep i.val (second i.val) (anchor i.val)).comp (K i)).comp
    (nativeAttemptWindow (U i.val) (windows.before.get i).1)
  let H (i : Fin n) := ((cvqcPrivate5_positiveSideStep right (cvqcPrivate5_secondPairStep i.val (second i.val) (anchor i.val))).comp (M i)).comp
    (nativeAttemptWindow (V i.val) (windows.before.get i).1)
  have hWindow (k : ℕ) (window : List ℕ) (x : NativeSourcePairedHistory P.n k) :
      nativeSourcePairedSide P.n k right (nativeAttemptWindow (U k) window x) =
        nativeAttemptWindow (V k) window (nativeSourcePairedSide P.n k right x) := by
    simp only [nativeAttemptWindow_apply]
    induction window generalizing x with
    | nil => rfl
    | cons j tail ih =>
      simp only [List.foldl_cons,ih]
      have h : nativeSourcePairedSide P.n k right ((U k j) x) =
          (V k j) (nativeSourcePairedSide P.n k right x) :=
        cvqcPrivate5_projectedUnretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
          (nativeOriginalSourceStep P k j true) decode (request j) right x
      rw [h]
  let start : NativeSourcePairedHistory P.n 0 := Finsupp.single ([],(ψ,φ)) 1
  let stop : NativeSourceKetHistory P.n 0 := Finsupp.single ([],if right then φ else ψ) 1
  change nativeSourcePairedSide P.n n right
    (nativeAttemptWindow (U n) windows.after (dependentChronologicalApply (NativeSourcePairedHistory P.n) start n G)) =
    nativeAttemptWindow (V n) windows.after (dependentChronologicalApply (NativeSourceKetHistory P.n) stop n H)
  rw [hWindow]
  apply congrArg (nativeAttemptWindow (V n) windows.after)
  rw [← show nativeSourcePairedSide P.n 0 right start = stop from
    nativeSourcePairedSide_single (n := P.n) (k := 0) right [] ψ φ 1]
  apply dependentChronologicalApply_map (fun k => nativeSourcePairedSide P.n k right)
  intro i x
  simp only [G,H,LinearMap.comp_apply]
  let previous := nativeAttemptWindow (U i.val) (windows.before.get i).1 x
  rw [cvqcPrivate5_projectedSecondPairStep i.val (second i.val) (anchor i.val) right (K i previous),← hWindow]
  apply congrArg (cvqcPrivate5_positiveSideStep right (cvqcPrivate5_secondPairStep i.val (second i.val) (anchor i.val)))
  cases hm : mode i with
  | inl b =>
    simp only [K,M,hm]
    exact cvqcPrivate5_projectedPreparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun history => {choose i.val history with ideal := b}) right previous
  | inr f =>
    simp only [K,M,hm]
    exact cvqcPrivate5_projectedMarkedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f right previous

/-- A test or surplus original attempt acts at the current native chart
and retains the literal original private request and both raw replies. -/
noncomputable def nativeSourceMarkedSideOrdinary (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (right : Bool)
    (k i : ℕ) : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n k :=
  cvqcPrivate5_positiveSideStep right (cvqcPrivate5_unretainedPairStep k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i))

/-- A retained attempt uses its original first and second prover
clocks, with the one ideal, real or marked operation selected at its
current retained position. -/
noncomputable def nativeSourceMarkedSideRetained (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (right : Bool)
    (k i : ℕ) (mode : Bool ⊕ SourceDefectFamily) : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) :=
  let first := nativeOriginalSourceStep P k i false
  let second := nativeOriginalSourceStep P k i true
  let kept := match mode with
    | .inl b => cvqcPrivate5_preparationPairStep k S κ L first second (fun h => {choose k h with ideal := b})
    | .inr f => cvqcPrivate5_markedPairStep k S κ L first second (choose k) f
  (cvqcPrivate5_positiveSideStep right (cvqcPrivate5_secondPairStep k second (anchor k))).comp (cvqcPrivate5_positiveSideStep right kept)

/-- A definite positive side sees the unchanged original unretained
response on its live workspace and full classical record. -/
theorem nativeSourceMarkedSideOrdinary_eq_ket (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (right : Bool)
    (k i : ℕ) :
    nativeSourceMarkedSideOrdinary P S κ L decode request right k i =
      nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true) decode (request i) := by
  apply Finsupp.lhom_ext
  rintro ⟨history,ψ⟩ weight
  simp only [nativeSourceMarkedSideOrdinary,cvqcPrivate5_positiveSideStep,cvqcPrivate5_unretainedPairStep,nativeUnretainedKetStep,
    cvqcPrivate5_repeatSideRecord,Finsupp.linearCombination_single,map_sum,one_smul,
    nativeSourcePairedSide_single (n := P.n) (k := k),ite_self,nativeUnretainedAttempt_mulVec]

/-- The exact positive selected side's second response, on the full
original retained physical space. -/
noncomputable def nativeSourceMarkedSideSecond {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (right : Bool) : NativeSourceKetHistory n (k+1) →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  cvqcPrivate5_positiveSideStep right (cvqcPrivate5_secondPairStep k next anchor)

theorem nativeSourceMarkedSideSecond_density {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (right : Bool) (x : NativeSourceKetHistory n (k+1)) :
    nativeSourceKetDensity n (k+1) (nativeSourceMarkedSideSecond k next anchor right x) =
      nativeRetainedSecondTransform k next anchor (nativeSourceKetDensity n (k+1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p weight =>
    obtain ⟨history,ψ⟩ := p
    simp only [nativeSourceMarkedSideSecond,cvqcPrivate5_positiveSideStep,cvqcPrivate5_secondPairStep,cvqcPrivate5_repeatSideRecord,Finsupp.linearCombination_single,
      nativeSourceKetDensity,map_sum,map_smul,one_smul,nativeSourcePairedSide_single (n := n) (k := k+1),ite_self]
    apply congrArg (weight • ·)
    rw [nativeRetainedSecondTransform,Finsupp.lsum_single]
    simp only [nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec]

/-- At an unmarked retained call either physical alternative is
followed by the same original reserved second response. -/
theorem nativeSourceMarkedSideRetained_unmarked_eq_ket (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right b : Bool) (k i : ℕ) :
    let first := nativeOriginalSourceStep P k i false
    let second := nativeOriginalSourceStep P k i true
    nativeSourceMarkedSideRetained P S κ L anchor choose right k i (.inl b) =
      (nativeSourceMarkedSideSecond k second (anchor k) right).comp
        (nativeSourcePreparationKetStep k S κ L first second (fun h => {choose k h with ideal := b})) := by
  intro first second
  change (cvqcPrivate5_positiveSideStep right (cvqcPrivate5_secondPairStep k second (anchor k))).comp
    (cvqcPrivate5_positiveSideStep right (cvqcPrivate5_preparationPairStep k S κ L first second (fun h => {choose k h with ideal := b}))) = _
  apply congrArg (fun T => (nativeSourceMarkedSideSecond k second (anchor k) right).comp T)
  apply Finsupp.lhom_ext
  rintro ⟨history,ψ⟩ weight
  simp only [cvqcPrivate5_positiveSideStep,cvqcPrivate5_preparationPairStep,nativeSourcePreparationKetStep,cvqcPrivate5_repeatSideRecord,
    Finsupp.linearCombination_single,map_sum,one_smul,
    nativeSourcePairedSide_single (n := P.n) (k := k+1),ite_self]

private theorem cvqcPrivate5_positiveSideMarked_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let c := choose history
    cvqcPrivate5_positiveSideStep right (cvqcPrivate5_markedPairStep k S κ L first next choose f) (Finsupp.single (history,ψ) 1) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference,
        nativeSourcePairedSide n (k+1) right (nativeSourceMarkedPairPacketPaths k S κ L first next c f history r ψ ψ) := by
  intro c
  simp only [cvqcPrivate5_positiveSideStep,cvqcPrivate5_markedPairStep,Finsupp.linearCombination_single,cvqcPrivate5_repeatSideRecord,map_sum,one_smul,c]

/-- The positive side of the original marked first response retains
each complete native raw packet before the reserved second read. -/
noncomputable def nativeSourceMarkedSideFirst {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) : NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  cvqcPrivate5_positiveSideStep right (cvqcPrivate5_markedPairStep k S κ L first next choose f)

theorem nativeSourceMarkedSideFirst_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let c := choose history
    nativeSourceMarkedSideFirst k S κ L first next choose f right (Finsupp.single (history,ψ) 1) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference,
        nativeSourcePairedSide n (k+1) right (nativeSourceMarkedPairPacketPaths k S κ L first next c f history r ψ ψ) :=
  cvqcPrivate5_positiveSideMarked_single k S κ L first next choose f right history ψ

theorem nativeSourceMarkedSideRetained_eq_marked (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (k i : ℕ) (f : SourceDefectFamily) :
    let first := nativeOriginalSourceStep P k i false
    let second := nativeOriginalSourceStep P k i true
    nativeSourceMarkedSideRetained P S κ L anchor choose right k i (.inr f) =
      (nativeSourceMarkedSideSecond k second (anchor k) right).comp
        (nativeSourceMarkedSideFirst k S κ L first second (choose k) f right) := rfl

/-- A marked positive side retains the exact public packet and every
compatible native refinement before the original reserved readout. -/
theorem nativeSourceMarkedSideRetained_marked_single (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (k i : ℕ) (f : SourceDefectFamily) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n k)) :
    nativeSourceMarkedSideRetained P S κ L anchor choose right k i (.inr f) (Finsupp.single (history,ψ) 1) =
      nativeSourceMarkedSideSecond k (nativeOriginalSourceStep P k i true) (anchor k) right
        (∑ r ∈ nativeSourceQuestionSupport S κ L (nativeOriginalSourceStep P k i false) (choose k history).reference,
          nativeSourcePairedSide P.n (k+1) right (nativeSourceMarkedPairPacketPaths k S κ L
            (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true) (choose k history) f history r ψ ψ)) := by
  simp only [nativeSourceMarkedSideRetained,LinearMap.comp_apply,nativeSourceMarkedSideSecond,
    cvqcPrivate5_positiveSideMarked_single (n := P.n)]

/-- Replay one side according to the actual chronological attempt list.
Skipped source attempts and the original retained reply clocks survive
the passage from windows to a single forward schedule. -/
theorem nativeSourceMarkedSideWindows_tagged (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) :
    let K := windows.before.length
    let U := nativeSourceMarkedSideOrdinary P S κ L decode request right
    let R (k i : ℕ) := nativeSourceMarkedSideRetained P S κ L anchor choose right k i
      (if h : k < K then mode ⟨k,h⟩ else .inl false)
    let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
    windows.tagged.foldl (dependentSourceTaggedStep U R) ⟨0,initial⟩ =
      (⟨K,nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ mode right⟩ :
        Σ k, NativeSourceKetHistory P.n k) := by
  intro K U R initial
  rw [dependentSourceKeepWindows_eq_tagged]
  have hAt (j : Fin K) :
      let first := nativeOriginalRetainedStep P windows false j.val
      let second := nativeOriginalRetainedStep P windows true j.val
      let kept := match mode j with
        | .inl b => cvqcPrivate5_positiveSideStep right (cvqcPrivate5_preparationPairStep j.val S κ L first second
          (fun h => {choose j.val h with ideal := b}))
        | .inr f => cvqcPrivate5_positiveSideStep right (cvqcPrivate5_markedPairStep j.val S κ L first second (choose j.val) f)
      R j.val (windows.before.get j).2 =
        (cvqcPrivate5_positiveSideStep right (cvqcPrivate5_secondPairStep j.val second (anchor j.val))).comp kept := by
    intro first second kept
    have hIndex : (windows.before[j.val]?).getD ([],0) = windows.before.get j := by
      rw [List.getElem?_eq_getElem j.isLt,Option.getD_some]
      rfl
    simp only [R,nativeSourceMarkedSideRetained,dif_pos j.isLt,kept,first,second,nativeOriginalRetainedStep,hIndex]
    cases mode j <;> rfl
  simp only [hAt]
  rfl

private def cvqcPrivate5_pairedLength {n k : ℕ} (m : ℕ) (x : NativeSourcePairedHistory n k) : Prop :=
  ∀ p : cvqcPrivate5_PairedRecord n k, p.1.length ≠ m → x p = 0

private theorem cvqcPrivate5_pairedLength_single {n k : ℕ} (p : cvqcPrivate5_PairedRecord n k) (v : ℝ) :
    cvqcPrivate5_pairedLength p.1.length (Finsupp.single p v : NativeSourcePairedHistory n k) := by
  intro q hq
  rw [Finsupp.single_eq_of_ne]
  exact fun he => hq (congrArg (fun t => t.1.length) he)

private theorem cvqcPrivate5_pairedLength_step {n k l : ℕ} (f : cvqcPrivate5_PairedRecord n k → NativeSourcePairedHistory n l)
    (inc : ℕ) (h : ∀ p, cvqcPrivate5_pairedLength (p.1.length+inc) (f p)) {m : ℕ}
    {x : NativeSourcePairedHistory n k} (hx : cvqcPrivate5_pairedLength m x) :
    cvqcPrivate5_pairedLength (m+inc) (Finsupp.linearCombination ℝ f x) := by
  intro q hq
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases he : p.1.length = m
  · rw [h p q (he.symm ▸ hq),mul_zero]
  · rw [hx p he,zero_mul]

private theorem cvqcPrivate5_pairedLength_unretained {n k m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest)
    (x : NativeSourcePairedHistory n k) (hx : cvqcPrivate5_pairedLength m x) :
    cvqcPrivate5_pairedLength (m+1) (cvqcPrivate5_unretainedPairStep k S κ L first next decode request x) := by
  unfold cvqcPrivate5_unretainedPairStep
  refine cvqcPrivate5_pairedLength_step _ 1 (fun p q hq => ?_) hx
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro r _
  exact cvqcPrivate5_pairedLength_single _ 1 q (by simpa only [List.length_append,List.length_singleton] using hq)

private theorem cvqcPrivate5_pairedLength_preparation {n k m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (x : NativeSourcePairedHistory n k) (hx : cvqcPrivate5_pairedLength m x) :
    cvqcPrivate5_pairedLength (m+1) (cvqcPrivate5_preparationPairStep k S κ L first next choose x) := by
  unfold cvqcPrivate5_preparationPairStep
  refine cvqcPrivate5_pairedLength_step _ 1 (fun p q hq => ?_) hx
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro r _
  exact cvqcPrivate5_pairedLength_single _ 1 q (by simpa only [List.length_append,List.length_singleton] using hq)

private theorem cvqcPrivate5_pairedLength_marked {n k m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (x : NativeSourcePairedHistory n k) (hx : cvqcPrivate5_pairedLength m x) :
    cvqcPrivate5_pairedLength (m+1) (cvqcPrivate5_markedPairStep k S κ L first next choose f x) := by
  unfold cvqcPrivate5_markedPairStep
  refine cvqcPrivate5_pairedLength_step _ 1 (fun p q hq => ?_) hx
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro r _
  exact nativeSourceMarkedPairPacketPaths_off_record k S κ L first next (choose p.1) f p.1 r p.2.1 p.2.2 q
    (fun he => hq (by simpa only [List.length_append,List.length_singleton] using congrArg List.length he))

private theorem cvqcPrivate5_recordRetainedSecond_length (h : List NativeSourcePublicRecord) (raw : Str) :
    (recordRetainedSecond h raw).length = h.length := by
  unfold recordRetainedSecond
  cases he : h.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp he]
  | some r =>
    have hp : 0 < h.length := by
      apply List.length_pos_iff.mpr
      intro hz
      rw [hz] at he
      cases he
    simp only [List.length_append,List.length_dropLast,List.length_singleton]
    omega

private theorem cvqcPrivate5_pairedLength_second {n k m : ℕ} (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (x : NativeSourcePairedHistory n (k+1)) (hx : cvqcPrivate5_pairedLength m x) :
    cvqcPrivate5_pairedLength m (cvqcPrivate5_secondPairStep k next anchor x) := by
  unfold cvqcPrivate5_secondPairStep
  refine cvqcPrivate5_pairedLength_step _ 0 (fun p q hq => ?_) hx
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro r _
  exact cvqcPrivate5_pairedLength_single _ 1 q (by simpa only [cvqcPrivate5_recordRetainedSecond_length,Nat.add_zero] using hq)

private theorem cvqcPrivate5_pairedLength_attemptWindow {n k : ℕ} (U : ℕ → NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n k)
    (hU : ∀ i m x, cvqcPrivate5_pairedLength m x → cvqcPrivate5_pairedLength (m+1) (U i x)) (w : List ℕ)
    (m : ℕ) (x : NativeSourcePairedHistory n k) (hx : cvqcPrivate5_pairedLength m x) :
    cvqcPrivate5_pairedLength (m+w.length) (nativeAttemptWindow U w x) := by
  rw [nativeAttemptWindow_apply]
  induction w generalizing m x with
  | nil => exact hx
  | cons i tail ih =>
    rw [List.foldl_cons,List.length_cons,show m+(tail.length+1) = (m+1)+tail.length by omega]
    exact ih (m+1) (U i x) (hU i m x hx)

private theorem cvqcPrivate5_pairedLength_chronological {n : ℕ} (windows : RSPKeepWindows)
    (X : NativeSourcePairedHistory n 0) (hX : cvqcPrivate5_pairedLength 0 X)
    (step : ∀ i : Fin windows.before.length, NativeSourcePairedHistory n i.val →ₗ[ℝ] NativeSourcePairedHistory n (i.val+1))
    (hStep : ∀ (i : Fin windows.before.length) (m : ℕ) (x : NativeSourcePairedHistory n i.val), cvqcPrivate5_pairedLength m x →
      cvqcPrivate5_pairedLength ((m+(windows.before.get i).1.length)+1) (step i x)) :
    let N := windows.before.length
    let clock (k : ℕ) := ((windows.before.take k).flatMap (fun w => w.1++[w.2])).length
    cvqcPrivate5_pairedLength (clock N) (dependentChronologicalApply (NativeSourcePairedHistory n) X N step) := by
  intro N clock
  let pathPrefix (k : ℕ) (hk : k ≤ N) := dependentChronologicalApply (NativeSourcePairedHistory n) X k
    (fun i => step (Fin.castLE hk i))
  have hPrefix (k : ℕ) (hk : k ≤ N) : cvqcPrivate5_pairedLength (clock k) (pathPrefix k hk) := by
    induction k with
    | zero => exact hX
    | succ k ih =>
      let i : Fin N := ⟨k,hk⟩
      have hClock : clock (k+1) = (clock k + (windows.before.get i).1.length)+1 := by
        unfold clock
        rw [List.take_succ_eq_append_getElem i.isLt,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.length_append,List.length_append,List.length_singleton,Nat.add_assoc]
        rfl
      have he : pathPrefix (k+1) hk = step i (pathPrefix k (Nat.le_of_succ_le hk)) :=
        dependentChronologicalApply_succ (NativeSourcePairedHistory n) X k (fun j => step (Fin.castLE hk j))
      rw [he,hClock]
      exact hStep i (clock k) (pathPrefix k (Nat.le_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))
  have he : pathPrefix N le_rfl = dependentChronologicalApply (NativeSourcePairedHistory n) X N step := by
    apply congrArg (dependentChronologicalApply (NativeSourcePairedHistory n) X N)
    funext i
    rfl
  exact he ▸ hPrefix N le_rfl

/-- Every surviving original paired record includes one report for
each attempt, including those after the last retained preparation. -/
theorem nativeSourceMarkedPairWindows_off_length (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily)
    (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth P.n windows.before.length) ×
      QState (nativeSourceWidth P.n windows.before.length)))
    (hp : p.1.length ≠ windows.flatten.length) :
    nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode p = 0 := by
  let N := windows.before.length
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let U k j := cvqcPrivate5_unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let R (i : Fin N) := match mode i with
    | .inl b => cvqcPrivate5_preparationPairStep i.val S κ L (first i.val) (next i.val)
      (fun h => {choose i.val h with ideal := b})
    | .inr f => cvqcPrivate5_markedPairStep i.val S κ L (first i.val) (next i.val) (choose i.val) f
  let X : NativeSourcePairedHistory P.n 0 := Finsupp.single ([],(ψ,φ)) 1
  let step (i : Fin N) := ((cvqcPrivate5_secondPairStep i.val (next i.val) (anchor i.val)).comp (R i)).comp
    (nativeAttemptWindow (U i.val) (windows.before.get i).1)
  have hU (k i m : ℕ) (x : NativeSourcePairedHistory P.n k) (hx : cvqcPrivate5_pairedLength m x) :
      cvqcPrivate5_pairedLength (m+1) (U k i x) :=
    cvqcPrivate5_pairedLength_unretained S κ L (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true)
      decode (request i) x hx
  have hR (i : Fin N) (m : ℕ) (x : NativeSourcePairedHistory P.n i.val) (hx : cvqcPrivate5_pairedLength m x) :
      cvqcPrivate5_pairedLength (m+1) (R i x) := by
    unfold R
    split
    · exact cvqcPrivate5_pairedLength_preparation S κ L _ _ _ x hx
    · exact cvqcPrivate5_pairedLength_marked S κ L _ _ _ _ x hx
  have hStep (i : Fin N) (m : ℕ) (x : NativeSourcePairedHistory P.n i.val) (hx : cvqcPrivate5_pairedLength m x) :
      cvqcPrivate5_pairedLength ((m+(windows.before.get i).1.length)+1) (step i x) := by
    let skipped := nativeAttemptWindow (U i.val) (windows.before.get i).1 x
    have hSkipped : cvqcPrivate5_pairedLength (m+(windows.before.get i).1.length) skipped :=
      cvqcPrivate5_pairedLength_attemptWindow (U i.val) (hU i.val) (windows.before.get i).1 m x hx
    have hKeep : cvqcPrivate5_pairedLength (m+(windows.before.get i).1.length+1) (R i skipped) := hR i _ _ hSkipped
    exact cvqcPrivate5_pairedLength_second (next i.val) (anchor i.val) (R i skipped) hKeep
  let clock (k : ℕ) := ((windows.before.take k).flatMap (fun w => w.1++[w.2])).length
  have hX : cvqcPrivate5_pairedLength 0 X := cvqcPrivate5_pairedLength_single (n := P.n) (k := 0) ([],(ψ,φ)) 1
  let Y := dependentChronologicalApply (NativeSourcePairedHistory P.n) X N step
  have hY : cvqcPrivate5_pairedLength (clock N) Y := cvqcPrivate5_pairedLength_chronological windows X hX step hStep
  have hClock : windows.flatten.length = clock N + windows.after.length := by
    simp only [clock,N,List.take_length,RSPKeepWindows.flatten,List.length_append]
  have hs := cvqcPrivate5_pairedLength_attemptWindow (U N) (hU N) windows.after (clock N) Y hY
  rw [← hClock] at hs
  exact hs p hp

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFixedAttemptCircuit


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped Classical

/-- Apply the literal response to a packet fixed by independent advice,
copying every raw reported bit onto its protected original row. -/
def nativeSourceFixedReply {n tape : ℕ} (s : RoundStep n) (message : Str) (dst : Fin s.outW.length ↪ Fin tape) :
    Layered (n+tape) :=
  Steane.embedCircuit (coreWire n tape) (s.nativeResponse message) ++
    NativeWireGather.circuit (reportIntoTapeLayout s.outW dst)

theorem nativeSourceFixedReply_run {n tape : ℕ} (s : RoundStep n) (message : Str) (dst : Fin s.outW.length ↪ Fin tape)
    (a : Qubits tape) (hDst : ∀ j, a (dst j) = false) (ψ : QState n) :
    runLayered (nativeSourceFixedReply s message dst) (withPacket ψ a) =
      ∑ raw : Qubits s.outW.length, withPacket (response (some s) message ψ raw) (Steane.replaceBits dst a raw) := by
  rw [nativeSourceFixedReply, show ∀ (U W : Layered (n+tape)) (φ : QState (n+tape)),
    runLayered (U++W) φ = runLayered W (runLayered U φ) from fun _ _ _ => List.foldl_append ..,withPacket_embed,s.nativeResponse_run]
  funext x
  rw [reportIntoTape_fiber s.outW dst _ a hDst x,Finset.sum_apply]
  let raw : Qubits s.outW.length := (x ∘ packetWire n tape) ∘ dst
  rw [Finset.sum_eq_single raw]
  · rw [s.responseMatrix_mulVec]
    rfl
  · intro r _ hr
    have hNe : x ∘ packetWire n tape ≠ Steane.replaceBits dst a r := by
      intro he
      apply hr
      funext j
      exact ((congrFun he (dst j)).trans (Steane.replaceBits_inside dst a r j)).symm
    simp only [withPacket,if_neg hNe]
  · simp

theorem nativeSourceFixedReply_valid {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) : ∀ l ∈ nativeSourceFixedReply s message dst, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (s.nativeResponse_layerOk message) l h
  · exact NativeWireGather.circuit_valid _ l h

theorem nativeSourceFixedReply_size {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) : numInstr (nativeSourceFixedReply s message dst) ≤ n+numInstr s.circ+s.outW.length := by
  have hApp (U W : Layered (n+tape)) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
  rw [nativeSourceFixedReply,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (s.nativeResponse_numInstr_le message) (reportIntoTape_cost s.outW dst)

/-- A previously written tape bit remains a control for the whole
response, provided it is outside the new raw reply destinations. -/
theorem nativeSourceFixedReply_preserves_tape {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) (p : Fin tape) (hp : p ∉ Set.range dst) :
    ∀ l ∈ nativeSourceFixedReply s message dst, ∀ g ∈ l, historyMixingWire g ≠ some (packetWire n tape p) := by
  intro l hl g hg hMix
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨j,hj⟩ := embeddedSuffix_mixing_mem _ _ l h g hg _ hMix
    have hEq := congrArg Fin.val hj
    change j.val = n+p.val at hEq
    omega
  · let A := reportIntoTapeLayout s.outW dst
    change l ∈ NativeWireGather.circuit A at h
    rw [NativeWireGather.circuit_eq_templates] at h
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    have hC : l ∈ [[Instr.cnot (A.input (s.outW.get j)) (A.output j) (A.disjoint _ _)]] := by
      simpa only [A,reportIntoTapeLayout,NativeWireGather.copyTemplate_embed] using h
    obtain rfl := List.mem_singleton.mp hC
    obtain rfl := List.mem_singleton.mp hg
    have he : packetWire n tape (dst j) = packetWire n tape p := Option.some.inj hMix
    exact hp ⟨j,(packetWire n tape).injective he⟩

/-- At an intervening test or surplus source attempt both original
responses run at their original offsets. Their raw results remain
distinct and all previous records stay on the same tape. -/
def nativeSourceFixedAttempt {S : QFHEScheme} {κ L bits tape : ℕ} (P : Prover) (k i : ℕ)
    (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (firstRaw : Fin (nativeOriginalSourceStep P k i false).outW.length ↪ Fin tape)
    (secondRaw : Fin (nativeOriginalSourceStep P k i true).outW.length ↪ Fin tape) :
    Layered (nativeSourceWidth P.n k+tape) :=
  nativeSourceFixedReply (nativeOriginalSourceStep P k i false) (rspAttemptFirstPacket request coins) firstRaw ++
    nativeSourceFixedReply (nativeOriginalSourceStep P k i true) request.secondMessage secondRaw

/-- Each fixed pair of raw outcomes is the original unnormalized
quantum projection. The only summation in the circuit is over the
measured replies, since the independent key and encryption seeds
for this unretained call are fixed outside the comparison. -/
theorem nativeSourceFixedAttempt_run {S : QFHEScheme} {κ L bits tape : ℕ} (P : Prover) (k i : ℕ)
    (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (firstRaw : Fin (nativeOriginalSourceStep P k i false).outW.length ↪ Fin tape)
    (secondRaw : Fin (nativeOriginalSourceStep P k i true).outW.length ↪ Fin tape)
    (a : Qubits tape) (hFirst : ∀ j, a (firstRaw j) = false) (hSecond : ∀ j, a (secondRaw j) = false)
    (hDisjoint : ∀ j, secondRaw j ∉ Set.range firstRaw) (ψ : QState (nativeSourceWidth P.n k)) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let message := rspAttemptFirstPacket request coins
    runLayered (nativeSourceFixedAttempt P k i request coins firstRaw secondRaw) (withPacket ψ a) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let φ := response (some next) request.secondMessage (response (some first) message ψ u) v
        withPacket φ (Steane.replaceBits secondRaw (Steane.replaceBits firstRaw a u) v) := by
  intro first next message
  let F := nativeSourceFixedReply first message firstRaw
  let B := nativeSourceFixedReply next request.secondMessage secondRaw
  change runLayered (F++B) (withPacket ψ a) = _
  rw [show runLayered (F++B) (withPacket ψ a) = runLayered B (runLayered F (withPacket ψ a)) from List.foldl_append ..]
  rw [show runLayered F (withPacket ψ a) = ∑ u : Qubits first.outW.length,
    withPacket (response (some first) message ψ u) (Steane.replaceBits firstRaw a u) from
    nativeSourceFixedReply_run first message firstRaw a hFirst ψ]
  rw [← nativeCircuitLinear_apply, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [nativeCircuitLinear_apply]
  exact nativeSourceFixedReply_run next request.secondMessage secondRaw _
    (fun j => (Steane.replaceBits_outside firstRaw a u (secondRaw j) (hDisjoint j)).trans (hSecond j)) _

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedPairMass


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix MatrixOrder ComplexOrder

private noncomputable def cvqcPrivate7_observedPair {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (h : List NativeSourcePublicRecord) (u v : QState (nativeSourceWidth n k)) : ℂ :=
  (effect h * referenceMarginal (nativeSourceLiveCore n k) (Matrix.vecMulVec u (star v))).trace

private theorem cvqcPrivate7_observedPair_cross_le {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ h, (effect h).PosSemidef)
    (h : List NativeSourcePublicRecord) (u v : QState (nativeSourceWidth n k)) :
    let E := cvqcPrivate7_observedPair (k := k) effect h
    0 ≤ (E u u).re ∧ 0 ≤ (E v v).re ∧
      |(E u v).re| ≤ Real.sqrt ((E u u).re) * Real.sqrt ((E v v).re) := by
  let e := nativeSourceLiveCore n k
  let chart := wireSubsetBasisEquiv e
  let Spect := {i : Fin (nativeSourceWidth n k) // i ∉ Set.range e} → Bool
  let F (w : QState (nativeSourceWidth n k)) : Matrix (Qubits n) Spect ℂ :=
    Matrix.of fun a s => w (chart.symm (a,s))
  have hRef (a b : QState (nativeSourceWidth n k)) :
      referenceMarginal e (Matrix.vecMulVec a (star b)) =
        F a * (1 : Matrix Spect Spect ℂ) * (F b)ᴴ := by
    rw [Matrix.mul_one]
    ext x y
    simp only [referenceMarginal,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply,F,chart]
    rfl
  simp only [cvqcPrivate7_observedPair]
  rw [hRef u u,hRef v v,hRef u v]
  have hOne : (1 : Matrix Spect Spect ℂ).PosSemidef := Matrix.PosSemidef.one
  exact ⟨physicalCrossTerm_self_nonneg (effect h) _ (hEffect h) hOne (F u),
    physicalCrossTerm_self_nonneg (effect h) _ (hEffect h) hOne (F v),
    (Complex.abs_re_le_norm _).trans (physicalCrossTerm_norm_le (effect h) _ (hEffect h) hOne (F u) (F v))⟩

/-- The original terminal test on one positive side of the paired
execution. The other side has no effect on this marginal mass. -/
noncomputable def nativeSourcePairedSideMass {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (x : NativeSourcePairedHistory n k) (right : Bool) : ℝ :=
  x.sum fun p weight =>
    let u := if right then p.2.2 else p.2.1
    weight * (cvqcPrivate7_observedPair (k := k) effect p.1 u u).re

/-- The positive side mass is the ordinary native continuation on the
one retained state per branch after forgetting the other state. -/
theorem nativeSourcePairedSideMass_eq_observable {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (x : NativeSourcePairedHistory n k) (right : Bool) :
    nativeSourcePairedSideMass effect x right =
      nativeSourceHistoryObservable n k effect
        (nativeSourceKetDensity n k (nativeSourcePairedSide n k right x)) := by
  let read := nativeSourceHistoryObservable n k effect
  let f (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) ×
      QState (nativeSourceWidth n k))) : ℝ :=
    let u := if right then p.2.2 else p.2.1
    (cvqcPrivate7_observedPair (k := k) effect p.1 u u).re
  have h : Finsupp.linearCombination ℝ f =
      (read.comp (nativeSourceKetDensity n k)).comp (nativeSourcePairedSide n k right) := by
    apply Finsupp.lhom_ext
    rintro ⟨history,u,v⟩ weight
    rw [LinearMap.comp_apply,nativeSourcePairedSide_single,LinearMap.comp_apply]
    simp only [nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    change weight * f (history,(u,v)) =
      weight * read (Finsupp.single history (Matrix.vecMulVec (if right then v else u) (star (if right then v else u))))
    unfold read
    rw [nativeSourceHistoryObservable,Finsupp.lsum_single]
    rfl
  exact LinearMap.congr_fun h x

/-- The positive mass used for the stopped remainder evaluates the
original terminal effect on the selected physical source execution. -/
theorem nativeSourceMarkedPairWindows_positiveMass (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily)
    (right : Bool) (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let k := windows.before.length
    nativeSourcePairedSideMass effect
      (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode) right =
    nativeSourceHistoryObservable P.n k effect
      (nativeSourceKetDensity P.n k (nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose
        (if right then φ else ψ) mode right)) := by
  intro k
  rw [nativeSourcePairedSideMass_eq_observable,
    nativeSourceMarkedPairWindows_ensemble P S κ L windows anchor decode request choose ψ φ mode right]

/-- A common terminal test on the signed original history is bounded by
the geometric mean of the accepted positive masses of its two paths. -/
theorem nativeSourcePairedHistory_observable_le {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ h, (effect h).PosSemidef)
    (x : NativeSourcePairedHistory n k) (hx : ∀ p, 0 ≤ x p) :
    let L := nativeSourcePairedSideMass effect x false
    let R := nativeSourcePairedSideMass effect x true
    0 ≤ L ∧ 0 ≤ R ∧
      |nativeSourceHistoryObservable n k effect (nativeSourcePairedDensity n k x)| ≤ Real.sqrt (L*R) := by
  let pL (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) ×
      QState (nativeSourceWidth n k))) := x p * (cvqcPrivate7_observedPair (k := k) effect p.1 p.2.1 p.2.1).re
  let pR (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) ×
      QState (nativeSourceWidth n k))) := x p * (cvqcPrivate7_observedPair (k := k) effect p.1 p.2.2 p.2.2).re
  have hL (p) : 0 ≤ pL p := mul_nonneg (hx p) (cvqcPrivate7_observedPair_cross_le effect hEffect p.1 p.2.1 p.2.2).1
  have hR (p) : 0 ≤ pR p := mul_nonneg (hx p) (cvqcPrivate7_observedPair_cross_le effect hEffect p.1 p.2.1 p.2.2).2.1
  have hSumL : 0 ≤ ∑ p ∈ x.support, pL p := Finset.sum_nonneg (fun p _ => hL p)
  have hSumR : 0 ≤ ∑ p ∈ x.support, pR p := Finset.sum_nonneg (fun p _ => hR p)
  change 0 ≤ (∑ p ∈ x.support, pL p) ∧ 0 ≤ (∑ p ∈ x.support, pR p) ∧
    _ ≤ Real.sqrt ((∑ p ∈ x.support, pL p) * (∑ p ∈ x.support, pR p))
  refine ⟨hSumL,hSumR,?_⟩
  have hObservable :
      nativeSourceHistoryObservable n k effect (nativeSourcePairedDensity n k x) =
        ∑ p ∈ x.support, x p * (cvqcPrivate7_observedPair (k := k) effect p.1 p.2.1 p.2.2).re := by
    unfold nativeSourcePairedDensity
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    rw [nativeSourceHistoryObservable,Finsupp.lsum_single]
    rfl
  rw [hObservable,Real.sqrt_mul hSumL]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans
    (Real.sum_sqrt_mul_sqrt_le x.support hL hR))
  rw [abs_mul,abs_of_nonneg (hx p)]
  have hCross := (cvqcPrivate7_observedPair_cross_le effect hEffect p.1 p.2.1 p.2.2).2.2
  refine (mul_le_mul_of_nonneg_left hCross (hx p)).trans_eq ?_
  dsimp only [pL,pR]
  rw [Real.sqrt_mul (hx p),Real.sqrt_mul (hx p)]
  calc
    _ = (Real.sqrt (x p) * Real.sqrt (x p)) *
        (Real.sqrt (cvqcPrivate7_observedPair (k := k) effect p.1 p.2.1 p.2.1).re *
          Real.sqrt (cvqcPrivate7_observedPair (k := k) effect p.1 p.2.2 p.2.2).re) := by rw [Real.mul_self_sqrt (hx p)]
    _ = _ := by ring

/-- Tracing out chart spectators leaves the total Born mass of the ket. -/
theorem referenceMarginal_trace_bornWeight {n m : ℕ} (e : Fin n ↪ Fin m) (u : QState m) :
    (referenceMarginal e (Matrix.vecMulVec u (star u))).trace.re = bornWeight u := by
  have hBorn {k : ℕ} (z : QState k) : (quad (1 : Matrix (Qubits k) (Qubits k) ℂ) z).re = bornWeight z := by
    simp only [quad,Matrix.one_mulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  have h := congrArg Complex.re
    (referenceMarginal_quad_trace e (1 : Matrix (Qubits n) (Qubits n) ℂ) u)
  simp only [Matrix.one_mul,Complex.re_sum,hBorn] at h
  rw [← h]
  unfold bornWeight
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p => ‖u ((wireSubsetBasisEquiv e).symm p)‖^2)]
  exact (wireSubsetBasisEquiv e).symm.sum_comp (fun x => ‖u x‖^2)

/-- For the positive marked side, dropping the terminal test and using
only its source pass condition can only increase the physical mass. -/
theorem nativeSourcePairedSideMass_le_sourcePass {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (pass : List NativeSourcePublicRecord → Bool)
    (hContract : ∀ h, (1-effect h).PosSemidef)
    (hReject : ∀ h, pass h = false → effect h = 0)
    (x : NativeSourcePairedHistory n k) (hx : ∀ p, 0 ≤ x p) (right : Bool) :
    nativeSourcePairedSideMass effect x right ≤
      x.sum fun p weight => if pass p.1 then weight * bornWeight (if right then p.2.2 else p.2.1) else 0 := by
  unfold nativeSourcePairedSideMass Finsupp.sum
  apply Finset.sum_le_sum
  intro p _
  let u := if right then p.2.2 else p.2.1
  cases hp : pass p.1 with
  | false => simp [hp,cvqcPrivate7_observedPair,hReject p.1 hp]
  | true =>
    simp only [hp,if_true]
    apply mul_le_mul_of_nonneg_left _ (hx p)
    have h := (cvqcPrivate7_observedPair_cross_le (fun h => 1-effect h) hContract p.1 u u).1
    simp only [cvqcPrivate7_observedPair,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,
      referenceMarginal_trace_bornWeight] at h
    exact sub_nonneg.mp h

/-- The physical side mass is bounded by its density read by the bare
source pass test. This forgets all terminal checks after the source. -/
theorem nativeSourcePairedSideMass_le_passObservable {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (pass : List NativeSourcePublicRecord → Bool)
    (hContract : ∀ h, (1-effect h).PosSemidef)
    (hReject : ∀ h, pass h = false → effect h = 0)
    (x : NativeSourcePairedHistory n k) (hx : ∀ p, 0 ≤ x p) (right : Bool) :
    nativeSourcePairedSideMass effect x right ≤
      nativeSourceHistoryObservable n k (fun h => if pass h then 1 else 0)
        (nativeSourceKetDensity n k (nativeSourcePairedSide n k right x)) := by
  let E (h : List NativeSourcePublicRecord) : Matrix (Qubits n) (Qubits n) ℂ := if pass h then 1 else 0
  have hPass : nativeSourcePairedSideMass E x right =
      x.sum fun p w => if pass p.1 then w * bornWeight (if right then p.2.2 else p.2.1) else 0 := by
    unfold nativeSourcePairedSideMass Finsupp.sum
    apply Finset.sum_congr rfl
    intro p _
    cases hp : pass p.1 <;> simp [cvqcPrivate7_observedPair,E,hp,referenceMarginal_trace_bornWeight]
  exact (nativeSourcePairedSideMass_le_sourcePass effect pass hContract hReject x hx right).trans_eq
    (hPass.symm.trans (nativeSourcePairedSideMass_eq_observable E x right))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePhaseFormatter


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeTapeTemplate Turing
open BoundedStackExecution E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- On a fixed original raw-input fiber, the actual bounded-stack
formatter writes the specified native payload and preserves the
complete amplitude on the original prover and record wires. -/
theorem markedProgramRecord_amplitudes {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hFit : size ≤ cap) (w : Template tape) (word : Str) (record : Qubits size)
    (hLength : word.length = w.length) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length+t*pushMax M.tm.m ≤ cap) (hOutput : f word = List.ofFn record)
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 →
      (∀ j, x (P.work j) = false) ∧ instantiate (x ∘ P.source) w = word) :
    ∃ z, (∀ y : Qubits m, y ∘ P.work = z → y ∘ markedProgramRecordPorts M P hFit = record) ∧
      ∀ y, runLayered (programCircuit M cap t P w) ψ y =
        if y ∘ P.work = z then ψ (Steane.replaceBits P.work y (fun _ => false)) else 0 := by
  obtain ⟨z,hOut,hRun⟩ := programCircuit_amplitudes M P w word hLength hTime hCap ψ hReady
  refine ⟨z,?_,hRun⟩
  intro y hy
  funext i
  let j : Fin cap := Fin.castLE hFit i
  let p := Padded.outputWire M.toTM2ComputableAux cap t (payloadWire cap j)
  change y (P.work p) = record i
  rw [show y (P.work p) = z p from congrFun hy p]
  have hBit : z p = paddedBank cap (f word) (payloadWire cap j) := congrFun hOut _
  have hIndex : j.val < (List.ofFn record).length := by simpa only [j,List.length_ofFn,Fin.val_castLE] using i.isLt
  rw [hBit,paddedBank_payload,hOutput,List.getD_eq_getElem _ _ hIndex]
  simp only [List.getElem_ofFn,j,Fin.eta,Fin.val_castLE]

/-- The uniform machine for independent auxiliary axes supplies the
same exact axes and decoded-answer payload on every coherent original
raw fiber with its own initialized workspace. -/
theorem independentMarkedDiagnosis_recordedAmplitude {f : Str → Str}
    {size tape cap t m : ℕ} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (original : Fin size ↪ Fin tape) (budget mark : Fin tape) (family : Fin 121 → Fin tape)
    (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (fresh : Fin (tagSampleBits bits) ↪ Fin tape)
    (code : Str) (raw : Template tape) (row : DefectSetting) (word : Str)
    (hFit : 36 ≤ cap)
    (hLength : word.length = (independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw).length)
    (hTime : M.time.eval (independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw).length ≤ t)
    (hCap : (independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw).length +
      t*pushMax M.tm.m ≤ cap)
    (hOutput : f word = markedDefectPayload row)
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → (∀ j, x (P.work j) = false) ∧
      instantiate (x ∘ P.source) (independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw) = word) :
    let w := independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw
    ∃ z, (∀ y : Qubits m, y ∘ P.work = z → y ∘ markedProgramRecordPorts M P hFit = markedDefectPayloadBits row) ∧
      ∀ y, runLayered (programCircuit M cap t P w) ψ y =
        if y ∘ P.work = z then ψ (Steane.replaceBits P.work y (fun _ => false)) else 0 :=
  markedProgramRecord_amplitudes M P hFit _ word (markedDefectPayloadBits row) hLength hTime hCap
    (hOutput.trans (markedDefectPayload_eq_ofFn row)) ψ hReady

/-- In a paired local phase query, the independently sampled inner
axes determine both the actual outgoing packet and the original
decoded label used by the physical marked branch operator. -/
theorem independentMarkedPhasePacket_label {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (W : SourceAxisRequest) (reference : Question 9) (family : SourceDefectFamily)
    (fresh : Fin 8 → Axis) (seed : RSPAttemptCoins S κ L bits)
    (decode : RSPFirstDecoder) (a : Qubits first.outW.length) :
    let measured := independentMarkedAxes (markedPreparationChoice (.paired family)) W fresh
    let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,a)
    independentMarkedFirstPacket (.prepare W) reference (.paired family) fresh seed =
      rspAttemptFirstPacket (.prepare measured) seed ∧
    rspAttemptDecode decode (.prepare measured) seed (List.ofFn a) =
      oldSourceLabel S κ L first measured decode r := by
  intro measured r
  constructor
  · rw [independentMarkedFirstPacket,independentMarkedFirstQuestion,independentMarkedQuestion_paired]
    rcases family with ⟨⟨i,b⟩,j⟩
    cases i <;> rfl
  · exact rspAttemptDecode_eq_original decode (.prepare measured) seed a


end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceStoppedMarkedMass


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Retained calls before the last mark use their ideal operation at
unmarked positions. After the last mark the original real calls resume. -/
noncomputable def nativeStoppedMarkedMode {K : ℕ} (A : Finset (Fin K))
    (family : ↥A → SourceDefectFamily) (i : Fin K) : Bool ⊕ SourceDefectFamily :=
  if h : i ∈ A then .inr (family ⟨i,h⟩) else .inl (decide (∃ j ∈ A, i < j))

/-- A physical tape with exactly the designated marks generates the
same substitutions, in the actual retained-call order. -/
theorem nativeStoppedMarkedMode_eq_static {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) (tape : RSPMarkedTape K)
    (hMark : ∀ i, tape.marks i = decide (i ∈ A))
    (hFamily : ∀ i : ↥A, tape.families i.val = some (family i)) (i : Fin K) :
    tape.substitution d i.val = match nativeStoppedMarkedMode A family i with
      | .inl b => if b then .ideal else .real
      | .inr f => .paired f := by
  let earlier := A.filter fun j => j < i
  have hCount : SourceCounters.tapeCount tape.marks i.val = earlier.card := by
    unfold SourceCounters.tapeCount
    calc
      _ = ∑ j : Fin K, if j ∈ earlier then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j < i <;> by_cases hj : j ∈ A <;> simp [earlier,h,show j.val < i.val ↔ j < i from Iff.rfl,hj,hMark]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hSmall : earlier.card < d ↔ ∃ j ∈ A, ¬j < i := by
    rw [← hA]
    constructor
    · intro h
      by_contra he
      have hFull : earlier = A := by
        apply Finset.filter_eq_self.mpr
        intro j hj
        exact Classical.byContradiction (fun hn => he ⟨j,hj,hn⟩)
      rw [hFull] at h
      exact (lt_irrefl _) h
    · rintro ⟨j,hj,hn⟩
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _,fun he => hn ?_⟩
      exact (Finset.mem_filter.mp (show j ∈ earlier from he.symm ▸ hj)).2
  unfold RSPMarkedTape.substitution RSPMarkedTape.familyAt SourceCounters.nextTapeMark
  rw [if_pos i.isLt,dif_pos i.isLt,dif_pos i.isLt,hCount]
  by_cases hi : i ∈ A
  · have hBefore : earlier.card < d := hSmall.mpr ⟨i,hi,lt_irrefl _⟩
    simp [nativeStoppedMarkedMode,sourceSubstitution,hi,hMark,hFamily ⟨i,hi⟩,hBefore]
  · have hBeyond : earlier.card < d ↔ ∃ j ∈ A, i < j := by
      rw [hSmall]
      constructor
      · rintro ⟨j,hj,h⟩
        have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
        exact ⟨j,hj,lt_of_le_of_ne (le_of_not_gt h) hne⟩
      · exact fun ⟨j,hj,h⟩ => ⟨j,hj,not_lt_of_ge h.le⟩
    by_cases h : earlier.card < d
    · simp [nativeStoppedMarkedMode,sourceSubstitution,hi,hMark,h,hBeyond.mp h]
    · have hNone : ¬ ∃ j ∈ A, i < j := fun he => h (hBeyond.mpr he)
      simp only [nativeStoppedMarkedMode,sourceSubstitution,dif_neg hi,if_neg h,hNone,decide_false,
        Bool.false_eq_true,if_false]

/-- A side contributes one failure exactly where the selected family
requires its bad projector. These counts refer only to surviving sides. -/
def nativeMarkedFamilyFailures {K : ℕ} (A : Finset (Fin K)) (family : ↥A → SourceDefectFamily)
    (right : Bool) : ℕ :=
  ∑ i : ↥A, let pair := sourceDefectPair (family i).2
    if (if right then pair.2 else pair.1) then 0 else 1

theorem nativeMarkedFamilyFailures_cover {K : ℕ} (A : Finset (Fin K))
    (family : ↥A → SourceDefectFamily) :
    A.card ≤ nativeMarkedFamilyFailures A family false + nativeMarkedFamilyFailures A family true := by
  unfold nativeMarkedFamilyFailures
  rw [← Finset.sum_add_distrib]
  calc
    A.card = ∑ _ : ↥A, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      generalize (family i).2 = pair
      fin_cases pair <;> decide

/-- A selected mark set of the prescribed count with one family per mark. -/
abbrev StoppedMarkedTerm (K d : ℕ) :=
  Σ A : ↥((Finset.univ : Finset (Fin K)).powersetCard d), ↥A.val → SourceDefectFamily

theorem sum_stoppedMarkedTerm {K d : ℕ} {E : Type*} [AddCommMonoid E]
    (g : (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → E) :
    (∑ a : StoppedMarkedTerm K d, g a.1.val a.2) =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily, g A f := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_attach ((Finset.univ : Finset (Fin K)).powersetCard d)
    (fun A => ∑ f : ↥A → SourceDefectFamily, g A f)

/-- The physical mark law for one selected family on each marked
position, after summing out the unused family draws at unmarked calls. -/
theorem nativeStoppedMarkedWeight_eq {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) (r : ℝ) :
    (∏ i : Fin K, if h : i ∈ A then r * (|sourceDefectCoefficient (family ⟨i,h⟩)| / 63) else 1-r) =
      (r^d * (1-r)^(K-d) / 63^d) * |∏ i : ↥A, sourceDefectCoefficient (family i)| := by
  let c (i : Fin K) := if h : i ∈ A then sourceDefectCoefficient (family ⟨i,h⟩) else 0
  have hD (i : Fin K) : (if h : i ∈ A then r * (|sourceDefectCoefficient (family ⟨i,h⟩)| / 63) else 1-r) =
      if i ∈ A then r * (|c i| / 63) else 1-r := by
    by_cases h : i ∈ A <;> simp [h,c]
  simp only [hD]
  rw [stopped_defect_mark_probability Finset.univ A (Finset.subset_univ A) r 63 c,hA,
    Finset.card_univ,Fintype.card_fin]
  congr 2
  symm
  change (∏ i ∈ A.attach, sourceDefectCoefficient (family i)) = ∏ i ∈ A, c i
  calc
    _ = ∏ i ∈ A.attach, c i := by
      apply Finset.prod_congr rfl
      intro i _
      simp [c,i.property]
    _ = _ := Finset.prod_attach _ _

/-- Bound the exact stopped high sum of the original window execution
by the two physically marked endpoint moments, with their common
coefficient conversion and the failures on both surviving sides. -/
theorem nativeSourceStoppedMarked_observable_bound
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ h, (effect h).PosSemidef)
    (d : ℕ) (r s B : ℝ) (hr : 0 < r) (hrOne : r < 1) (hs : 0 ≤ s) (hB : 0 ≤ B) :
    let K := windows.before.length
    let high := (Finset.univ : Finset (Fin K)).powersetCard d
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let finish := nativeSourceHistoryObservable P.n K effect
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L
      (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request)
    let weight (A : Finset (Fin K)) (f : ↥A → SourceDefectFamily) := ∏ i : ↥A, sourceDefectCoefficient (f i)
    let markFactor := r^d * (1-r)^(K-d) / (63 : ℝ)^d
    let paths A f := nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ ψ
      (nativeStoppedMarkedMode A f)
    let value A f := F (fun i => match nativeStoppedMarkedMode A f i with
      | .inl b => nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := b}) i.val
      | .inr family => nativeSourceFamilyTransform S κ L first next choose i.val family)
    (∀ right : Bool, (∑ A ∈ high, ∑ f : ↥A → SourceDefectFamily,
      markFactor * |weight A f| * Real.exp (s * nativeMarkedFamilyFailures A f right) *
        nativeSourcePairedSideMass effect (paths A f) right) ≤ B) →
    |∑ A ∈ high, ∑ f : ↥A → SourceDefectFamily, weight A f * value A f| ≤
      Real.exp (-s * d / 2) / markFactor * B := by
  intro K high first next finish F weight markFactor paths value hMom
  let T := StoppedMarkedTerm K d
  let c (a : T) := weight a.1.val a.2
  let X (a : T) := value a.1.val a.2
  let mass (right : Bool) (a : T) := nativeSourcePairedSideMass effect (paths a.1.val a.2) right
  let fail (right : Bool) (a : T) : ℝ := nativeMarkedFamilyFailures a.1.val a.2 right
  have hSides (a : T) : 0 ≤ mass false a ∧ 0 ≤ mass true a ∧
      ‖X a‖ ≤ Real.sqrt (mass false a * mass true a) := by
    have hPath := nativeSourceMarkedPairWindows_density P S κ L windows anchor decode request choose ψ ψ
      (nativeStoppedMarkedMode a.1.val a.2)
    change nativeSourcePairedDensity P.n K (paths a.1.val a.2) = _ at hPath
    have hX := congrArg finish hPath
    change finish (nativeSourcePairedDensity P.n K (paths a.1.val a.2)) = X a at hX
    have hPos := nativeSourceMarkedPairWindows_nonneg P S κ L windows anchor decode request choose ψ ψ
      (nativeStoppedMarkedMode a.1.val a.2)
    have h := nativeSourcePairedHistory_observable_le effect hEffect (paths a.1.val a.2) hPos
    change 0 ≤ mass false a ∧ 0 ≤ mass true a ∧
      |finish (nativeSourcePairedDensity P.n K (paths a.1.val a.2))| ≤
        Real.sqrt (mass false a * mass true a) at h
    rw [hX] at h
    simpa only [Real.norm_eq_abs] using h
  have hFailure (a : T) : (d : ℝ) ≤ fail false a + fail true a := by
    have hCard : a.1.val.card = d := (Finset.mem_powersetCard.mp a.1.property).2
    have h := nativeMarkedFamilyFailures_cover a.1.val a.2
    rw [hCard] at h
    dsimp only [fail]
    exact_mod_cast h
  have hMoment (right : Bool) :
      (∑ a : T, markFactor * |c a| * Real.exp (s * fail right a) * mass right a) ≤ B := by
    exact (sum_stoppedMarkedTerm (fun A f => markFactor * |weight A f| *
      Real.exp (s * nativeMarkedFamilyFailures A f right) * nativeSourcePairedSideMass effect (paths A f) right)).trans_le
      (hMom right)
  have hMark : 0 < markFactor := by
    unfold markFactor
    positivity [sub_pos.mpr hrOne]
  have h := stopped_defect_bound_of_physical_sides (Finset.univ : Finset T) c X
    (mass false) (mass true) (fail false) (fail true) d s markFactor B hs hMark hB
    (fun a => (hSides a).1) (fun a => (hSides a).2.1) (fun a _ => (hSides a).2.2)
    (fun a _ => hFailure a) (hMoment false) (hMoment true)
  simp only [Real.norm_eq_abs,smul_eq_mul,c,X] at h
  have hSum := sum_stoppedMarkedTerm (d := d) (fun A f => weight A f * value A f)
  rwa [hSum] at h

/-- Charge the stopped sum after averaging the original private setup and
later tape. The two moments average over the private setup as well, so
no bound is needed on an experiment conditioned on its future coins. -/
theorem nativeSourceStoppedMarked_average_observable_bound {Θ : Type*} [Fintype Θ]
    (P : Prover) (S : QFHEScheme) (κ L K d : ℕ) (windows : Θ → RSPKeepWindows)
    (anchor : Θ → ℕ → Fin 9) (decode : Θ → RSPFirstDecoder)
    (request : Θ → ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : Θ → ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (effect : Θ → List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ θ h, (effect θ h).PosSemidef) (tapeWeight : Θ → ℝ) (hTape : ∀ θ, 0 ≤ tapeWeight θ)
    (r s B : ℝ) (hr : 0 < r) (hrOne : r < 1) (hs : 0 ≤ s) (hB : 0 ≤ B) :
    let length (θ : Θ) := (windows θ).before.length
    let high (θ : Θ) := (Finset.univ : Finset (Fin (length θ))).powersetCard d
    let weight (θ : Θ) (A : Finset (Fin (length θ))) (f : ↥A → SourceDefectFamily) :=
      tapeWeight θ * ∏ i : ↥A, sourceDefectCoefficient (f i)
    let markFactor := r^d * (1-r)^(K-d) / (63 : ℝ)^d
    let paths (θ : Θ) (A : Finset (Fin (length θ))) (f : ↥A → SourceDefectFamily) :=
      nativeSourceMarkedPairWindows P S κ L (windows θ) (anchor θ) (decode θ) (request θ) (choose θ) ψ ψ
        (nativeStoppedMarkedMode A f)
    let value (θ : Θ) (A : Finset (Fin (length θ))) (f : ↥A → SourceDefectFamily) :=
      nativeSourceHistoryObservable P.n (length θ) (effect θ)
        (nativeSourcePairedDensity P.n (length θ) (paths θ A f))
    (∀ right : Bool, (∑ θ, ∑ A ∈ high θ, ∑ f : ↥A → SourceDefectFamily,
      markFactor * (tapeWeight θ * |∏ i : ↥A, sourceDefectCoefficient (f i)|) *
        Real.exp (s * nativeMarkedFamilyFailures A f right) *
        nativeSourcePairedSideMass (effect θ) (paths θ A f) right) ≤ B) →
    |∑ θ, ∑ A ∈ high θ, ∑ f : ↥A → SourceDefectFamily, weight θ A f * value θ A f| ≤
      Real.exp (-s * d / 2) / markFactor * B := by
  intro length high weight markFactor paths value hMom
  let T := Σ θ : Θ, StoppedMarkedTerm (length θ) d
  let c (a : T) := weight a.1 a.2.1.val a.2.2
  let X (a : T) := value a.1 a.2.1.val a.2.2
  let mass (right : Bool) (a : T) := nativeSourcePairedSideMass (effect a.1) (paths a.1 a.2.1.val a.2.2) right
  let fail (right : Bool) (a : T) : ℝ := nativeMarkedFamilyFailures a.2.1.val a.2.2 right
  have hSides (a : T) : 0 ≤ mass false a ∧ 0 ≤ mass true a ∧
      ‖X a‖ ≤ Real.sqrt (mass false a * mass true a) := by
    have hPos := nativeSourceMarkedPairWindows_nonneg P S κ L (windows a.1) (anchor a.1) (decode a.1)
      (request a.1) (choose a.1) ψ ψ (nativeStoppedMarkedMode a.2.1.val a.2.2)
    simpa only [Real.norm_eq_abs] using nativeSourcePairedHistory_observable_le (effect a.1) (hEffect a.1)
      (paths a.1 a.2.1.val a.2.2) hPos
  have hFailure (a : T) : (d : ℝ) ≤ fail false a + fail true a := by
    have hCard : a.2.1.val.card = d := (Finset.mem_powersetCard.mp a.2.1.property).2
    have h := nativeMarkedFamilyFailures_cover a.2.1.val a.2.2
    rw [hCard] at h
    dsimp only [fail]
    exact_mod_cast h
  have hMoment (right : Bool) :
      (∑ a : T, markFactor * |c a| * Real.exp (s * fail right a) * mass right a) ≤ B := by
    rw [show (∑ a : T, markFactor * |c a| * Real.exp (s * fail right a) * mass right a) =
      ∑ θ, ∑ a : StoppedMarkedTerm (length θ) d,
        markFactor * |weight θ a.1.val a.2| * Real.exp (s * nativeMarkedFamilyFailures a.1.val a.2 right) *
          nativeSourcePairedSideMass (effect θ) (paths θ a.1.val a.2) right from Fintype.sum_sigma _]
    have hReindex := Finset.sum_congr (rfl : (Finset.univ : Finset Θ) = Finset.univ) fun θ _ =>
      sum_stoppedMarkedTerm (d := d) (fun A f =>
      markFactor * |weight θ A f| * Real.exp (s * nativeMarkedFamilyFailures A f right) *
        nativeSourcePairedSideMass (effect θ) (paths θ A f) right)
    rw [hReindex]
    simpa only [weight,abs_mul,abs_of_nonneg (hTape _)] using hMom right
  have hMark : 0 < markFactor := by
    unfold markFactor
    positivity [sub_pos.mpr hrOne]
  have h := stopped_defect_bound_of_physical_sides (Finset.univ : Finset T) c X
    (mass false) (mass true) (fail false) (fail true) d s markFactor B hs hMark hB
    (fun a => (hSides a).1) (fun a => (hSides a).2.1) (fun a _ => (hSides a).2.2)
    (fun a _ => hFailure a) (hMoment false) (hMoment true)
  simp only [Real.norm_eq_abs,smul_eq_mul] at h
  have hSum : (∑ a : T, c a * X a) =
      ∑ θ, ∑ A ∈ high θ, ∑ f : ↥A → SourceDefectFamily, weight θ A f * value θ A f := by
    rw [show (∑ a : T, c a * X a) = ∑ θ, ∑ a : StoppedMarkedTerm (length θ) d,
      weight θ a.1.val a.2 * value θ a.1.val a.2 from Fintype.sum_sigma _]
    exact Finset.sum_congr rfl fun θ _ => sum_stoppedMarkedTerm (d := d) (fun A f => weight θ A f * value θ A f)
  rwa [hSum] at h

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeVote


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing UnaryTupleArithmetic NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The nonchallenged test program takes its own fixed advice and two
coherent original raw reports. The other attempts' encryption seeds
are immaterial to its decoded vote. -/
def nativeSourceFixedVoteTemplate {tape : ℕ} (sample secret code packet : Str) (first second : Template tape) : Template tape :=
  tuple [literal sample,literal secret,literal code,literal packet,first,second]

/-- Compile the original decoder and test vote on the exact protected
raw report addresses after both original prover responses. -/
theorem nativeSourceFixedVoteTemplate_machine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {tape κ L bits : ℕ} (coins : RSPAttemptCoins S κ L bits) (code : Str)
        (u v : Template tape) (a : Qubits tape),
        let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
        let secret := (S.gen κ L (List.ofFn coins.keygen)).1
        let message := rspAttemptFirstPacket (.test trial) coins
        let w := nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v
        f (instantiate a w) =
          [trial.acceptsReport
            (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate a u)) (instantiate a v)] := by
  obtain ⟨decode,hDecode,hDec⟩ := decodeFirstReply_polytime hS
  obtain ⟨vote,hVote,hCheck⟩ := rspTestAcceptsReport_polytime
  choose get hGet hField using (fun j : Fin 6 => tupField_polytime j)
  let decryptArgs (w : Str) := tup [get 1 w,get 2 w,get 3 w,get 4 w]
  have hArgs : PolyTimeComputable decryptArgs := by
    apply tuple_polytime [get 1,get 2,get 3,get 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact hGet _
  let call (w : Str) := tup [get 0 w,decode (decryptArgs w),get 5 w]
  have hCall : PolyTimeComputable call := by
    apply tuple_polytime [get 0,decode ∘ decryptArgs,get 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hGet 0
    · exact hDecode.comp hArgs
    · exact hGet 5
  let f := vote ∘ call
  obtain ⟨M⟩ := hVote.comp hCall
  refine ⟨f,M,?_⟩
  intro tape κ L bits coins code u v a trial secret message w
  let values : Fin 6 → Str := ![List.ofFn coins.test,secret,code,message,instantiate a u,instantiate a v]
  have hInput (j : Fin 6) : get j (instantiate a w) = values j := by
    simp only [w,nativeSourceFixedVoteTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal]
    exact hField j values
  have hDecOut : decode (decryptArgs (instantiate a w)) =
      rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate a u) := by
    unfold decryptArgs
    simp only [hInput]
    let ek := (S.gen κ L (List.ofFn coins.keygen)).2
    let ct := S.enc κ secret (trial.first.fixedCode (Question.frameWidth 9)) (List.ofFn coins.encrypt)
    change decode (tup [secret,code,tup [ek,ct],instantiate a u]) = _
    exact hDec secret code ek ct (instantiate a u)
  simp only [f,Function.comp_apply,call,hInput,hDecOut]
  exact hCheck (bits+120) coins.test _ _

/-- A single protected vote stage preserves all earlier record cells
and the exact unnormalized live state on each copied raw pair. The
resulting decision bit is the original decoded test verdict. -/
theorem nativeSourceTapeFixedVote_run {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (hFit : 1 ≤ cap)
    (w : Template width) (a : Qubits tape) (ψ : QState n) (vote : Bool)
    (hBlank : ∀ j, a (L.work j) = false)
    (hVote : f (instantiate (a ∘ L.source) w) = [vote])
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    ∃ b : Qubits tape, b (markedProgramRecordPorts M L hFit 0) = vote ∧
      (∀ j, j ∉ Set.range L.work → b j = a j) ∧
      runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)) (withPacket ψ a) =
        withPacket ψ b := by
  let word := instantiate (a ∘ L.source) w
  let chosen : Qubits 1 := fun _ => vote
  obtain ⟨z,hz⟩ := markedProgramRecord_basis_family M L hFit w word chosen (List.length_map _) hTime hCap
    (hVote.trans (show List.ofFn chosen = [vote] by simp [chosen]).symm)
  let b := Steane.replaceBits L.work a z
  obtain ⟨hRun,hRecord,hKeep⟩ := hz a hBlank rfl
  exact ⟨b,congrFun hRecord 0,hKeep,withPacket_compute _ a b hRun ψ⟩

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceStoppedMarkLaw


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open FiniteDyadicRounding
open scoped Classical

/-- In the normalized independent mark experiment, fixing the mark set
and its chosen families leaves every unmarked family draw unrestricted.
The marginal therefore has the exact coefficient of the stopped sum. -/
theorem nativeStoppedMarkedTape_mass {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) (r : ℝ) :
    (∑ tape : Fin K → Option SourceDefectFamily,
      if ∀ i : ↥A, tape i.val = some (family i) then
        ∏ i : Fin K, sourceMarkCoin r (decide (i ∈ A)) * sourceDefectFamilyLaw (tape i)
      else 0) =
      (r^d * (1-r)^(K-d) / (63 : ℝ)^d) * |∏ i : ↥A, sourceDefectCoefficient (family i)| := by
  let slot (i : Fin K) (f : Option SourceDefectFamily) : ℝ :=
    if h : i ∈ A then
      if f = some (family ⟨i,h⟩) then r * sourceDefectFamilyLaw f else 0
    else (1-r)*sourceDefectFamilyLaw f
  have hTape (tape : Fin K → Option SourceDefectFamily) :
      (if ∀ i : ↥A, tape i.val = some (family i) then
        ∏ i : Fin K, sourceMarkCoin r (decide (i ∈ A)) * sourceDefectFamilyLaw (tape i)
      else 0) = ∏ i : Fin K, slot i (tape i) := by
    by_cases h : ∀ i : ↥A, tape i.val = some (family i)
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp only [slot,dif_pos hi,h ⟨i,hi⟩,if_true,sourceMarkCoin,decide_eq_true_eq,if_pos hi]
      · simp only [slot,dif_neg hi,sourceMarkCoin,decide_eq_true_eq,if_neg hi]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i.val) (by simp only [slot,dif_pos i.property,if_neg hi])
  simp_rw [hTape]
  rw [← Fintype.prod_sum slot,← nativeStoppedMarkedWeight_eq A hA family r]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp only [slot,dif_pos hi,Finset.sum_ite_eq',Finset.mem_univ,if_true,sourceDefectFamilyLaw]
  · simp only [slot,dif_neg hi,← Finset.mul_sum,sourceDefectFamilyLaw_sum,mul_one]

/-- The integer family tickets used by the native marked program and
the rounded mark bit jointly cost at most 121 tickets of variation per
retained position, even after running an adaptive quantum readout. -/
theorem nativeSourceMarkedTicketRuntime_tv_le {O : Type*} [Fintype O] (K bits : ℕ) (r : ℝ)
    (hr : r ∈ Set.Icc 0 1)
    (experiment : (Fin K → Bool × Option SourceDefectFamily) → O → ℝ)
    (hExp : ∀ tape o, 0 ≤ experiment tape o) (hNorm : ∀ tape, ∑ o, experiment tape o = 1) :
    let m := 2^bits
    let p (x : Bool × Option SourceDefectFamily) := sourceMarkCoin r x.1 * sourceDefectFamilyLaw x.2
    let q (x : Bool × Option SourceDefectFamily) :=
      law m (sourceMarkCoin r) false x.1 * ((sourceDefectFamilyTicketCount m x.2 : ℝ) / m)
    finiteTvDist
      (applyFiniteKernel (fun x : Fin K → Bool × Option SourceDefectFamily => ∏ i, p (x i)) experiment)
      (applyFiniteKernel (fun x : Fin K → Bool × Option SourceDefectFamily => ∏ i, q (x i)) experiment) ≤
      ((K * 121 : ℕ) : ℝ) / m := by
  intro m p q
  let mark := sourceMarkCoin r
  let mark' := law m mark false
  let family := sourceDefectFamilyLaw
  let family' := law m family none
  have hm : 0 < m := by unfold m; positivity
  have hq : q = fun x => mark' x.1 * family' x.2 := by
    funext x
    simp only [q,mark',family',law,sourceDefectFamilyTicketCount_eq]
    rfl
  rw [hq]
  let rounded (x : Bool × Option SourceDefectFamily) := mark' x.1 * family' x.2
  have hMark := sourceMarkCoin_nonneg r hr.1 hr.2
  have hMark' := law_nonneg m mark false
  have hMarkSum := sourceMarkCoin_sum r
  have hMarkSum' := law_sum m hm mark false hMark hMarkSum
  have hFamily := sourceDefectFamilyLaw_nonneg
  have hFamily' := law_nonneg m family none
  have hFamilySum := sourceDefectFamilyLaw_sum
  have hFamilySum' := law_sum m hm family none hFamily hFamilySum
  have hp : ∀ x, 0 ≤ p x := fun x => mul_nonneg (hMark x.1) (hFamily x.2)
  have hRounded : ∀ x, 0 ≤ rounded x := fun x => mul_nonneg (hMark' x.1) (hFamily' x.2)
  have hpSum : ∑ x, p x = 1 := by
    simp only [Fintype.sum_prod_type,p,← Finset.mul_sum,hFamilySum,mul_one,hMarkSum]
  have hRoundedSum : ∑ x, rounded x = 1 := by
    change ∑ x, mark' x = 1 at hMarkSum'
    change ∑ x, family' x = 1 at hFamilySum'
    simp only [Fintype.sum_prod_type,rounded,← Finset.mul_sum,hFamilySum',mul_one,hMarkSum']
  have hSlot : finiteTvDist p rounded ≤ (121 : ℝ)/m := by
    have hMarkTV := finiteTvDist_law_le m hm mark false hMark hMarkSum
    have hFamilyTV := finiteTvDist_law_le m hm family none hFamily hFamilySum
    have hMarkCard : ((Finset.univ : Finset Bool).erase false).card = 1 := by decide
    have hFamilyCard : ((Finset.univ : Finset (Option SourceDefectFamily)).erase none).card = 120 := by simp
    rw [hMarkCard] at hMarkTV
    rw [hFamilyCard] at hFamilyTV
    refine (finiteTvDist_product_le mark mark' family family' hMark' hFamily hMarkSum' hFamilySum).trans ?_
    exact (add_le_add hMarkTV hFamilyTV).trans_eq (by push_cast; ring)
  change finiteTvDist
    (applyFiniteKernel (fun x : Fin K → Bool × Option SourceDefectFamily => ∏ i, p (x i)) experiment)
    (applyFiniteKernel (fun x : Fin K → Bool × Option SourceDefectFamily => ∏ i, rounded (x i)) experiment) ≤ _
  refine (finiteTvDist_applyFiniteKernel_le _ _ _ hExp hNorm).trans
    ((finiteTvDist_iid_le p rounded hp hRounded hpSum hRoundedSum K).trans ?_)
  rw [Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hSlot (Nat.cast_nonneg _)

/-- The same physical ticket comparison applies to the exponentially
weighted terminal readout. A tape with rejection may contribute zero
without completing any rejected quantum branch. -/
theorem nativeSourceMarkedTicketPayoff_le (K bits : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 1)
    (B : ℝ) (payoff : (Fin K → Bool × Option SourceDefectFamily) → ℝ)
    (hPayoff : ∀ x, payoff x ∈ Set.Icc 0 B) :
    let m := 2^bits
    let p (x : Bool × Option SourceDefectFamily) := sourceMarkCoin r x.1 * sourceDefectFamilyLaw x.2
    let q (x : Bool × Option SourceDefectFamily) :=
      law m (sourceMarkCoin r) false x.1 * ((sourceDefectFamilyTicketCount m x.2 : ℝ) / m)
    |(∑ x : Fin K → Bool × Option SourceDefectFamily, (∏ i, p (x i)) * payoff x) -
      (∑ x : Fin K → Bool × Option SourceDefectFamily, (∏ i, q (x i)) * payoff x)| ≤
      B * (((K * 121 : ℕ) : ℝ) / m) := by
  intro m p q
  let Tape := Fin K → Bool × Option SourceDefectFamily
  let exactMass (tape : Tape) := ∏ i, p (tape i)
  let physicalMass (tape : Tape) := ∏ i, q (tape i)
  let keep (x y : Tape) : ℝ := if x = y then 1 else 0
  have hKeep (x : Tape) : ∑ y, keep x y = 1 := by
    simp only [keep,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hNonnegative (x y : Tape) : 0 ≤ keep x y := ite_nonneg zero_le_one le_rfl
  have hKernel (mass : Tape → ℝ) : applyFiniteKernel mass keep = mass := by
    funext y
    simp only [applyFiniteKernel,keep,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hTV := nativeSourceMarkedTicketRuntime_tv_le K bits r hr keep hNonnegative hKeep
  change finiteTvDist (applyFiniteKernel exactMass keep) (applyFiniteKernel physicalMass keep) ≤ _ at hTV
  rw [hKernel,hKernel] at hTV
  have hp : ∑ a, p a = 1 := by
    simp only [p,Fintype.sum_prod_type,← Finset.mul_sum,sourceDefectFamilyLaw_sum,mul_one,sourceMarkCoin_sum]
  have hQMark := law_sum m (by unfold m; positivity) (sourceMarkCoin r) false
    (sourceMarkCoin_nonneg r hr.1 hr.2) (sourceMarkCoin_sum r)
  have hQFamily : ∑ f, (sourceDefectFamilyTicketCount m f : ℝ) / m = 1 := by
    simp_rw [sourceDefectFamilyTicketCount_eq]
    exact law_sum m (by unfold m; positivity) sourceDefectFamilyLaw none sourceDefectFamilyLaw_nonneg sourceDefectFamilyLaw_sum
  have hq : ∑ a, q a = 1 := by
    simp only [q,Fintype.sum_prod_type,← Finset.mul_sum,hQFamily,mul_one,hQMark]
  have hExactMass : ∑ x, exactMass x = 1 := by unfold exactMass; rw [← Fintype.prod_sum]; simp [hp]
  have hPhysicalMass : ∑ x, physicalMass x = 1 := by unfold physicalMass; rw [← Fintype.prod_sum]; simp [hq]
  have hB := (hPayoff (fun _ => (false,none))).1.trans (hPayoff (fun _ => (false,none))).2
  exact (finitePayoff_tv_le exactMass physicalMass payoff B hExactMass hPhysicalMass hPayoff).trans
    (mul_le_mul_of_nonneg_left hTV hB)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeStages


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- An original fixed nonchallenged response becomes a recorded source
stage with its exact raw branch and no additional postselection. -/
noncomputable def nativeSourceReplyStage {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) : NativeSourceRecordedStage n tape where
  Report := Qubits s.outW.length
  finiteReport := inferInstance
  circuit := nativeSourceFixedReply s message dst
  guard := fun _ => true
  next a raw := Steane.replaceBits dst a raw
  state _ raw ψ := response (some s) message ψ raw

theorem nativeSourceReplyStage_replays {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) (a : Qubits tape) (hBlank : ∀ j, a (dst j) = false)
    (rest : List (NativeSourceRecordedStage n tape))
    (hNext : ∀ raw, NativeSourceRecordedStage.Replays rest (Steane.replaceBits dst a raw)) :
    NativeSourceRecordedStage.Replays (nativeSourceReplyStage s message dst :: rest) a := by
  refine ⟨fun ψ => ?_,hNext⟩
  exact nativeSourceFixedReply_run s message dst a hBlank ψ

private noncomputable def cvqcPrivate12_sourceProgramWork {tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (a : Qubits tape) : Qubits (Padded.width M.toTM2ComputableAux cap t) :=
  if h : ∀ j, a (L.work j) = false then (programCircuit_basis M cap t L w a h hTime hCap).choose else fun _ => false

/-- A bounded private formatter updates the exact workspace basis of
the actual tape while preserving the arbitrary prover ket. This stage
has one branch because its input is a protected raw record. -/
noncomputable def nativeSourceProgramStage {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    NativeSourceRecordedStage n tape where
  Report := Unit
  finiteReport := inferInstance
  circuit := Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)
  guard := fun _ => true
  next a _ := Steane.replaceBits L.work a (cvqcPrivate12_sourceProgramWork M L w hTime hCap a)
  state _ _ ψ := ψ

theorem nativeSourceProgramStage_replays {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (a : Qubits tape) (hBlank : ∀ j, a (L.work j) = false) (rest : List (NativeSourceRecordedStage n tape)) :
    let s : NativeSourceRecordedStage n tape := nativeSourceProgramStage M L w hTime hCap
    NativeSourceRecordedStage.Replays rest (s.next a ()) →
      NativeSourceRecordedStage.Replays (s::rest) a := by
  intro s hNext
  refine ⟨fun ψ => ?_,fun raw => ?_⟩
  · let b := Steane.replaceBits L.work a (cvqcPrivate12_sourceProgramWork M L w hTime hCap a)
    change markedHistoryFiber (fun _ => true) true
      (runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)) (withPacket ψ a)) =
      ∑ _ : Unit, withPacket ψ b
    simp only [Fintype.sum_unique]
    apply withPacket_compute _ a b
    simpa only [b,cvqcPrivate12_sourceProgramWork,dif_pos hBlank] using
      (programCircuit_basis M cap t L w a hBlank hTime hCap).choose_spec.1
  · change Unit at raw
    cases raw
    exact hNext

/-- Read the original formatter's output ports directly on the
chronological tape. The original raw response and earlier guards are
among the untouched cells outside its allocated workspace. -/
theorem nativeSourceProgramStage_record {n tape width cap t size : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (a : Qubits tape) (hBlank : ∀ j, a (L.work j) = false) (hFit : size ≤ cap)
    (record : Qubits size) (hOutput : f (instantiate (a ∘ L.source) w) = List.ofFn record) :
    let s : NativeSourceRecordedStage n tape := nativeSourceProgramStage M L w hTime hCap
    let b := s.next a ()
    b ∘ markedProgramRecordPorts M L hFit = record ∧
      ∀ j, j ∉ Set.range L.work → b j = a j := by
  intro s b
  constructor
  · funext i
    let payload := Padded.outputWire M.toTM2ComputableAux cap t (payloadWire cap (Fin.castLE hFit i))
    let z := cvqcPrivate12_sourceProgramWork M L w hTime hCap a
    have hCompiled :
        z ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f (instantiate (a ∘ L.source) w)) := by
      simpa only [z,cvqcPrivate12_sourceProgramWork,dif_pos hBlank] using
        (programCircuit_basis M cap t L w a hBlank hTime hCap).choose_spec.2
    change Steane.replaceBits L.work a z (L.work payload) = record i
    rw [Steane.replaceBits_inside]
    have hValue := congrFun hCompiled (payloadWire cap (Fin.castLE hFit i))
    change z payload = _ at hValue
    have hIndex : (Fin.castLE hFit i).val < (List.ofFn record).length := by
      simpa only [List.length_ofFn,Fin.val_castLE] using i.isLt
    rw [hValue,paddedBank_payload,hOutput,List.getD_eq_getElem _ _ hIndex,List.getElem_ofFn]
    rfl
  · intro j hj
    exact Steane.replaceBits_outside _ _ _ _ hj

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeSlicePlacement


set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- A chronological operation has its own raw, diagnosis, answer, and
guard tape cells together with the shared quantum chart. Other attempts'
tape cells remain separate in the same physical register. -/
def nativeSourceTapeSlicePlacement (n : ℕ) {size tape : ℕ} (e : Fin size ↪ Fin tape) :
    Fin (n+size) ↪ Fin (n+tape) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin n)).sumMap e).trans finSumFinEquiv.toEmbedding)

theorem nativeSourceTapeSlicePlacement_core {n size tape : ℕ} (e : Fin size ↪ Fin tape) (j : Fin n) :
    nativeSourceTapeSlicePlacement n e (coreWire n size j) = coreWire n tape j := by
  simp only [nativeSourceTapeSlicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem nativeSourceTapeSlicePlacement_packet {n size tape : ℕ} (e : Fin size ↪ Fin tape) (j : Fin size) :
    nativeSourceTapeSlicePlacement n e (packetWire n size j) = packetWire n tape (e j) := by
  simp only [nativeSourceTapeSlicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,packetWire,
    Fin.natAddEmb_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem nativeSourceTapeSlicePlacement_packet_off {n size tape : ℕ} (e : Fin size ↪ Fin tape)
    (j : Fin tape) (hj : j ∉ Set.range e) :
    packetWire n tape j ∉ Set.range (nativeSourceTapeSlicePlacement n e) := by
  rintro ⟨i,hi⟩
  revert hi
  refine Fin.addCases ?_ ?_ i
  · intro q h
    change nativeSourceTapeSlicePlacement n e (coreWire n size q) = packetWire n tape j at h
    rw [nativeSourceTapeSlicePlacement_core] at h
    have hVal := congrArg Fin.val h
    change q.val = n+j.val at hVal
    omega
  · intro q h
    change nativeSourceTapeSlicePlacement n e (packetWire n size q) = packetWire n tape j at h
    rw [nativeSourceTapeSlicePlacement_packet] at h
    exact hj ⟨q,(packetWire n tape).injective h⟩

private theorem cvqcPrivate13_tapeSlice_replace_eq {size tape : ℕ} (e : Fin size ↪ Fin tape) (a b : Qubits tape) (c : Qubits size) :
    b = Steane.replaceBits e a c ↔ b ∘ e = c ∧ ∀ j, j ∉ Set.range e → b j = a j := by
  constructor
  · rintro rfl
    exact ⟨funext (Steane.replaceBits_inside e a c),fun j hj => Steane.replaceBits_outside e a c j hj⟩
  · rintro ⟨hIn,hOff⟩
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact (congrFun hIn i).trans (Steane.replaceBits_inside e a c i).symm
    · exact (hOff j hj).trans (Steane.replaceBits_outside e a c j hj).symm

/-- Place one complete native attempt on its own tape cells. Its state
on the common chart follows the exact local raw branches while every
other attempt's recorded tape keeps its original basis values. -/
theorem nativeSourceTapeSlicePlacement_guarded_run {n size tape : ℕ} {R : Type*} [Fintype R]
    (e : Fin size ↪ Fin tape) (C : Layered (n+size)) (a : Qubits tape) (ψ : QState n)
    (record : R → Qubits size) (ket : R → QState n) (guard : Qubits (n+size) → Bool)
    (hLocal : markedHistoryFiber guard true (runLayered C (withPacket ψ (a ∘ e))) =
      ∑ r, withPacket (ket r) (record r)) :
    markedHistoryFiber (fun x => guard (x ∘ nativeSourceTapeSlicePlacement n e)) true
      (runLayered (Steane.embedCircuit (nativeSourceTapeSlicePlacement n e) C) (withPacket ψ a)) =
      ∑ r, withPacket (ket r) (Steane.replaceBits e a (record r)) := by
  funext x
  let p := nativeSourceTapeSlicePlacement n e
  let b := x ∘ packetWire n tape
  let outside := ∀ j, j ∉ Set.range e → b j = a j
  have hCore (y : Qubits (n+size)) : Steane.replaceBits p x y ∘ coreWire n tape = y ∘ coreWire n size := by
    funext i
    exact (show Steane.replaceBits p x y (coreWire n tape i) = y (coreWire n size i) by
      rw [← nativeSourceTapeSlicePlacement_core e i]; exact Steane.replaceBits_inside p x y _)
  have hTape (y : Qubits (n+size)) :
      Steane.replaceBits p x y ∘ packetWire n tape = a ↔ (y ∘ packetWire n size = a ∘ e) ∧ outside := by
    have hInside (i : Fin size) :
        Steane.replaceBits p x y (packetWire n tape (e i)) = y (packetWire n size i) := by
      rw [← nativeSourceTapeSlicePlacement_packet e i]
      exact Steane.replaceBits_inside p x y _
    have hOutside (j : Fin tape) (hj : j ∉ Set.range e) :
        Steane.replaceBits p x y (packetWire n tape j) = b j :=
      Steane.replaceBits_outside p x y _ (nativeSourceTapeSlicePlacement_packet_off e j hj)
    constructor
    · intro h
      exact ⟨funext fun i => (hInside i).symm.trans (congrFun h (e i)),
        fun j hj => (hOutside j hj).symm.trans (congrFun h j)⟩
    · rintro ⟨h,hRest⟩
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hj
        exact (hInside i).trans (congrFun h i)
      · exact (hOutside j hj).trans (hRest j hj)
  have hOutCore : (x ∘ p) ∘ coreWire n size = x ∘ coreWire n tape :=
    funext fun i => congrArg x (nativeSourceTapeSlicePlacement_core e i)
  have hOutTape : (x ∘ p) ∘ packetWire n size = b ∘ e :=
    funext fun i => congrArg x (nativeSourceTapeSlicePlacement_packet e i)
  change (if guard (x ∘ p) = true then
    runLayered (Steane.embedCircuit p C) (withPacket ψ a) x else 0) = _
  rw [Steane.runEmbedded_apply,Finset.sum_apply]
  by_cases h : outside
  · have hIn : (fun y => withPacket ψ a (Steane.replaceBits p x y)) = withPacket ψ (a ∘ e) := by
      funext y
      simp only [withPacket,hCore,hTape,h,and_true]
    rw [hIn]
    change markedHistoryFiber guard true (runLayered C (withPacket ψ (a ∘ e))) (x ∘ p) = _
    rw [hLocal,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    change (if (x ∘ p) ∘ packetWire n size = record r then ket r ((x ∘ p) ∘ coreWire n size) else 0) =
      if b = Steane.replaceBits e a (record r) then ket r (x ∘ coreWire n tape) else 0
    rw [hOutCore]
    apply if_congr _ rfl rfl
    rw [hOutTape,cvqcPrivate13_tapeSlice_replace_eq]
    exact ⟨fun he => ⟨he,h⟩,And.left⟩
  · have hIn : (fun y => withPacket ψ a (Steane.replaceBits p x y)) = (0 : QState (n+size)) := by
      funext y
      simp only [withPacket,hTape,h,and_false,if_false,Pi.zero_apply]
    rw [hIn,show runLayered C (0 : QState (n+size)) (x ∘ p) = 0 from congrFun (Steane.runLayered_zero C) _]
    unfold outside at h
    simp only [ite_self,withPacket,show x ∘ packetWire n tape = b from rfl,cvqcPrivate13_tapeSlice_replace_eq,h,and_false,
      if_false,Finset.sum_const_zero]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapePlacedStage


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Advance one live source chart while leaving its complete source
tape intact. The guard is read from the original physical wires, and
every future chart cell starts blank. -/
theorem nativeSourceTapeChartPlacement_guarded_run {n m size : ℕ} {R : Type*} [Fintype R]
    (data : Fin n ↪ Fin m) (C : Layered (n+size)) (a : Qubits size) (ψ : QState n)
    (guard : Qubits (n+size) → Bool) (record : R → Qubits size) (ket : R → QState n)
    (hLocal : markedHistoryFiber guard true (runLayered C (withPacket ψ a)) =
      ∑ r, withPacket (ket r) (record r)) :
    let e := sourceTapeChartPlacement data size
    markedHistoryFiber (fun x => guard (x ∘ e)) true
      (runLayered (Steane.embedCircuit e C) (withPacket (Steane.onRegister data ψ) a)) =
      ∑ r, withPacket (Steane.onRegister data (ket r)) (record r) := by
  intro e
  have hInput : withPacket (Steane.onRegister data ψ) a = Steane.onRegister e (withPacket ψ a) :=
    (sourceTapeChartPlacement_withPacket data ψ a).symm
  rw [hInput,Steane.run_onRegister]
  have hProject (u : QState (n+size)) :
      markedHistoryFiber (fun x => guard (x ∘ e)) true (Steane.onRegister e u) =
        Steane.onRegister e (markedHistoryFiber guard true u) := by
    funext x
    simp only [Steane.onRegister,markedHistoryFiber]
    by_cases h : guard (x ∘ e) = true <;> simp [h]
  rw [hProject,hLocal]
  have hSum : Steane.onRegister e (∑ r, withPacket (ket r) (record r)) =
      ∑ r, Steane.onRegister e (withPacket (ket r) (record r)) := by
    funext x
    simp only [Steane.onRegister,Finset.sum_apply]
    split <;> simp_all
  rw [hSum]
  exact Finset.sum_congr rfl (fun r _ => sourceTapeChartPlacement_withPacket data (ket r) (record r))

/-- Place the whole guarded attempt in the common source arena. The
quantum chart can grow and the attempt uses only its own tape slice.
Earlier raw histories and phase guards remain in the untouched tape. -/
theorem nativeSourceTapePlacedStage_guarded_run {n m size tape : ℕ} {R : Type*} [Fintype R]
    (data : Fin n ↪ Fin m) (destination : Fin size ↪ Fin tape)
    (C : Layered (n+size)) (a : Qubits tape) (ψ : QState n)
    (guard : Qubits (n+size) → Bool) (record : R → Qubits size) (ket : R → QState n)
    (hLocal : markedHistoryFiber guard true (runLayered C (withPacket ψ (a ∘ destination))) =
      ∑ r, withPacket (ket r) (record r)) :
    let chart := sourceTapeChartPlacement data size
    let slice := nativeSourceTapeSlicePlacement m destination
    let G := Steane.embedCircuit slice (Steane.embedCircuit chart C)
    markedHistoryFiber (fun x => guard ((x ∘ slice) ∘ chart)) true
      (runLayered G (withPacket (Steane.onRegister data ψ) a)) =
      ∑ r, withPacket (Steane.onRegister data (ket r)) (Steane.replaceBits destination a (record r)) := by
  intro chart slice G
  apply nativeSourceTapeSlicePlacement_guarded_run destination (Steane.embedCircuit chart C) a (Steane.onRegister data ψ)
    record (fun r => Steane.onRegister data (ket r)) (fun x => guard (x ∘ chart))
  exact nativeSourceTapeChartPlacement_guarded_run data C (a ∘ destination) ψ guard record ket hLocal

/-- Putting a stage on its physical local chart and tape does not
create any new mixing target on another stage's tape slice. -/
theorem nativeSourceTapePlacedStage_preserves_unallocated {n m size tape : ℕ}
    (data : Fin n ↪ Fin m) (destination : Fin size ↪ Fin tape)
    (C : Layered (n+size)) (j : Fin tape) (hj : j ∉ Set.range destination) :
    let chart := sourceTapeChartPlacement data size
    let slice := nativeSourceTapeSlicePlacement m destination
    ∀ l ∈ Steane.embedCircuit slice (Steane.embedCircuit chart C),
      ∀ g ∈ l, historyMixingWire g ≠ some (packetWire m tape j) := by
  intro chart slice l hl g hg h
  exact nativeSourceTapeSlicePlacement_packet_off destination j hj
    (embeddedSuffix_mixing_mem slice (Steane.embedCircuit chart C) l hl g hg _ h)

end QSampVerif.HNTest.NativeLabel

end


