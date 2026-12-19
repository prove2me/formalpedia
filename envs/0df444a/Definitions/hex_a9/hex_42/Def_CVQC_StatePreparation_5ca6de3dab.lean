-- Prove2me | Definitions.hex_a9.hex_42.Def_CVQC_StatePreparation_5ca6de3dab
-- name    : CVQC_StatePreparation_5ca6de3dab
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:58:35.5645+00:00
-- url     : https://prove2.me/theorems/a94253ba-28f0-581b-917d-2f9be17ca38d
-- title:
--   RSP Native Marked Counter Run
-- statement:
--   - **RSP Native Marked Counter Run.** The first `i` physical attempts of the same coherent marked circuit.
--   - **RSP Native Marked Counter Event.** Before terminal shortage completion, every slot on the original attempt clock is either a keep or a test.
--   - **RSP Native Marked Formatter Programs.** Write the two private programs and install the resulting records on the current attempt's native dispatchers. This is the format stage between its literal raw first reply and the signed extraction circuit.
--   - **RSP Native Marked Fresh Work.** A native stage preserves a blank basis coordinate outside all mixing targets.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPNativeMarkedCounterRun](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedCounterRun.lean), [Lem_QSampVerif_RSPNativeMarkedCounterEvent](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedCounterEvent.lean), [Lem_QSampVerif_RSPNativeMarkedFormatterPrograms](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedFormatterPrograms.lean), [Lem_QSampVerif_RSPNativeMarkedFreshWork](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedFreshWork.lean), [Lem_QSampVerif_RSPIndependentMarkedArena](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentMarkedArena.lean), [Lem_QSampVerif_RSPNativeMarkedMeasuredHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedMeasuredHistory.lean), [Lem_QSampVerif_RSPIndependentMarkedStatic](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentMarkedStatic.lean), [Lem_QSampVerif_RSPNativeMarkedMessagePorts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedMessagePorts.lean), [Lem_QSampVerif_RSPIndependentMarkedStaticTemplate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentMarkedStaticTemplate.lean), [Lem_QSampVerif_RSPNativeMarkedAbortCarry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedAbortCarry.lean), [Lem_QSampVerif_RSPNativeMarkedCausality](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedCausality.lean), [Lem_QSampVerif_RSPNativeScheduledFormatter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeScheduledFormatter.lean), [Lem_QSampVerif_NativeSourcePrepassLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePrepassLayout.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedCounterRun.lean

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

import Definitions.hex_43.hex_27.Def_CVQC_QuantumCircuits_69a35964f8
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c
import Definitions.hex_4e.hex_d2.Def_CVQC_StatePreparation_5313239582
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedCounterRun


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeMarkedKeepLayout
open scoped BigOperators Classical

namespace NativeLabel.MarkedRuntimeAttempt

/-- The first `i` physical attempts of the same coherent marked circuit. -/
noncomputable def prefixState {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) : QState (arenaWidth n N extra) :=
  ((List.finRange N).take i).foldl (fun ψ j => runLayered ((A j).circuit j) ψ)
    (runLayered prepass (zeroState (arenaWidth n N extra)))

theorem prefixState_succ {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) (hi : i < N) :
    prefixState A prepass (i + 1) = runLayered ((A ⟨i, hi⟩).circuit ⟨i, hi⟩) (prefixState A prepass i) := by
  unfold prefixState
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, List.getElem_finRange]
  rfl

theorem prefixState_full {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) :
    prefixState A prepass N = runLayered (runCircuit A prepass) (zeroState (arenaWidth n N extra)) := by
  rw [prefixState, runCircuit_run, List.take_of_length_le (by simp)]

theorem prefixState_norm_zero {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) : bornWeight (prefixState A prepass 0) = 1 := by
  exact (runLayered_preserves_born_weight prepass _).trans (bornWeight_zeroState _)

/-- Read the original protected raw response wires. Clipping here only
changes the classical decoder input, not the coherent history. -/
def rawReply {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (clip : ℕ) (x : Qubits (arenaWidth n N extra)) (i : ℕ) : Str × Str :=
  if hi : i < N then
    let round := A ⟨i, hi⟩
    ((List.ofFn (fun j => x (arenaTail n N extra (round.firstPorts.report j)))).take clip,
      (List.ofFn (fun j => x (arenaTail n N extra (round.secondPorts.report j)))).take clip)
  else ([], [])

/-- The protected G/B and side-selection record is at its allocated
address in the corresponding attempted call. -/
def outcomeRead {n N extra : ℕ} (x : Qubits (arenaWidth n N extra))
    (wire : NativeMarkedOutcome.Wire) (i : ℕ) : Bool :=
  if hi : i < N then x (attemptPlacement n N extra ⟨i, hi⟩ (outcome n wire)) else false

/-- The G/B read remains available after reconstruction reuses the
measurement wire inside the extractor chart. -/
def goodHistoryRead {n N extra : ℕ} (x : Qubits (arenaWidth n N extra)) (i : ℕ) : Bool :=
  if hi : i < N then x (attemptPlacement n N extra ⟨i, hi⟩ (kept n).history) else false

end NativeLabel.MarkedRuntimeAttempt

open NativeLabel.MarkedRuntimeAttempt

/-- Read the six classical counters directly from the original private
seed, the original raw reply ports, and the marked outcome bank. -/
noncomputable def nativeMarkedRunCounters {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (i : ℕ) (x : Qubits (arenaWidth n N extra)) : SourceCounters i modes.length d :=
  rspIndexedMarkedCounters decode C₀ d modes
    (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed)))
    (rawReply A clip x) (tape x) (fun j => !goodHistoryRead x j) (outcomeRead x .expectedBad) i

/-- The transition tag uses the observed G/B side and the fresh
public attempt type from the original private coins. -/
noncomputable def nativeMarkedRunAttempt {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (i : ℕ) (x : Qubits (arenaWidth n N extra)) : SourceAttempt :=
  let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x
  (rspIndexedMarkedCounterReport decode C₀ d modes
    (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed)))
    (rawReply A clip x) (tape x) (fun j => !goodHistoryRead x j) (outcomeRead x .expectedBad) i C.keeps.val).attempt C

noncomputable def nativeMarkedRunTrajectory {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) :
    NativeMarkedCounterTrajectory (arenaWidth n N extra) modes.length d where
  state := prefixState A prepass
  counts := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape
  prior := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape
  attempt := nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape

theorem nativeMarkedRunTrajectory_initial {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) :
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    bornWeight (X.state 0) = 1 ∧ ∀ x, (X.counts 0 x).failures.val = 0 := by
  exact ⟨prefixState_norm_zero A prepass, fun _ => rfl⟩

theorem nativeMarkedRunTrajectory_lawful {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) (i : ℕ) (x : Qubits (arenaWidth n N extra)) :
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    (X.prior i x).Lawful (X.attempt i x) (X.counts (i+1) x) := by
  exact rspIndexedMarkedCounters_lawful decode C₀ d modes _ _ (tape x) _ _ i

/-- The concrete chronological counters agree with the original terminal
shortage and score checks after the prescribed unpadded number of attempts. -/
theorem nativeMarkedRunCounters_accept {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) (i : ℕ) (x : Qubits (arenaWidth n N extra)) :
    let randomness := List.ofFn (x ∘ arenaTail n N extra ∘ seed)
    let log := rspIndexedLog decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j randomness) (rawReply A clip x) i
    let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x
    rspMarkedAccepted C₀ modes.length d C.keeps.val C.tests.val C.wins.val C.aborted =
      (!C.aborted && rspAttemptChecks C₀ d modes.length log) := by
  exact rspIndexedMarkedCounters_accept decode C₀ d modes _ _ (tape x) _ _ i

/-- The Section 12 weighted comparison on the literal marked attempt circuit
and its original score verifier, once the physical next-attempt rates have
been bounded on the occupied counter events. -/
theorem nativeMarkedRun_weightedAcceptedMoment {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (hN : N = rspAttemptCount C₀ modes.length d) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (w p : (i : ℕ) → SourceCounters i modes.length d → ℝ)
    (q r drift slack gamma L₀ s v : ℝ) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hDrift : 0 ≤ drift) (hSlack : 0 ≤ slack) (hGamma : 0 ≤ gamma)
    (hw : ∀ i < N, ∀ x, w i x ∈ Set.Icc 0 1) (hp : ∀ i < N, ∀ x, p i x ∈ Set.Icc 0 1)
    (hRate : let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
      ∀ i < N, ∀ x a, (∑ y, X.joint i x a y) = X.mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
      ∀ i < N, ∀ x, X.mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * drift * (Real.exp s - 1) ≤ L₀) (hBalance : (1 - q) * v = 2 * q * L₀)
    (hApprox : let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
      ∀ i < N, ∀ x, gamma ≤ X.mass i x →
        w i x ≤ (22 + Real.sqrt 2) / 24 + slack ∧
          p i x ≤ r * drift * ((22 + Real.sqrt 2) / 24 - w i x) + r * slack) :
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    let δ := rspScoreTolerance C₀ modes.length d
    let ψ := runLayered (runCircuit A prepass) (zeroState (arenaWidth n N extra))
    (∑ x : Qubits (arenaWidth n N extra),
      let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
      let log := rspIndexedLog decode C₀ d modes coins (rawReply A clip x) N
      if !(X.counts N x).aborted && rspAttemptChecks C₀ d modes.length log then
        ‖ψ x‖ ^ 2 * Real.exp (s * (X.counts N x).failures.val) else 0) ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) +
        Real.exp (s * d) * (((2 * (N + 1)^7 : ℕ) : ℝ) * gamma + 2 * N * slack) := by
  subst N
  let K := modes.length
  let N := rspAttemptCount C₀ K d
  let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
  have hK : K ≤ N := by
    have hMargins := (rspAttemptCount_honest_margins C₀ K d hC hd hdK).1
    change 4 * (K : ℝ) ≤ (N : ℝ) * rspKeepProbability C₀ K d at hMargins
    have hProb : rspKeepProbability C₀ K d ≤ 1 := by
      have hDen : (0 : ℝ) < rspKeepDenominator C₀ K d := by
        exact_mod_cast pow_pos (rspCalibrationNumerator_pos C₀ K d hC hd hdK) 2
      exact (div_le_one hDen).2 (by exact_mod_cast rspKeepNumerator_le_denominator C₀ K d hC hdK)
    have hAll : (K : ℝ) ≤ (N : ℝ) := by
      have hBound := hMargins.trans (mul_le_of_le_one_right (by positivity : 0 ≤ (N : ℝ)) hProb)
      linarith only [hBound, Nat.cast_nonneg (α := ℝ) K]
    exact_mod_cast hAll
  obtain ⟨hNorm, hInit⟩ := nativeMarkedRunTrajectory_initial (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
  have hLegal (i : ℕ) (_hi : i < N) (x : Qubits (arenaWidth n N extra)) (_hx : X.state (i+1) x ≠ 0) :=
    nativeMarkedRunTrajectory_lawful (S := S) A prepass decode C₀ d κ L bits clip modes seed tape i x
  have hBound := nativeMarkedWeightedAcceptedMoment X C₀ (rspCalibrationNumerator_pos C₀ K d hC hd hdK) w p
    q r drift slack gamma L₀ s v hq hr hDrift hSlack hGamma hNorm (fun x _ => hInit x) hLegal hw hp hRate hZero
    hs hv hvLog hCost hBalance hK (hdK.trans hK) hApprox
  refine le_trans (le_of_eq ?_) hBound
  apply Finset.sum_congr rfl
  intro x _
  let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape N x
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
  let log := rspIndexedLog decode C₀ d modes coins (rawReply A clip x) N
  let ψ := runLayered (runCircuit A prepass) (zeroState (arenaWidth n N extra))
  change (if !C.aborted && rspAttemptChecks C₀ d K log then ‖ψ x‖ ^ 2 * Real.exp (s * C.failures.val) else 0) =
    if rspMarkedAccepted C₀ K d C.keeps.val C.tests.val C.wins.val C.aborted then
      ‖X.state N x‖ ^ 2 * Real.exp (s * C.failures.val) else 0
  have hAccept : rspMarkedAccepted C₀ K d C.keeps.val C.tests.val C.wins.val C.aborted =
      (!C.aborted && rspAttemptChecks C₀ d K log) :=
    nativeMarkedRunCounters_accept (S := S) A decode C₀ d κ L bits clip modes seed tape N x
  rw [hAccept, show X.state N = ψ from prefixState_full A prepass]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedCounterEvent


set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

variable {S : QFHEScheme} {κ L bits : ℕ}

theorem rspMarkedCounterWord_of_counts_length_le {i K d : ℕ} (c : SourceCounters i K d) :
    (rspMarkedCounterWord (min K c.keeps.val) c.tests.val c.wins.val c.marks.val c.failures.val c.aborted).length ≤
      12*i + 2*(K+d) + 12 := by
  rw [rspMarkedCounterWord_length]
  have hk := (Nat.min_le_right K c.keeps.val).trans (Nat.le_of_lt_succ c.keeps.isLt)
  have ht := Nat.le_of_lt_succ c.tests.isLt
  have hw := Nat.le_of_lt_succ c.wins.isLt
  have hm := Nat.le_of_lt_succ c.marks.isLt
  have hf := Nat.le_of_lt_succ c.failures.isLt
  omega

/-- Before terminal shortage completion, every slot on the original
attempt clock is either a keep or a test. -/
theorem rspIndexedMarkedCounters_clock (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    C.tests.val + C.keeps.val = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    change (report.advance C).tests.val + (report.advance C).keeps.val = i+1
    change C.tests.val + C.keeps.val = i at ih
    cases report with
    | test _ =>
      change C.tests.val + 1 + C.keeps.val = i+1
      omega
    | keep _ _ _ _ =>
      change C.tests.val + (C.keeps.val + 1) = i+1
      omega

private theorem cvqcPrivate2_sourceCounter_eq {i K d : ℕ} (a b : SourceCounters i K d)
    (hTests : a.tests.val = b.tests.val) (hWins : a.wins.val = b.wins.val)
    (hKeeps : a.keeps.val = b.keeps.val) (hMarks : a.marks.val = b.marks.val)
    (hFailed : a.failures.val = b.failures.val) (hAbort : a.aborted = b.aborted) : a = b := by
  have hT : a.tests = b.tests := Fin.ext hTests
  have hW : a.wins = b.wins := Fin.ext hWins
  have hK : a.keeps = b.keeps := Fin.ext hKeeps
  have hM : a.marks = b.marks := Fin.ext hMarks
  have hF : a.failures = b.failures := Fin.ext hFailed
  cases a
  cases b
  simp_all

/-- The exact six-field counter program can condition the full weighted
experiment even after its retained list saturates. At a fixed clock value,
the test count determines the total number of keeps. -/
theorem rspIndexedMarkedCounterEvent_word_iff (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (i : ℕ) (target : SourceCounters i modes.length d)
    (hClock : target.tests.val + target.keeps.val = i) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let log := rspIndexedLog decode C₀ d modes coins reply i
    rspMarkedCounterWord log.retained.length log.tests log.wins C.marks.val C.failures.val C.aborted =
      rspMarkedCounterWord (min modes.length target.keeps.val) target.tests.val target.wins.val target.marks.val
        target.failures.val target.aborted ↔ C = target := by
  dsimp only
  have hCurrent := rspIndexedMarkedCounters_clock decode C₀ d modes coins reply tape bad expectedBad i
  obtain ⟨_, hTest, hWin, hKeep⟩ := rspIndexedMarkedCounters_log decode C₀ d modes coins reply tape bad expectedBad i
  rw [← hTest, ← hWin, hKeep, rspMarkedCounterWord_eq_iff]
  constructor
  · rintro ⟨_, ht, hw, hm, hf, ha⟩
    have hk : (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i).keeps.val = target.keeps.val := by
      dsimp only at hCurrent
      omega
    exact cvqcPrivate2_sourceCounter_eq _ _ ht hw hk hm hf ha
  · rintro rfl
    simp

namespace NativeLabel.MarkedRuntimeAttempt

open NativeMarkedKeepLayout

/-- Use the original bounded-stage circuit truncated at the conditioning
clock, with exactly the same packet prepass as the full marked run. -/
def prefixCircuit {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) : Layered (arenaWidth n N extra) :=
  singletonLayers (prepass ++ ((List.finRange N).take i).flatMap fun j => (A j).circuit j)

theorem prefixCircuit_run_from {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) (input : QState (arenaWidth n N extra)) :
    runLayered (prefixCircuit A prepass i) input =
      ((List.finRange N).take i).foldl (fun ψ j => runLayered ((A j).circuit j) ψ) (runLayered prepass input) := by
  rw [prefixCircuit, singletonLayers_run, show ∀ (a b : Layered (arenaWidth n N extra)) ψ,
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from fun _ _ _ => List.foldl_append ..]
  generalize runLayered prepass input = ψ
  induction ((List.finRange N).take i) generalizing ψ with
  | nil => rfl
  | cons j tail ih =>
    simp only [List.flatMap_cons, List.foldl_cons, runLayered, List.foldl_append]
    exact ih _

theorem prefixCircuit_run {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) :
    runLayered (prefixCircuit A prepass i) (zeroState (arenaWidth n N extra)) = prefixState A prepass i :=
  prefixCircuit_run_from A prepass i _

/-- The literal first and second raw reply address lists supplied to the
classical counter program, in the physical schedule's chronological order. -/
def rawReplyRows {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) :
    List (List (Fin (arenaWidth n N extra))) :=
  ((List.finRange N).take i).flatMap fun j =>
    [List.ofFn fun k => arenaTail n N extra ((A j).firstPorts.report k),
      List.ofFn fun k => arenaTail n N extra ((A j).secondPorts.report k)]

theorem rawReplyRows_length {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (hi : i ≤ N) :
    (rawReplyRows A i).length = 2 * i := by
  have hLen (idx : List (Fin N)) : (idx.flatMap fun j =>
      [List.ofFn fun k => arenaTail n N extra ((A j).firstPorts.report k),
        List.ofFn fun k => arenaTail n N extra ((A j).secondPorts.report k)]).length = 2 * idx.length := by
    induction idx with
    | nil => rfl
    | cons j tail ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  rw [rawReplyRows, hLen, List.length_take, List.length_finRange, min_eq_left hi]

private theorem cvqcPrivate2_completeRawRows {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (clip : ℕ) (x : Qubits (arenaWidth n N extra)) (idx : List (Fin N)) :
    rspCompletedReplies ((idx.flatMap fun j =>
      [List.ofFn fun k => arenaTail n N extra ((A j).firstPorts.report k),
        List.ofFn fun k => arenaTail n N extra ((A j).secondPorts.report k)]).map fun row => (row.map x).take clip) =
      idx.map (fun j => rawReply A clip x j.val) := by
  induction idx with
  | nil => rfl
  | cons j tail ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
      List.map_ofFn, rspCompletedReplies, rawReply, dif_pos j.isLt]
    congr 1

/-- The literal raw addresses and the original clipped verifier parser
produce precisely the per-attempt rows of the protected counter readout. -/
theorem rawReplyRows_log {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (hi : i ≤ N)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Str)
    (x : Qubits (arenaWidth n N extra)) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j seed
    rspVerifierPrefixLog S κ L bits C₀ d modes decode seed ((rawReplyRows A i).map fun row => (row.map x).take clip) =
      rspIndexedLog decode C₀ d modes coins (rawReply A clip x) i := by
  dsimp only
  rw [rspVerifierPrefixLog_eq_indexed, List.length_map, rawReplyRows_length A i hi, Nat.mul_div_cancel_left _ (by decide),
    rspIndexedLog_eq_replay, rspIndexedLog_eq_replay]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have h : rspCompletedReplies ((rawReplyRows A i).map fun row => (row.map x).take clip) =
      ((List.finRange N).take i).map (fun j => rawReply A clip x j.val) := cvqcPrivate2_completeRawRows A clip x _
  rw [h, List.getD_eq_getElem _ _ (by simpa [List.length_take, min_eq_left hi] using hj'), List.getElem_map,
    List.getElem_take, List.getElem_finRange]
  rfl

end NativeLabel.MarkedRuntimeAttempt

/-- The chronological failure count is exactly the tally of all occupied
per-attempt failure records, including the outcome that may cause abort. -/
theorem rspIndexedMarkedCounterFailure_tally (decode : RSPFirstDecoder) (C₀ d : ℕ)
    (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str)
    (tape : RSPMarkedTape modes.length) (bad expectedBad failure : ℕ → Bool) (i : ℕ)
    (hFailure : ∀ j < i,
      let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad j
      let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad j C.keeps.val
      failure j = report.countedFailure C) :
    ((List.range i).map failure).count true =
      (rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i).failures.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad i
    let report := rspIndexedMarkedCounterReport decode C₀ d modes coins reply tape bad expectedBad i C.keeps.val
    have hOld : ((List.range i).map failure).count true = C.failures.val :=
      ih (fun j hj => hFailure j (hj.trans (Nat.lt_succ_self i)))
    have hNext : (report.advance C).failures.val = C.failures.val + (failure i).toNat :=
      (report.advance_failures C (rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expectedBad i).2).trans
        (congrArg (fun b => C.failures.val + b.toNat) (hFailure i (Nat.lt_succ_self i)).symm)
    change _ = (report.advance C).failures.val
    rw [List.range_succ, List.map_append, List.count_append, hOld, hNext]
    cases hf : failure i <;> simp [hf]

open NativeLabel NativeMarkedKeepLayout in
/-- The complete measured failure bank for one original prefix, read in
attempt order. These wires are outside the shared prover core. -/
def markedFailureWires (n N extra i : ℕ) : List (Fin (arenaWidth n N extra)) :=
  ((List.finRange N).take i).map fun j => attemptPlacement n N extra j (outcome n .failure)

open NativeLabel NativeMarkedKeepLayout NativeLabel.MarkedRuntimeAttempt in
/-- The installed per-attempt failure bits give the exact input word of the
common-event machine. Local native round correctness supplies the single
record identity, which is needed only for the occupied trajectory. -/
theorem nativeMarkedFailureWires_tally {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (hi : i ≤ N) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (x : Qubits (arenaWidth n N extra)) (tape : RSPMarkedTape modes.length)
    (hEach : ∀ j < i,
      let coins := fun t => rspAttemptCoinsAt S κ L bits t (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
      let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) j x
      let report := rspIndexedMarkedCounterReport decode C₀ d modes coins (rawReply A clip x) tape
        (fun t => !goodHistoryRead x t) (outcomeRead x .expectedBad) j C.keeps.val
      outcomeRead x .failure j = report.countedFailure C) :
    ((markedFailureWires n N extra i).map x).count true =
      (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) i x).failures.val := by
  have hList : (markedFailureWires n N extra i).map x = (List.range i).map (outcomeRead x .failure) := by
    apply List.ext_getElem
    · simp [markedFailureWires, hi]
    · intro j hj₀ hj₁
      have hJ : j < N := (by simpa using hj₁ : j < i).trans_le hi
      simp only [markedFailureWires, List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_range,
        outcomeRead, dif_pos hJ]
      rfl
  rw [hList]
  exact rspIndexedMarkedCounterFailure_tally decode C₀ d modes _ _ tape _ _ _ i hEach


section

open NativeLabel NativeMarkedKeepLayout NativeTapeTemplate HonestSourceEval UnaryTupleArithmetic

/-- After computing the original retained count, the counter machine needs
only the corresponding prefix of the presampled mark tape. This counts
marks after the last substitution without adding a gate to every round. -/
theorem rspMarkedCounterOfTape_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ (original marks failures : Str) (aborted : Bool) (kept tested won : ℕ),
      f original = rspCounterWord kept tested won →
      g (tup [original, marks, failures, [aborted]]) =
        rspMarkedCounterWord kept tested won ((marks.take kept).count true) (failures.count true) aborted := by
  obtain ⟨collect, hCollect, hValue⟩ := rspMarkedCounter_polytime hf
  obtain ⟨take, hTake, hTakeEq⟩ := takePrefix_polytime
  obtain ⟨getKept, hKept, hKeptEq⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hDecode using (fun j : Fin 4 => tupField_polytime j)
  let tally := getKept ∘ f ∘ field 0
  let included (w : Str) := take (tup [tally w, field 1 w])
  have hTally := hKept.comp (hf.comp (hField 0))
  have hIncluded : PolyTimeComputable included := hTake.comp (hTally.tup2 (hField 1))
  let args : List (Str → Str) := [field 0, included, field 2, field 3]
  have hArgs : PolyTimeComputable (fun w => tup (args.map (fun g => g w))) := by
    apply tuple_polytime
    intro g hg
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hIncluded
    · exact hField 2
    · exact hField 3
  refine ⟨_, hCollect.comp hArgs, ?_⟩
  intro original marks failures aborted kept tested won hValue₀
  let fields : Fin 4 → Str := ![original, marks, failures, [aborted]]
  let w := tup (List.ofFn fields)
  have hRead (j : Fin 4) : field j w = fields j := hDecode j fields
  have hCount : tally w = unary kept := by
    change getKept (f (field 0 w)) = _
    rw [hRead, show fields 0 = original by rfl, hValue₀]
    exact hKeptEq ![unary kept, unary tested, unary won]
  have hTakeOut : included w = marks.take kept := by
    change take (tup [tally w, field 1 w]) = _
    rw [hCount, hRead, show fields 1 = marks by rfl, hTakeEq]
  change collect (tup (args.map (fun g => g w))) = _
  simp only [args, List.map_cons, List.map_nil, hRead, hTakeOut]
  change collect (tup [original, marks.take kept, failures, [aborted]]) = _
  rw [hValue original (marks.take kept) failures aborted, hValue₀]
  rfl

/-- Read the real raw answers with the verifier's cap and compute the
counter word inside the marked prefix, directly from the placed tape and
record addresses. Only the measured failure and carried abort readings
require an occupied-fiber correctness certificate. -/
theorem nativeMarkedCounterOfTape_program {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n N extra seedWidth : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra) (i : ℕ) (_hi : i ≤ N)
        (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
        (mark : Fin modes.length → Fin extra) (failures : List (Fin (arenaWidth n N extra)))
        (aborted : Fin (arenaWidth n N extra)) (code input : Str) (V : ClassicalVerifier) (_hClip : V.msgBound input = clip)
        (x : Qubits (arenaWidth n N extra)) (tape : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        (∀ j, x (arenaTail n N extra (mark j)) = tape.marks j) →
        let C := nativeMarkedRunCounters (S := S) A (sourceFirstDecoder code) C₀ d κ L bits clip modes seed (fun _ => tape) i x
        let source := seed.trans (arenaTail n N extra)
        let original := rspCounterTemplate source (MarkedRuntimeAttempt.rawReplyRows A i) clip C₀ d κ L bits i modes code input
        let markTape := List.ofFn fun j => arenaTail n N extra (mark j)
        let randomness := List.ofFn (x ∘ arenaTail n N extra ∘ seed)
        let coins := fun j => rspAttemptCoinsAt S κ L bits j randomness
        let log := rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins (MarkedRuntimeAttempt.rawReply A clip x) i
        ((failures.map x).count true = C.failures.val) → x aborted = C.aborted →
        f (instantiate x (rspMarkedCounterTemplate original markTape failures aborted)) =
          rspMarkedCounterWord log.retained.length log.tests log.wins C.marks.val C.failures.val C.aborted := by
  obtain ⟨base, hBase, hBaseOut⟩ := rspCounterTemplate_polytime hS
  obtain ⟨f, hf, hOut⟩ := rspMarkedCounterOfTape_polytime hBase
  refine ⟨f, hf, ?_⟩
  intro n N extra seedWidth A i hi C₀ d κ L bits clip modes seed mark failures aborted code input V hClip x tape hC hd hdK hMark
  dsimp only
  intro hFailed hAbort
  let randomness := List.ofFn (x ∘ arenaTail n N extra ∘ seed)
  let coins := fun j => rspAttemptCoinsAt S κ L bits j randomness
  let log := rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins (MarkedRuntimeAttempt.rawReply A clip x) i
  let C := nativeMarkedRunCounters (S := S) A (sourceFirstDecoder code) C₀ d κ L bits clip modes seed (fun _ => tape) i x
  let rows := MarkedRuntimeAttempt.rawReplyRows A i
  let original := rspCounterTemplate (seed.trans (arenaTail n N extra)) rows clip C₀ d κ L bits i modes code input
  let markTape := List.ofFn fun j => arenaTail n N extra (mark j)
  change f (instantiate x (rspMarkedCounterTemplate original markTape failures aborted)) =
    rspMarkedCounterWord log.retained.length log.tests log.wins C.marks.val C.failures.val C.aborted
  have hReplay : rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) randomness
      (rows.map fun row => (row.map x).take clip) = log :=
    MarkedRuntimeAttempt.rawReplyRows_log A i hi (sourceFirstDecoder code) C₀ d κ L bits clip modes randomness x
  have hUnmarked : base (instantiate x original) = rspCounterWord log.retained.length log.tests log.wins := by
    have ho := hBaseOut (seed.trans (arenaTail n N extra)) rows clip C₀ d κ L bits i modes code input x V hClip
      (MarkedRuntimeAttempt.rawReplyRows_length A i hi).symm hC hd hdK
    let prior := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) randomness
      (rows.map fun row => (row.map x).take clip)
    change base (instantiate x original) = rspCounterWord prior.retained.length prior.tests prior.wins at ho
    rw [show prior = log from hReplay] at ho
    exact ho
  have hTape : markTape.map x = tape.markWord := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hMark)
  have hCount : (tape.markWord.take log.retained.length).count true = C.marks.val := by
    obtain ⟨_, _, _, hK⟩ := rspIndexedMarkedCounters_log (sourceFirstDecoder code) C₀ d modes coins
      (MarkedRuntimeAttempt.rawReply A clip x) tape (fun j => !MarkedRuntimeAttempt.goodHistoryRead x j)
      (MarkedRuntimeAttempt.outcomeRead x .expectedBad) i
    have hM := (rspIndexedMarkedCounters_tape (sourceFirstDecoder code) C₀ d modes coins
      (MarkedRuntimeAttempt.rawReply A clip x) tape (fun j => !MarkedRuntimeAttempt.goodHistoryRead x j)
      (MarkedRuntimeAttempt.outcomeRead x .expectedBad) i).1
    change log.retained.length = min modes.length C.keeps.val at hK
    change C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val at hM
    rw [hK, tape.markWord_count, hM]
    unfold SourceCounters.tapeCount
    apply Finset.sum_congr rfl
    intro j _
    have hLt : j.val < min modes.length C.keeps.val ↔ j.val < C.keeps.val := lt_min_iff.trans (and_iff_right j.isLt)
    rw [if_congr hLt rfl rfl]
  rw [rspMarkedCounterTemplate_instantiate, hOut _ _ _ _ _ _ _ hUnmarked, hTape, hCount]
  change (failures.map x).count true = C.failures.val at hFailed
  change x aborted = C.aborted at hAbort
  rw [hFailed, hAbort]

end

section

open NativeLabel NativeMarkedKeepLayout NativeTapeTemplate NativeIndependentPrefixes Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Common events have the actual original attempt clock. Invalid counter
words can never occur on the compiled prefix. -/
theorem nativeMarkedRun_commonEvent_clock {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (i : ℕ)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (seed : Fin seedWidth ↪ Fin extra) (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (c : SourceCounters i modes.length d) (γ : ℝ) (hγ : 0 < γ)
    (hCommon : γ ≤ (nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape).mass i c) :
    c.tests.val + c.keeps.val = i := by
  by_contra hClock
  apply (hγ.trans_le hCommon).ne'
  unfold NativeMarkedCounterTrajectory.mass
  apply Finset.sum_eq_zero
  intro x _
  apply if_neg
  intro h
  change nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x = c at h
  have hc : (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x).tests.val +
      (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x).keeps.val = i :=
    rspIndexedMarkedCounters_clock decode C₀ d modes _ _ (tape x) _ _ i
  exact hClock (h ▸ hc)

/-- Add the exact measured counter condition to the literal native prefix.
The old quantum payload and all protected histories remain available. -/
noncomputable def markedCounterEventCircuit {f : Str → Str} {n N extra m : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (i : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap t : ℕ)
    (P : ProgramLayout m (arenaWidth n N extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (word : Template (arenaWidth n N extra)) : Layered m :=
  singletonLayers (Steane.embedCircuit P.source (MarkedRuntimeAttempt.prefixCircuit A prepass i) ++
    programFlagCircuit M cap t P F word)

/-- Condition on a common counter event in the exact early native program.
The cap may count only allocated keeps because the test count, at the
fixed prefix clock, determines how many keep outcomes occurred. -/
theorem markedCounterEventCircuit_acceptedEffect {f : Str → Str} {n N extra m k seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (i : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap t : ℕ)
    (P : ProgramLayout m (arenaWidth n N extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (word : Template (arenaWidth n N extra))
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (seed : Fin seedWidth ↪ Fin extra) (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (target : SourceCounters i modes.length d) (hClock : target.tests.val + target.keeps.val = i)
    (payload : Fin k ↪ Fin (arenaWidth n N extra))
    (hPayload : ∀ x v, instantiate (Steane.replaceBits payload x v) word = instantiate x word)
    (hPattern : F.pattern = List.ofFn fun j => (P.work (Padded.outputWire M.toTM2ComputableAux cap t j),
      paddedBank cap (rspMarkedCounterWord (min modes.length target.keeps.val) target.tests.val target.wins.val
        target.marks.val target.failures.val target.aborted) j))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval word.length ≤ t) (hCap : word.length + t * pushMax M.tm.m ≤ cap)
    (hFit : ∀ x, MarkedRuntimeAttempt.prefixState A prepass i x ≠ 0 → (f (instantiate x word)).length ≤ cap)
    (hGoal : (rspMarkedCounterWord (min modes.length target.keeps.val) target.tests.val target.wins.val
      target.marks.val target.failures.val target.aborted).length ≤ cap)
    (hOutput : ∀ x, MarkedRuntimeAttempt.prefixState A prepass i x ≠ 0 →
      let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
      let log := rspIndexedLog decode C₀ d modes coins (MarkedRuntimeAttempt.rawReply A clip x) i
      let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x
      f (instantiate x word) = rspMarkedCounterWord log.retained.length log.tests log.wins C.marks.val C.failures.val C.aborted)
    (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let ψ := MarkedRuntimeAttempt.prefixState A prepass i
    let output := runLayered (markedCounterEventCircuit A prepass i M cap t P F word) (zeroState m)
    acceptedEffect (payload.trans P.source) F.target output effect =
      ∑ x : Qubits (arenaWidth n N extra),
        if nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x = target then
          star (ψ x) * (embedOp effect payload *ᵥ ψ) x else 0 := by
  let ψ := MarkedRuntimeAttempt.prefixState A prepass i
  let obj := rspMarkedCounterWord (min modes.length target.keeps.val) target.tests.val target.wins.val
    target.marks.val target.failures.val target.aborted
  have hState : runLayered (markedCounterEventCircuit A prepass i M cap t P F word) (zeroState m) =
      runLayered (programFlagCircuit M cap t P F word) (Steane.onRegister P.source ψ) := by
    rw [markedCounterEventCircuit, singletonLayers_run, show ∀ (a b : Layered m) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..]
    rw [← Steane.onRegister_zero P.source, Steane.run_onRegister, MarkedRuntimeAttempt.prefixCircuit_run]
  dsimp only
  rw [acceptedEffect, hState, programFlagCircuit_effect M cap t P F word obj payload hPayload hPattern
    hZeroOff hFlagsOff hTargetOff hZeroSource hFlagsSource hTargetSource hTime hCap ψ effect]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ψ x = 0
  · simp [ψ] at hx
    simp [ψ, hx]
  · apply if_congr _ rfl rfl
    have hPad : paddedBank cap (f (instantiate x word)) = paddedBank cap obj ↔ f (instantiate x word) = obj := by
      constructor
      · intro h
        have he := congrArg unpadBank h
        rw [unpadBank_paddedBank, unpadBank_paddedBank, List.take_of_length_le (hFit x hx),
          List.take_of_length_le hGoal] at he
        exact he
      · exact congrArg (paddedBank cap)
    rw [hPad, hOutput x hx]
    exact rspIndexedMarkedCounterEvent_word_iff decode C₀ d modes _ _ (tape x) _ _ i target hClock
/-- A payload observable evaluated on one exact physical counter event. -/
noncomputable def NativeMarkedCounterTrajectory.counterEffect {m k K d : ℕ}
    (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d)
    (payload : Fin k ↪ Fin m) (E : Matrix (Qubits k) (Qubits k) ℂ) : ℂ :=
  ∑ x : Qubits m, if X.counts i x = c then star (X.state i x) * (embedOp E payload *ᵥ X.state i) x else 0

private theorem cvqcPrivate2_normSq_real (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private theorem cvqcPrivate2_acceptedEffect_identity {m k : ℕ} (payload : Fin k ↪ Fin m) (event : Fin m) (ψ : QState m) :
    (acceptedEffect payload event ψ 1).re = eventProbability event ψ := by
  simp only [acceptedEffect, eventProbability, QAlgorithms.embedOp_one, Matrix.one_mulVec, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x event = true
  · rw [if_pos h, if_pos h]
    exact cvqcPrivate2_normSq_real _
  · simp only [if_neg h, Complex.zero_re]

private theorem NativeMarkedCounterTrajectory.cvqcPrivate2_counterEffect_identity {m k K d : ℕ}
    (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d) (payload : Fin k ↪ Fin m) :
    (X.counterEffect i c payload 1).re = X.mass i c := by
  simp only [NativeMarkedCounterTrajectory.counterEffect, NativeMarkedCounterTrajectory.mass, QAlgorithms.embedOp_one,
    Matrix.one_mulVec, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : X.counts i x = c
  · rw [if_pos h, if_pos h]
    exact cvqcPrivate2_normSq_real _
  · simp only [if_neg h, Complex.zero_re]

/-- Once the actual counter flag is coupled to its prefix payload effects,
the common-event circuit has exactly the recorded event mass and normalized
next-test effect. The separate fresh keep mixture can reuse this circuit. -/
noncomputable def NativeMarkedCounterTrajectory.counterEventCertificate {S : QFHEScheme}
    {m width k K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d)
    (κ L bits : ℕ) (r : ℝ) (first second : RoundStep k) (decode : RSPFirstDecoder)
    (payload : Fin k ↪ Fin m) (placed : Fin k ↪ Fin width) (event : Fin width)
    (hDisjoint : ∀ j, placed j ≠ event) (program : Layered width)
    (hEffect : ∀ E, acceptedEffect placed event (runLayered program (zeroState width)) E = X.counterEffect i c payload E) :
    SourceCounterEventCircuit S κ L bits r (X.mass i c)
      ((X.counterEffect i c payload (sampledSourceWinEffect S κ L (bits + 120) first second decode)).re / X.mass i c) 0 := by
  have hMass : eventProbability event (runLayered program (zeroState width)) = X.mass i c := by
    rw [← cvqcPrivate2_acceptedEffect_identity placed, hEffect, X.cvqcPrivate2_counterEffect_identity i c payload]
  exact { payloadWidth := k
          prefixWidth := width
          first := first
          second := second
          decode := decode
          anchor := 0
          axes := fun _ => Z
          active := false
          payload := placed
          event := event
          disjoint := hDisjoint
          program := program
          eventMass := hMass
          winRate := by rw [conditionalEffect, hMass, hEffect, Complex.div_ofReal_re]
          failureRate := rfl }

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedFormatterPrograms


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate NativeMarkedKeepLayout
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace MarkedFormatterPorts

/-- Write the two private programs and install the resulting records on the
current attempt's native dispatchers. This is the format stage between its
literal raw first reply and the signed extraction circuit. -/
noncomputable def programCircuit {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) : Layered (arenaWidth n rounds extra) :=
  (NativeTapeTemplate.programCircuit D cap₀ time₀ P₀ w₀ ++ NativeTapeTemplate.programCircuit C cap₁ time₁ P₁ w₁) ++ S.circuit i

/-- Loading both private records leaves each extractor coordinate
unchanged, including the chart's fresh selector and scratch wires. -/
theorem programCircuit_chartTarget_free {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) (j : Fin (regularTagWidth n))
    (h₀ : attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).data j) ∉ Set.range P₀.work)
    (h₁ : attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).data j) ∉ Set.range P₁.work) :
    ∀ l ∈ S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁, ∀ g ∈ l,
      historyMixingWire g ≠ some (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).data j)) := by
  intro l hl g hg he
  rcases List.mem_append.mp hl with hPrograms | hCopy
  · rcases List.mem_append.mp hPrograms with ha | hb
    · exact h₀ (programCircuit_target_mem D _ _ P₀ w₀ ha hg he)
    · exact h₁ (programCircuit_target_mem C _ _ P₁ w₁ hb hg he)
  · obtain ⟨k,hk⟩ := gather_target_mem (S.layout i) hCopy hg he
    exact S.output_off_chart i k ⟨j,hk.symm⟩

/-- All occupied output fibers of the actual program pair have the selected
defect and continuation code. The input may already be entangled with any
previously retained data and immutable raw history. -/
theorem programCircuit_records {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) (word₀ word₁ : Str)
    (measured : DefectSetting) (selected : MarkedContinuationSetting)
    (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁)
    (hLength₀ : word₀.length = w₀.length) (hLength₁ : word₁.length = w₁.length)
    (hTime₀ : D.time.eval w₀.length ≤ time₀) (hTime₁ : C.time.eval w₁.length ≤ time₁)
    (hCap₀ : w₀.length + time₀ * pushMax D.tm.m ≤ cap₀) (hCap₁ : w₁.length + time₁ * pushMax C.tm.m ≤ cap₁)
    (hOutput₀ : f₀ word₀ = markedDefectPayload measured) (hOutput₁ : f₁ word₁ = List.ofFn selected.record)
    (hPort₀ : markedProgramRecordPorts D P₀ hFit₀ = S.defect.trans (arenaTail n rounds extra))
    (hPort₁ : markedProgramRecordPorts C P₁ hFit₁ = S.continuation.trans (arenaTail n rounds extra))
    (hWork : ∀ j, P₁.work j ∉ Set.range P₀.work) (hSource : ∀ j, P₁.source j ∉ Set.range P₀.work)
    (hDest₀ : ∀ j, (S.layout i).output j ∉ Set.range P₀.work) (hDest₁ : ∀ j, (S.layout i).output j ∉ Set.range P₁.work)
    (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 →
      ((∀ j, x (P₀.work j) = false) ∧ instantiate (x ∘ P₀.source) w₀ = word₀) ∧
      ((∀ j, x (P₁.work j) = false) ∧ instantiate (x ∘ P₁.source) w₁ = word₁) ∧
      ∀ j, x ((S.layout i).output j) = false)
    (y : Qubits (arenaWidth n rounds extra))
    (hy : runLayered (S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) ψ y ≠ 0) :
    (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) = defectRecordBit measured (.inr q)) ∧
      (y ∘ attemptPlacement n rounds extra i ∘ (NativeMarkedKeepLayout.continuation n).record = selected.record) := by
  let first := NativeTapeTemplate.programCircuit D cap₀ time₀ P₀ w₀
  let second := NativeTapeTemplate.programCircuit C cap₁ time₁ P₁ w₁
  let ψ₀ := runLayered first ψ
  let ψ₁ := runLayered second ψ₀
  let before := NativeWireGather.gatherBasis (S.layout i) y
  have hSwap : NativeWireGather.gatherBasis (S.layout i) before = y := NativeWireGather.gatherBasis_involution _ _
  have hψ₁ : ψ₁ before ≠ 0 := by
    rw [programCircuit, show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..] at hy
    rw [show runLayered (first ++ second) ψ = ψ₁ from List.foldl_append .., ← hSwap,
      S.circuit_apply i ψ₁ before] at hy
    exact hy
  have hExact₀ : f₀ word₀ = List.ofFn (markedDefectPayloadBits measured) := hOutput₀.trans (markedDefectPayload_eq_ofFn measured)
  have hView₀ (x : Qubits (arenaWidth n rounds extra)) (hx : ψ₀ x ≠ 0) :
      x ∘ markedProgramRecordPorts D P₀ hFit₀ = markedDefectPayloadBits measured ∧
        ∃ a, ψ a ≠ 0 ∧ ∀ j, j ∉ Set.range P₀.work → x j = a j :=
    markedProgramRecord_support D P₀ hFit₀ w₀ word₀ _ hLength₀ hTime₀ hCap₀ hExact₀ ψ
      (fun a ha => (hReady a ha).1) x hx
  have hReady₁ (x : Qubits (arenaWidth n rounds extra)) (hx : ψ₀ x ≠ 0) :
      (∀ j, x (P₁.work j) = false) ∧ instantiate (x ∘ P₁.source) w₁ = word₁ := by
    obtain ⟨_, a, ha, hSame⟩ := hView₀ x hx
    have hPrev := (hReady a ha).2.1
    have hRead : x ∘ P₁.source = a ∘ P₁.source := funext (fun j => hSame _ (hSource j))
    exact ⟨fun j => (hSame _ (hWork j)).trans (hPrev.1 j), by rw [hRead, hPrev.2]⟩
  obtain ⟨hCont, a₀, ha₀, hSame₁⟩ := markedProgramRecord_support C P₁ hFit₁ w₁ word₁ _
    hLength₁ hTime₁ hCap₁ hOutput₁ ψ₀ hReady₁ before hψ₁
  obtain ⟨hDefect, a, ha, hSame₀⟩ := hView₀ a₀ ha₀
  have hReadDefect : before ∘ markedProgramRecordPorts D P₀ hFit₀ = markedDefectPayloadBits measured := by
    rw [← hDefect]
    funext j
    apply hSame₁
    rintro ⟨v, hv⟩
    exact hWork v ⟨Padded.outputWire D.toTM2ComputableAux cap₀ time₀ (payloadWire cap₀ (Fin.castLE hFit₀ j)), hv.symm⟩
  have hZero (j : Fin 90) : before ((S.layout i).output j) = false :=
    (hSame₁ _ (hDest₁ j)).trans ((hSame₀ _ (hDest₀ j)).trans ((hReady a ha).2.2 j))
  rw [hPort₀] at hReadDefect
  rw [hPort₁] at hCont
  have hDone := S.gathered_records i before measured selected hZero hReadDefect hCont
  dsimp only at hDone
  rw [hSwap] at hDone
  exact hDone

/-- The diagnosis and continuation of each occupied source history
are formatted from that history's own protected seed and first reply. -/
theorem programCircuit_occupied_records {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁)
    (measured : Qubits (arenaWidth n rounds extra) → DefectSetting)
    (selected : Qubits (arenaWidth n rounds extra) → MarkedContinuationSetting)
    (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁)
    (hTime₀ : D.time.eval w₀.length ≤ time₀) (hTime₁ : C.time.eval w₁.length ≤ time₁)
    (hCap₀ : w₀.length + time₀ * pushMax D.tm.m ≤ cap₀) (hCap₁ : w₁.length + time₁ * pushMax C.tm.m ≤ cap₁)
    (hPort₀ : markedProgramRecordPorts D P₀ hFit₀ = S.defect.trans (arenaTail n rounds extra))
    (hPort₁ : markedProgramRecordPorts C P₁ hFit₁ = S.continuation.trans (arenaTail n rounds extra))
    (hWork : ∀ j, P₁.work j ∉ Set.range P₀.work) (hSource : ∀ j, P₁.source j ∉ Set.range P₀.work)
    (hDest₀ : ∀ j, (S.layout i).output j ∉ Set.range P₀.work) (hDest₁ : ∀ j, (S.layout i).output j ∉ Set.range P₁.work)
    (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 → (∀ j, x (P₀.work j) = false) ∧ (∀ j, x (P₁.work j) = false) ∧
      ∀ j, x ((S.layout i).output j) = false)
    (hOutput₀ : ∀ x, ψ x ≠ 0 → f₀ (instantiate (x ∘ P₀.source) w₀) = markedDefectPayload (measured x))
    (hOutput₁ : ∀ x, ψ x ≠ 0 → f₁ (instantiate (x ∘ P₁.source) w₁) = List.ofFn (selected x).record)
    (y : Qubits (arenaWidth n rounds extra))
    (hy : runLayered (S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧
      (∀ j, j ∉ Set.range P₀.work → j ∉ Set.range P₁.work → j ∉ Set.range (S.layout i).output → y j = x j) ∧
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) =
        defectRecordBit (measured x) (.inr q)) ∧
      y ∘ attemptPlacement n rounds extra i ∘ (NativeMarkedKeepLayout.continuation n).record = (selected x).record := by
  let first := NativeTapeTemplate.programCircuit D cap₀ time₀ P₀ w₀
  let second := NativeTapeTemplate.programCircuit C cap₁ time₁ P₁ w₁
  let ψ₀ := runLayered first ψ
  let ψ₁ := runLayered second ψ₀
  let before := NativeWireGather.gatherBasis (S.layout i) y
  let previous (x : Qubits (arenaWidth n rounds extra)) := Steane.replaceBits P₀.work x (fun _ => false)
  have hSwap : NativeWireGather.gatherBasis (S.layout i) before = y := NativeWireGather.gatherBasis_involution _ _
  have hψ₁ : ψ₁ before ≠ 0 := by
    rw [programCircuit, show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..] at hy
    rw [show runLayered (first ++ second) ψ = ψ₁ from List.foldl_append .., ← hSwap,
      S.circuit_apply i ψ₁ before] at hy
    exact hy
  have hView₀ (a : Qubits (arenaWidth n rounds extra)) (ha : ψ₀ a ≠ 0) :
      ψ (previous a) ≠ 0 ∧ (∀ j, j ∉ Set.range P₀.work → a j = previous a j) ∧
      a ∘ markedProgramRecordPorts D P₀ hFit₀ = markedDefectPayloadBits (measured (previous a)) :=
    markedProgramRecord_occupied D P₀ hFit₀ w₀ (markedDefectPayloadBits ∘ measured) hTime₀ hCap₀ ψ
      (fun x hx => (hReady x hx).1) (fun x hx => (hOutput₀ x hx).trans (markedDefectPayload_eq_ofFn _)) a ha
  have hBlank₁ (a : Qubits (arenaWidth n rounds extra)) (ha : ψ₀ a ≠ 0) (j : _) : a (P₁.work j) = false := by
    obtain ⟨hx,hSame,_⟩ := hView₀ a ha
    exact (hSame _ (hWork j)).trans ((hReady (previous a) hx).2.1 j)
  have hValue₁ (a : Qubits (arenaWidth n rounds extra)) (ha : ψ₀ a ≠ 0) :
      f₁ (instantiate (a ∘ P₁.source) w₁) = List.ofFn (selected (previous a)).record := by
    obtain ⟨hx,hSame,_⟩ := hView₀ a ha
    rw [show a ∘ P₁.source = previous a ∘ P₁.source from funext fun j => hSame _ (hSource j)]
    exact hOutput₁ (previous a) hx
  let a := Steane.replaceBits P₁.work before (fun _ => false)
  obtain ⟨ha,hSame₁,hCont⟩ := markedProgramRecord_occupied C P₁ hFit₁ w₁ (fun a => (selected (previous a)).record)
    hTime₁ hCap₁ ψ₀ hBlank₁ hValue₁ before hψ₁
  obtain ⟨hx,hSame₀,hDefect⟩ := hView₀ a ha
  have hReadDefect : before ∘ markedProgramRecordPorts D P₀ hFit₀ = markedDefectPayloadBits (measured (previous a)) := by
    rw [← hDefect]
    funext j
    apply hSame₁
    rintro ⟨v,hv⟩
    exact hWork v ⟨Padded.outputWire D.toTM2ComputableAux cap₀ time₀ (payloadWire cap₀ (Fin.castLE hFit₀ j)),hv.symm⟩
  have hZero (j : Fin 90) : before ((S.layout i).output j) = false :=
    (hSame₁ _ (hDest₁ j)).trans ((hSame₀ _ (hDest₀ j)).trans ((hReady (previous a) hx).2.2 j))
  rw [hPort₀] at hReadDefect
  rw [hPort₁] at hCont
  have hDone := S.gathered_records i before (measured (previous a)) (selected (previous a)) hZero hReadDefect hCont
  dsimp only at hDone
  rw [hSwap] at hDone
  refine ⟨previous a,hx,?_,hDone⟩
  intro j hj₀ hj₁ hj
  exact (NativeWireGather.gatherBasis_outside (S.layout i) y j hj).symm.trans
    ((hSame₁ j hj₁).trans (hSame₀ j hj₀))

/-- The completed format stage gives a deterministic record extension on
any coherent input fiber, including the untouched prover amplitudes. -/
theorem programCircuit_amplitude {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) (word₀ word₁ : Str)
    (hLength₀ : word₀.length = w₀.length) (hLength₁ : word₁.length = w₁.length)
    (hTime₀ : D.time.eval w₀.length ≤ time₀) (hTime₁ : C.time.eval w₁.length ≤ time₁)
    (hCap₀ : w₀.length + time₀ * pushMax D.tm.m ≤ cap₀) (hCap₁ : w₁.length + time₁ * pushMax C.tm.m ≤ cap₁)
    (hWork : ∀ j, P₁.work j ∉ Set.range P₀.work) (hSource : ∀ j, P₁.source j ∉ Set.range P₀.work)
    (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 →
      ((∀ j, x (P₀.work j) = false) ∧ instantiate (x ∘ P₀.source) w₀ = word₀) ∧
      ((∀ j, x (P₁.work j) = false) ∧ instantiate (x ∘ P₁.source) w₁ = word₁)) :
    ∃ s₀ s₁, s₀ ∘ Padded.outputWire D.toTM2ComputableAux cap₀ time₀ = paddedBank cap₀ (f₀ word₀) ∧
      s₁ ∘ Padded.outputWire C.toTM2ComputableAux cap₁ time₁ = paddedBank cap₁ (f₁ word₁) ∧
      ∀ y, let before := NativeWireGather.gatherBasis (S.layout i) y
      runLayered (S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) ψ y =
        if before ∘ P₀.work = s₀ ∧ before ∘ P₁.work = s₁ then
          ψ (Steane.replaceBits P₀.work (Steane.replaceBits P₁.work before (fun _ => false)) (fun _ => false)) else 0 := by
  obtain ⟨s₀, s₁, hOut₀, hOut₁, hRun⟩ := programCircuit_pair_amplitudes D C P₀ P₁ w₀ w₁ word₀ word₁
    hLength₀ hLength₁ hTime₀ hTime₁ hCap₀ hCap₁ hWork hSource ψ hReady
  refine ⟨s₀, s₁, hOut₀, hOut₁, fun y => ?_⟩
  dsimp only
  rw [programCircuit, show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
    runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
    circuit, NativeWireGather.run_circuit]
  exact hRun _

end MarkedFormatterPorts

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedFreshWork


set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

private theorem cvqcPrivate4_blank_embed {m k : ℕ} (e : Fin k ↪ Fin m) (C : Layered k) (j : Fin m) (hj : j ∉ Set.range e)
    (ψ : QState m) (hBlank : ∀ x, x j = true → ψ x = 0) :
    ∀ x, x j = true → runLayered (Steane.embedCircuit e C) ψ x = 0 := by
  intro x hx
  rw [Steane.runEmbedded_apply]
  have hPoint (y : Qubits k) : ψ (Steane.replaceBits e x y) = 0 := by
    apply hBlank
    rw [Steane.replaceBits_outside _ _ _ _ hj, hx]
  rw [funext hPoint, Steane.runLayered_zero]

/-- A native stage preserves a blank basis coordinate outside all mixing targets. -/
theorem runLayered_blank_targets {m : ℕ} (C : Layered m) (j : Fin m)
    (hOff : ∀ l ∈ C, ∀ g ∈ l, historyMixingWire g ≠ some j) (ψ : QState m)
    (hBlank : ∀ x, x j = true → ψ x = 0) : ∀ x, x j = true → runLayered C ψ x = 0 := by
  have hKeep (l : List (Instr m)) (hl : l ∈ C) (g : Instr m) (hg : g ∈ l) (u : Fin m)
      (hu : historyMixingWire g = some u) (x : Qubits m) (b : Bool) : (Function.update x u b) j = x j := by
    apply Function.update_of_ne
    intro he
    subst u
    exact hOff l hl g hg hu
  have hZero : markedHistoryFiber (fun x => x j) true ψ = fun _ => 0 := by
    funext x
    by_cases hx : x j = true <;> simp [markedHistoryFiber, hx, hBlank]
  have hKeep' := runLayered_historyFiber (fun x => x j) true C hKeep ψ
  rw [hZero, Steane.runLayered_zero] at hKeep'
  intro x hx
  have h := congrFun hKeep' x
  simpa only [markedHistoryFiber, hx, if_true] using h

private theorem cvqcPrivate4_laterAux_off_core {n N extra : ℕ} (future : Fin N) (w : Fin (width n))
    (hw : w ∉ Set.range (proverCore n)) : attemptPlacement n N extra future w ∉ Set.range (arenaCore n N extra) := by
  rintro ⟨j, h⟩
  rw [← attemptPlacement_core n N extra future j] at h
  exact hw ⟨j, (attemptPlacement n N extra future).injective h⟩

private theorem cvqcPrivate4_laterAux_off_tail {n N extra : ℕ} (future : Fin N) (w : Fin (width n)) :
    attemptPlacement n N extra future w ∉ Set.range (arenaTail n N extra) := by
  rintro ⟨j, h⟩
  exact arenaTail_off_attempt n N extra future j ⟨w, h.symm⟩

theorem MarkedReplyPorts.placement_off_aux {n N extra : ℕ} {s : RoundStep n} (B : MarkedReplyPorts s extra)
    (future : Fin N) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) :
    attemptPlacement n N extra future w ∉ Set.range (B.placement N) := by
  rintro ⟨j, h⟩
  have hPlace := B.placement_mem_core_or_tail N j
  rw [h] at hPlace
  exact hPlace.elim (cvqcPrivate4_laterAux_off_core future w hw) (cvqcPrivate4_laterAux_off_tail future w)

theorem attemptPlacement_aux_off_other {n N extra : ℕ} {i future : Fin N} (h : i ≠ future)
    (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) :
    attemptPlacement n N extra future w ∉ Set.range (attemptPlacement n N extra i) := by
  rintro ⟨v, hv⟩
  have hV : v ∉ Set.range (proverCore n) := by
    rintro ⟨u, rfl⟩
    rw [attemptPlacement_core] at hv
    exact cvqcPrivate4_laterAux_off_core future w hw ⟨u,hv⟩
  exact attemptPlacement_disjoint_ancillas n N extra i future h v w hV hw hv

/-- The original reply operations and all preceding marked extraction
circuits preserve every unused chart coordinate of the next attempt. The
independent formatting stage only needs to avoid that attempt's fresh bank. -/
theorem MarkedRuntimeAttempt.prefixState_blank_aux {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (future : Fin N) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n))
    (hPrepass : ∀ x, x (attemptPlacement n N extra future w) = true →
      runLayered prepass (zeroState (arenaWidth n N extra)) x = 0)
    (hFormat : ∀ i : Fin N, i.val < future.val → ∀ l ∈ (A i).formatRecord, ∀ g ∈ l,
      historyMixingWire g ≠ some (attemptPlacement n N extra future w))
    (i : ℕ) (hi : i ≤ future.val) :
    ∀ x, x (attemptPlacement n N extra future w) = true → prefixState A prepass i x = 0 := by
  induction i with
  | zero => exact hPrepass
  | succ i ih =>
    have hi' : i < future.val := by omega
    let j : Fin N := ⟨i, hi'.trans future.isLt⟩
    let Q := attemptPlacement n N extra future w
    have hOld : ∀ x, x Q = true → prefixState A prepass i x = 0 := ih hi'.le
    rw [prefixState_succ A prepass i j.isLt, circuit_run]
    let first := (A j).firstPorts.circuit N
    let format := (A j).formatRecord
    let marked := placedCircuit (extra := extra) j (A j).second (A j).anchor
    let second := (A j).secondPorts.circuit N
    change ∀ x, x Q = true → runLayered second (runLayered marked
      (runLayered format (runLayered first (prefixState A prepass i)))) x = 0
    have hFirst : ∀ x, x Q = true → runLayered first (prefixState A prepass i) x = 0 := by
      unfold first MarkedReplyPorts.circuit
      exact cvqcPrivate4_blank_embed ((A j).firstPorts.placement N) _ Q ((A j).firstPorts.placement_off_aux future w hw) _ hOld
    have hFormat' := runLayered_blank_targets format Q (hFormat j hi') _ hFirst
    have hMarkedOff : Q ∉ Set.range (attemptPlacement n N extra j) :=
      attemptPlacement_aux_off_other (fun h => hi'.ne (congrArg Fin.val h)) w hw
    have hMarked : ∀ x, x Q = true → runLayered marked (runLayered format (runLayered first (prefixState A prepass i))) x = 0 := by
      unfold marked placedCircuit
      exact cvqcPrivate4_blank_embed (attemptPlacement n N extra j) _ Q hMarkedOff _ hFormat'
    unfold second MarkedReplyPorts.circuit
    exact cvqcPrivate4_blank_embed ((A j).secondPorts.placement N) _ Q ((A j).secondPorts.placement_off_aux future w hw) _ hMarked

/-- Any formatter confined to its private tail and current chart
preserves all unused coordinates of every later chart. -/
theorem MarkedRuntimeAttempt.prefixState_blank_aux_of_formatPlacement {n N extra : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra))
    (future : Fin N) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n))
    (hPrepass : ∀ x, x (attemptPlacement n N extra future w) = true →
      runLayered prepass (zeroState (arenaWidth n N extra)) x = 0)
    (hFormat : ∀ i : Fin N, ∀ l ∈ (A i).formatRecord, ∀ g ∈ l, ∀ u,
      historyMixingWire g = some u →
        u ∈ Set.range (arenaTail n N extra) ∨ u ∈ Set.range (attemptPlacement n N extra i))
    (i : ℕ) (hi : i ≤ future.val) :
    ∀ x, x (attemptPlacement n N extra future w) = true → prefixState A prepass i x = 0 := by
  apply MarkedRuntimeAttempt.prefixState_blank_aux A prepass future w hw hPrepass _ i hi
  intro j hj l hl g hg hMix
  rcases hFormat j l hl g hg _ hMix with hTail | hCurrent
  · exact cvqcPrivate4_laterAux_off_tail future w hTail
  · exact attemptPlacement_aux_off_other (fun h => hj.ne (congrArg Fin.val h)) w hw hCurrent

/-- The first literal prover reply leaves every local formatter and
extraction coordinate clean whenever it was clean at entry. -/
theorem MarkedRuntimeAttempt.firstReply_blank_aux {n N extra : ℕ}
    (A : MarkedRuntimeAttempt n N extra) (i : Fin N) (w : Fin (width n))
    (hw : w ∉ Set.range (proverCore n)) (ψ : QState (arenaWidth n N extra))
    (hBlank : ∀ x, x (attemptPlacement n N extra i w) = true → ψ x = 0) :
    ∀ x, x (attemptPlacement n N extra i w) = true → runLayered (A.firstPorts.circuit N) ψ x = 0 := by
  unfold MarkedReplyPorts.circuit
  exact cvqcPrivate4_blank_embed (A.firstPorts.placement N) _ _ (A.firstPorts.placement_off_aux i w hw) _ hBlank

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentMarkedArena


set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open NativeTapeTemplate Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem cvqcPrivate5_independentAxisPad_length {n : ℕ} (w : Template n) : (pad w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (pad w).length + 2 = 2 * (w.length + 1)
    omega

private theorem cvqcPrivate5_independentAxisTuple_length {n : ℕ} (w : List (Template n)) :
    (tuple w).length = 2 * (w.map List.length).sum + w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((pad a ++ [Sum.inl false]) ++ tuple w).length = 2 * (a.length + (w.map List.length).sum) + (w.length + 1)
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,cvqcPrivate5_independentAxisPad_length,ih]
    omega

/-- Adding the separate fair field increases the original framed machine
input by two delimiters and four times the width of that field. -/
theorem independentMarkedRuntimeTemplate_length {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) :
    (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh).length =
      (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes).length + 4 * tagSampleBits bits + 2 := by
  simp only [independentMarkedRuntimeTemplate,rspMarkedRuntimeTemplate,cvqcPrivate5_independentAxisTuple_length,
    List.length_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    List.length_append,List.length_ofFn]
  omega

theorem independentMarkedRuntimeTemplate_length_le {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width) (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) :
    (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh).length ≤
      44 * (size + C₀ + d + κ + L + bits + round + modes.length) + 718 := by
  rw [independentMarkedRuntimeTemplate_length]
  have h := rspMarkedRuntimeTemplate_length_le tape budget mark family C₀ d κ L bits round modes
  change _ + 4 * (bits + 19) + 2 ≤ _
  omega

/-- A concrete bounded-stack machine writes the original outgoing
message bank from the independent-field template. The code and private
mode still enter through the existing protected source wires. -/
theorem independentMarkedRuntimeMessage_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (tape : Fin size ↪ Fin width) (budget mark : Fin width)
        (family : Fin 121 → Fin width) (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode)
        (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (selected : Option SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        x budget = decide (prior < d) → (∀ i, x (family i) = decide (sourceDefectFamilyIndex selected = i)) →
        f (instantiate x (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh)) =
          independentMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes (List.ofFn (x ∘ tape))
            reference (x mark) selected (x ∘ fresh) := by
  obtain ⟨f,⟨M⟩,h⟩ := independentMarkedRuntimeMessage_polytime hS reference
  refine ⟨f,M,?_⟩
  intro size width tape budget mark family C₀ d κ L bits round prior modes fresh x selected hC hd hK hBudget hFamily
  rw [independentMarkedRuntimeTemplate_instantiate tape budget mark family C₀ d κ L bits round prior modes fresh x
    selected hBudget hFamily]
  exact h C₀ d κ L bits round prior modes (List.ofFn (x ∘ tape)) (x mark) selected (x ∘ fresh) hC hd hK

/-- The physical padded program preserves every wire outside its own
work bank, including the private auxiliary axes, and emits the exact
public message used by the next prover response. -/
theorem independentMarkedRuntimeMessageCircuit_basis {f : Str → Str} {S : QFHEScheme} {size width m : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (tape : Fin size ↪ Fin width) (budget mark : Fin width) (family : Fin 121 → Fin width)
    (cap t C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode) (fresh : Fin (tagSampleBits bits) ↪ Fin width)
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (reference : Question 9) (x : Qubits m) (selected : Option SourceDefectFamily)
    (hMessage : f (instantiate (x ∘ P.source)
        (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh)) =
      independentMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
        (List.ofFn (x ∘ P.source ∘ tape)) reference (x (P.source mark)) selected (x ∘ P.source ∘ fresh))
    (hZero : ∀ j, x (P.work j) = false)
    (hTime : M.time.eval (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh).length ≤ t)
    (hCap : (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh).length +
      t * pushMax M.tm.m ≤ cap) :
    let template := independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh
    ∃ y, runLayered (programCircuit M cap t P template) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range P.work → y j = x j) ∧
      y ∘ (Padded.outputWire M.toTM2ComputableAux cap t).trans P.work = paddedBank cap
        (independentMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
          (List.ofFn (x ∘ P.source ∘ tape)) reference (x (P.source mark)) selected (x ∘ P.source ∘ fresh)) := by
  obtain ⟨z,hz,hOut⟩ := programCircuit_basis M cap t P _ x hZero hTime hCap
  refine ⟨Steane.replaceBits P.work x z,hz,fun j hj => Steane.replaceBits_outside _ _ _ _ hj,?_⟩
  have hRead : Steane.replaceBits P.work x z ∘ (Padded.outputWire M.toTM2ComputableAux cap t).trans P.work =
      z ∘ Padded.outputWire M.toTM2ComputableAux cap t := by
    funext j
    exact Steane.replaceBits_inside P.work x z (Padded.outputWire M.toTM2ComputableAux cap t j)
  rw [hRead,hOut,hMessage]

/-- The formatter reuses the same protected first-message input and
adds the actual raw response and the verifier's decoding code. -/
def independentMarkedDiagnosisTemplate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width) (C₀ d κ L bits i : ℕ)
    (modes : List RSPComputationMode) (fresh : Fin (tagSampleBits bits) ↪ Fin width)
    (code : Str) (raw : Template width) : Template width :=
  tuple [independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits (2*i) modes fresh,literal code,raw]

/-- The bounded-stack formatter writes the exact thirty-six bits
consumed by the marked G/B dispatcher on a kept attempt. Its private
input contains the same auxiliary field as the first message. -/
theorem independentMarkedDiagnosis_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (tape : Fin size ↪ Fin width) (budget mark : Fin width)
        (family : Fin 121 → Fin width) (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode)
        (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (selected : Option SourceDefectFamily)
        (code : Str) (raw : Template width) (W : SourceAxisRequest),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        x budget = decide (prior < d) → (∀ j, x (family j) = decide (sourceDefectFamilyIndex selected = j)) →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ tape))
        let A := rspIndexedRequest C₀ d modes coins i
        A = .prepare W →
        let a := sampleRSPTagAxes bits (x ∘ fresh)
        let policy := sourceSubstitution prior d (x mark) selected
        let msg := independentMarkedFirstPacket A reference policy a (coins i)
        let lab := decodeFirstReply S (S.gen κ L (List.ofFn (coins i).keygen)).1 code msg (instantiate x raw)
        f (instantiate x (independentMarkedDiagnosisTemplate tape budget mark family C₀ d κ L bits i modes fresh code raw)) =
          markedDefectPayload (independentMarkedAxes (markedPreparationChoice policy) W a,markedDefectLabels lab) := by
  obtain ⟨compile,hCompile,h⟩ := independentMarkedRuntimeDiagnosis_payload hS reference
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨body,hBody,hB⟩ := tupField_polytime (1 : Fin 2)
  let args (w : Str) := tup [body (field 0 w),field 1 w,field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [body ∘ field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hBody.comp (hField 0)
    · exact hField 1
    · exact hField 2
  obtain ⟨M⟩ := hCompile.comp hArgs
  refine ⟨compile ∘ args,M,?_⟩
  intro size width tape budget mark family C₀ d κ L bits i prior modes fresh x selected code raw W hC hd hK hBudget hFamily coins A hA a policy msg lab
  let original := independentMarkedRuntimeInput C₀ d κ L bits i prior modes (List.ofFn (x ∘ tape))
    (x mark) selected (x ∘ fresh)
  let word := instantiate x (independentMarkedDiagnosisTemplate tape budget mark family C₀ d κ L bits i modes fresh code raw)
  have hRead : word = tup [tup [unary 0,original],code,instantiate x raw] := by
    dsimp only [word,independentMarkedDiagnosisTemplate]
    simp only [instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal]
    rw [independentMarkedRuntimeTemplate_instantiate tape budget mark family C₀ d κ L bits (2*i) prior modes fresh x selected
      hBudget hFamily]
    have hi : 2*i/2 = i := Nat.mul_div_cancel_left i (by decide)
    have hv : 2*i % 2 = 0 := by omega
    rw [hi,hv]
  have hFields (j : Fin 3) : field j word = (![tup [unary 0,original],code,instantiate x raw] : Fin 3 → Str) j := by
    rw [hRead]
    exact hF j ![tup [unary 0,original],code,instantiate x raw]
  have hBodyVal : body (tup [unary 0,original]) = original := hB ![unary 0,original]
  have hArgsVal : args word = tup [original,code,instantiate x raw] := by
    simp only [args,hFields]
    change tup [body (tup [unary 0,original]),code,instantiate x raw] = _
    rw [hBodyVal]
  change compile (args word) = _
  rw [hArgsVal]
  exact h C₀ d κ L bits i prior modes (List.ofFn (x ∘ tape)) code (instantiate x raw) (x mark)
    selected (x ∘ fresh) W hC hd hK hA

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedMeasuredHistory


set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout
open scoped Classical Matrix

private theorem cvqcPrivate6_embed_historyFiber {m k : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (e : Fin k ↪ Fin m) (program : Layered k)
    (hRead : ∀ x y, read (Steane.replaceBits e x y) = read x) (ψ : QState m) :
    markedHistoryFiber read h (runLayered (Steane.embedCircuit e program) ψ) =
      runLayered (Steane.embedCircuit e program) (markedHistoryFiber read h ψ) := by
  funext x
  by_cases hx : read x = h
  · unfold markedHistoryFiber
    rw [if_pos hx,Steane.runEmbedded_apply,Steane.runEmbedded_apply]
    congr 1
    funext y
    rw [hRead,if_pos hx]
  · unfold markedHistoryFiber
    rw [if_neg hx,Steane.runEmbedded_apply]
    simp only [hRead,if_neg hx,Steane.runLayered_zero]

/-- The physical state immediately before the original second reply. -/
noncomputable def beforeSecond {n N extra : ℕ} (A : MarkedRuntimeAttempt n N extra) (i : Fin N)
    (ψ : QState (arenaWidth n N extra)) : QState (arenaWidth n N extra) :=
  runLayered (placedCircuit (extra := extra) i A.second A.anchor)
    (runLayered A.formatRecord (runLayered (A.firstPorts.circuit N) ψ))

/-- All operations between the prepared input and the second original
reply commute with projecting a protected external register. -/
theorem beforeSecond_historyFiber {n N extra : ℕ} {W H : Type*} [DecidableEq H]
    (A : MarkedRuntimeAttempt n N extra) (i : Fin N) (wire : W → Fin (arenaWidth n N extra))
    (read : (W → Bool) → H) (h : H)
    (hFirst : ∀ j, wire j ∉ Set.range (A.firstPorts.placement N))
    (hKeep : ∀ j, wire j ∉ Set.range (attemptPlacement n N extra i))
    (hFormat : ∀ l ∈ A.formatRecord, ∀ g ∈ l, ∀ u,
      historyMixingWire g = some u → ∀ j, wire j ≠ u) (ψ : QState (arenaWidth n N extra)) :
    let inspect (x : Qubits (arenaWidth n N extra)) := read (x ∘ wire)
    markedHistoryFiber inspect h (A.beforeSecond i ψ) = A.beforeSecond i (markedHistoryFiber inspect h ψ) := by
  intro inspect
  have hOff {k : ℕ} (e : Fin k ↪ Fin (arenaWidth n N extra)) (he : ∀ j, wire j ∉ Set.range e)
      (x : Qubits (arenaWidth n N extra)) (y : Qubits k) : inspect (Steane.replaceBits e x y) = inspect x := by
    apply congrArg read
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (he j)
  have hFmt (l : List (Instr (arenaWidth n N extra))) (hl : l ∈ A.formatRecord)
      (g : Instr (arenaWidth n N extra)) (hg : g ∈ l) (u : Fin (arenaWidth n N extra))
      (hu : historyMixingWire g = some u) (x : Qubits (arenaWidth n N extra)) (b : Bool) :
      inspect (Function.update x u b) = inspect x := by
    apply congrArg read
    funext j
    exact Function.update_of_ne (hFormat l hl g hg u hu j) b x
  unfold beforeSecond MarkedReplyPorts.circuit placedCircuit
  rw [cvqcPrivate6_embed_historyFiber inspect h _ _ (hOff _ hKeep),
    runLayered_historyFiber inspect h _ hFmt,
    cvqcPrivate6_embed_historyFiber inspect h _ _ (hOff _ hFirst)]

/-- The actual four-stage marked operation commutes with measuring any
older protected record. The original first/second reply banks and the
fresh local attempt register are disjoint from that record. Formatting
may read it as a control. -/
theorem circuit_historyFiber {n N extra : ℕ} {W H : Type*} [DecidableEq H]
    (A : MarkedRuntimeAttempt n N extra) (i : Fin N) (wire : W → Fin (arenaWidth n N extra))
    (read : (W → Bool) → H) (h : H)
    (hFirst : ∀ j, wire j ∉ Set.range (A.firstPorts.placement N))
    (hSecond : ∀ j, wire j ∉ Set.range (A.secondPorts.placement N))
    (hKeep : ∀ j, wire j ∉ Set.range (attemptPlacement n N extra i))
    (hFormat : ∀ l ∈ A.formatRecord, ∀ g ∈ l, ∀ u,
      historyMixingWire g = some u → ∀ j, wire j ≠ u) (ψ : QState (arenaWidth n N extra)) :
    let inspect (x : Qubits (arenaWidth n N extra)) := read (x ∘ wire)
    markedHistoryFiber inspect h (runLayered (A.circuit i) ψ) =
      runLayered (A.circuit i) (markedHistoryFiber inspect h ψ) := by
  intro inspect
  rw [circuit_run,circuit_run]
  change markedHistoryFiber inspect h (runLayered (A.secondPorts.circuit N) (A.beforeSecond i ψ)) =
    runLayered (A.secondPorts.circuit N) (A.beforeSecond i (markedHistoryFiber inspect h ψ))
  unfold MarkedReplyPorts.circuit
  have hOff (x : Qubits (arenaWidth n N extra)) (y : Qubits (n + A.secondPorts.tapeWidth + A.second.outW.length)) :
      inspect (Steane.replaceBits (A.secondPorts.placement N) x y) = inspect x := by
    apply congrArg read
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (hSecond j)
  rw [cvqcPrivate6_embed_historyFiber inspect h _ _ hOff, beforeSecond_historyFiber A i wire read h hFirst hKeep hFormat ψ]

/-- The branch amplitude from projecting the actual attempt readout
immediately after each native operation. The requested history is
fixed on both sides of a later density term. -/
noncomputable def measuredHistoryState {n N extra : ℕ} {H : Type*} [DecidableEq H]
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra))
    (read : ℕ → Qubits (arenaWidth n N extra) → H) (record : ℕ → H) :
    ℕ → QState (arenaWidth n N extra)
  | 0 => prefixState A prepass 0
  | i+1 => if hi : i < N then markedHistoryFiber (read i) (record i)
      (runLayered ((A ⟨i,hi⟩).circuit ⟨i,hi⟩) (measuredHistoryState A prepass read record i))
    else 0

/-- When each physical stage preserves older measured fibers, iterative
projection and deferred measurement of the complete protected transcript have the
same physical state. This equality includes every live quantum wire. -/
theorem measuredHistoryState_eq_fiber_of_commutation {n N extra : ℕ} {H : Type*} [DecidableEq H]
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra))
    (read : ℕ → Qubits (arenaWidth n N extra) → H) (record : ℕ → H)
    (hStage : ∀ (i : Fin N) k, k < i.val → ∀ φ,
      markedHistoryFiber (read k) (record k) (runLayered ((A i).circuit i) φ) =
        runLayered ((A i).circuit i) (markedHistoryFiber (read k) (record k) φ))
    (count : ℕ) (hCount : count ≤ N) :
    measuredHistoryState A prepass read record count =
      markedHistoryFiber (fun x => (List.range count).map (fun k => read k x)) ((List.range count).map record)
        (prefixState A prepass count) := by
  induction count with
  | zero =>
    funext x
    simp only [measuredHistoryState,markedHistoryFiber,List.range_zero,List.map_nil,if_true]
  | succ count ih =>
    have hi : count < N := Nat.lt_of_succ_le hCount
    let i : Fin N := ⟨count,hi⟩
    have hOld := ih hi.le
    let earlier (x : Qubits (arenaWidth n N extra)) := (List.range count).map (fun k => read k x)
    let old := (List.range count).map record
    let C := (A i).circuit i
    have hInter (ks : List ℕ) (hks : ∀ k ∈ ks, k < i.val) (φ : QState (arenaWidth n N extra)) :
        markedHistoryFiber (fun x => ks.map (fun k => read k x)) (ks.map record) (runLayered C φ) =
          runLayered C (markedHistoryFiber (fun x => ks.map (fun k => read k x)) (ks.map record) φ) := by
      induction ks generalizing φ with
      | nil =>
        have hEmpty (χ : QState (arenaWidth n N extra)) :
            markedHistoryFiber (fun _ => ([] : List H)) [] χ = χ := by
          funext x
          simp [markedHistoryFiber]
        simp only [List.map_nil,hEmpty]
      | cons k ks ih =>
        have hTail : ∀ j ∈ ks, j < i.val := fun j hj => hks j (List.mem_cons_of_mem _ hj)
        have hHead := hStage i k (hks k (List.mem_cons_self ..))
        have hCons (χ : QState (arenaWidth n N extra)) :
            markedHistoryFiber (fun x => (k::ks).map (fun j => read j x)) ((k::ks).map record) χ =
              markedHistoryFiber (read k) (record k)
                (markedHistoryFiber (fun x => ks.map (fun j => read j x)) (ks.map record) χ) := by
          funext x
          simp only [markedHistoryFiber,List.map_cons,List.cons.injEq,ite_and]
        rw [hCons, ih hTail, hHead, ← hCons]
    simp only [measuredHistoryState,dif_pos hi]
    rw [hOld, ← hInter (List.range count) (fun _ hk => List.mem_range.mp hk),
      prefixState_succ A prepass count hi]
    funext x
    simp only [markedHistoryFiber,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    have hLists : earlier x ++ [read count x] = old ++ [record count] ↔
        earlier x = old ∧ read count x = record count := by
      constructor
      · intro eq
        have rev := congrArg List.reverse eq
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons.injEq] at rev
        exact ⟨List.reverse_inj.mp rev.2,rev.1⟩
      · rintro ⟨hp,hr⟩
        rw [hp,hr]
    change (if read count x = record count then if earlier x = old then _ else 0 else 0) =
      if earlier x ++ [read count x] = old ++ [record count] then _ else 0
    simp only [hLists,ite_and]
    by_cases hp : earlier x = old <;> by_cases hr : read count x = record count <;> simp [C,i,hp,hr]


/-- On the checked record-isolated arena, iterative raw projection and
deferred measurement of the complete protected transcript have the
same physical state. This equality includes every live quantum wire. -/
theorem measuredHistoryState_eq_fiber {n N extra : ℕ} {H : Type*} [DecidableEq H]
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra))
    (read : ℕ → Qubits (arenaWidth n N extra) → H) (record : ℕ → H)
    (hStage : ∀ (i : Fin N) k, k < i.val → ∀ l ∈ (A i).circuit i, ∀ g ∈ l, ∀ j,
      historyMixingWire g = some j → ∀ x b, read k (Function.update x j b) = read k x)
    (count : ℕ) (hCount : count ≤ N) :
    measuredHistoryState A prepass read record count =
      markedHistoryFiber (fun x => (List.range count).map (fun k => read k x)) ((List.range count).map record)
        (prefixState A prepass count) := by
  apply measuredHistoryState_eq_fiber_of_commutation A prepass read record _ count hCount
  intro i k hk φ
  exact runLayered_historyFiber (read k) (record k) _ (hStage i k hk) φ

end QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentMarkedStatic


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate Turing HonestSourceEval UnaryTupleArithmetic

/-- All source requests are determined by the original private tape,
the presampled marked choices, and the independent auxiliary axes. -/
def independentMarkedStaticMessage (S : QFHEScheme) (κ L bits C₀ d round : ℕ)
    (modes : List RSPComputationMode) (original : Str) (reference : Question 9)
    (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)) : Str :=
  let i := round / 2
  let coins := fun j => rspAttemptCoinsAt S κ L bits j original
  let A := rspIndexedRequest C₀ d modes coins i
  let policy := aux.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i)
  if round % 2 = 0 then independentMarkedFirstPacket A reference policy (sampleRSPTagAxes bits fresh) (coins i)
    else A.secondMessage

def independentMarkedStaticInput (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (original : Str) (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)) : Str :=
  tup [rspIndexedMarkedStaticInput C₀ d κ L bits round modes original aux,List.ofFn fresh]

/-- Select the same mark and family as the runtime verifier, then keep the
new auxiliary axes as a separate input field for both downstream machines. -/
theorem independentMarkedStaticPacking_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (original : Str)
        (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let i := round / 2
        let k := rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j original) i
        let prior := if k < modes.length then SourceCounters.tapeCount aux.marks k else d
        f (independentMarkedStaticInput C₀ d κ L bits round modes original aux fresh) =
          tup [unary (round % 2), independentMarkedRuntimeInput C₀ d κ L bits i prior modes original
            (SourceCounters.nextTapeMark aux.marks k) (aux.familyAt k) fresh] := by
  obtain ⟨pack,hPack,hPacked⟩ := rspIndexedMarkedStaticPacking_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let selected := pack ∘ field 0
  let phase := field 0 ∘ selected
  let args := field 1 ∘ selected
  let indexed := field 0 ∘ args
  let policy := field 1 ∘ args
  let assemble (w : Str) := tup [phase w,tup [indexed w,policy w,field 1 w]]
  have hSelected := hPack.comp (hField 0)
  have hArgs := (hField 1).comp hSelected
  have hInner : PolyTimeComputable (fun w => tup [indexed w,policy w,field 1 w]) := by
    apply tuple_polytime [indexed,policy,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (hField 0).comp hArgs
    · exact (hField 1).comp hArgs
    · exact hField 1
  refine ⟨assemble,((hField 0).comp hSelected).tup2 hInner,?_⟩
  intro C₀ d κ L bits round modes original aux fresh hC hd hK i k prior
  let mark := SourceCounters.nextTapeMark aux.marks k
  let fam := aux.familyAt k
  let old := rspIndexedMarkedStaticInput C₀ d κ L bits round modes original aux
  let w := independentMarkedStaticInput C₀ d κ L bits round modes original aux fresh
  let arg := rspMarkedRuntimeInput C₀ d κ L bits i prior modes original mark fam
  have hOld : field 0 w = old := hF 0 ![old,List.ofFn fresh]
  have hFresh : field 1 w = List.ofFn fresh := hF 1 ![old,List.ofFn fresh]
  have hSel : selected w = tup [unary (round%2),arg] := by
    change pack (field 0 w) = _
    rw [hOld]
    exact hPacked C₀ d κ L bits round modes original aux hC hd hK
  have hPhase : phase w = unary (round%2) := by
    show field 0 (selected w) = _
    rw [hSel]
    exact hF 0 ![unary (round%2),arg]
  have hArg : args w = arg := by
    show field 1 (selected w) = _
    rw [hSel]
    exact hF 1 ![unary (round%2),arg]
  have hIndexed : indexed w = rspIndexedRequestInput C₀ d κ L bits i modes original := by
    show field 0 (args w) = _
    rw [hArg]
    exact hF 0 ![rspIndexedRequestInput C₀ d κ L bits i modes original,rspMarkedPolicyWord prior d mark fam]
  have hPolicy : policy w = rspMarkedPolicyWord prior d mark fam := by
    show field 1 (args w) = _
    rw [hArg]
    exact hF 1 ![rspIndexedRequestInput C₀ d κ L bits i modes original,rspMarkedPolicyWord prior d mark fam]
  change assemble w = _
  simp only [assemble,hPhase,hIndexed,hPolicy,hFresh,independentMarkedRuntimeInput,i,mark,fam]

/-- The corrected source experiment's entire original message schedule
can be generated before its first native prover response. This schedule
preserves the opaque QFHE question sent on each literal first reply. -/
theorem independentMarkedStaticMessage_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (original : Str)
        (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (independentMarkedStaticInput C₀ d κ L bits round modes original aux fresh) =
          independentMarkedStaticMessage S κ L bits C₀ d round modes original reference aux fresh := by
  obtain ⟨pack,hPack,hPacked⟩ := independentMarkedStaticPacking_polytime hS
  obtain ⟨emit,hEmit,hEmitEq⟩ := independentMarkedRuntimeMessage_polytime hS reference
  refine ⟨emit ∘ pack,hEmit.comp hPack,?_⟩
  intro C₀ d κ L bits round modes original aux fresh hC hd hK
  change emit (pack (independentMarkedStaticInput C₀ d κ L bits round modes original aux fresh)) = _
  rw [hPacked C₀ d κ L bits round modes original aux fresh hC hd hK,hEmitEq _ _ _ _ _ _ _ _ _ _ _ _ hC hd hK]
  simp only [independentMarkedRuntimeMessage,independentMarkedStaticMessage,aux.substitution_eq_static]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedMessagePorts


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMarkedKeepLayout NativeTapeTemplate
open NativePacket (coreWire packetWire)
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem cvqcPrivate8_replyCore_ne_packet (m p : ℕ) (i : Fin m) (j : Fin p) : coreWire m p i ≠ packetWire m p j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = m + j.val at hv
  omega

/-- A private message program's work bank, the original loader scratch,
and the raw reply occupy disjoint regions of the reserved slot. -/
abbrev programSlotWidth {n : ℕ} (step : RoundStep n) (work : ℕ) := work + (step.inW.length + 4) + step.outW.length

/-- The original ordered input ports receive precisely the padded prefix
of the real machine output. Repeated prover input addresses remain part
of the original grouped loader. -/
noncomputable def ofProgram {n extra cap time : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) : MarkedReplyPorts step extra :=
  let W := Padded.width M.toTM2ComputableAux cap time
  let s := step.inW.length
  let r := step.outW.length
  { tapeWidth := W + (s+4)
    tape := (coreWire (W+(s+4)) r).trans slot
    report := (packetWire (W+(s+4)) r).trans slot
    disjoint := fun i j h => cvqcPrivate8_replyCore_ne_packet (W+(s+4)) r i j (slot.injective h)
    bank := { input := (Fin.castLEEmb hWidth).trans ((Padded.outputWire M.toTM2ComputableAux cap time).trans (coreWire W (s+4)))
              scratch := packetWire W (s+4)
              apart := fun _i j => cvqcPrivate8_replyCore_ne_packet W (s+4) _ j } }

/-- The physical program is installed exactly on the work portion of the
runtime reply tape, outside both its loader scratch and raw report bank. -/
noncomputable def programWorkPlacement {n rounds extra cap time : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) :
    Fin (Padded.width M.toTM2ComputableAux cap time) ↪ Fin (arenaWidth n rounds extra) :=
  let W := Padded.width M.toTM2ComputableAux cap time
  (coreWire W (step.inW.length+4)).trans ((ofProgram step M slot hWidth).tape.trans (arenaTail n rounds extra))

theorem ofProgram_bank_input {n rounds extra cap time : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) (state : Qubits (arenaWidth n rounds extra)) (msg : Str)
    (hOutput : state ∘ (Padded.outputWire M.toTM2ComputableAux cap time).trans
      (programWorkPlacement (rounds := rounds) step M slot hWidth) = paddedBank cap msg) :
    let ports := ofProgram step M slot hWidth
    let tape := state ∘ arenaTail n rounds extra ∘ ports.tape
    ∀ j, tape (ports.bank.input j) = (padEnc msg).getD j.val false := by
  intro ports tape j
  exact congrFun hOutput (Fin.castLE hWidth j)

/-- Loading the machine output cannot overwrite its own control tape or
its future raw response bank. -/
theorem ofProgram_work_off_scratch_report {n rounds extra cap time : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) :
    let ports := ofProgram step M slot hWidth
    let work := programWorkPlacement (rounds := rounds) step M slot hWidth
    (∀ j, arenaTail n rounds extra (ports.tape (ports.bank.scratch j)) ∉ Set.range work) ∧
      (∀ j, arenaTail n rounds extra (ports.report j) ∉ Set.range work) := by
  intro ports work
  constructor
  · intro j h
    rcases h with ⟨i,hi⟩
    exact cvqcPrivate8_replyCore_ne_packet _ _ i j (ports.tape.injective ((arenaTail n rounds extra).injective hi))
  · intro j h
    rcases h with ⟨i,hi⟩
    exact ports.disjoint _ _ ((arenaTail n rounds extra).injective hi)

/-- A native machine emitting a marked source message supplies the exact
input bank of the unchanged scheduled prover reply. The construction uses
the original plaintext-independent padding and ordered raw output ports. -/
theorem programMessage_basis {n rounds extra cap time source : ℕ} {f : Str → Str} (step : RoundStep n)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (slot : Fin (programSlotWidth step (Padded.width M.toTM2ComputableAux cap time)) ↪ Fin extra)
    (hWidth : step.inW.length ≤ 2 * cap) (P : ProgramLayout (arenaWidth n rounds extra) source (Padded.width M.toTM2ComputableAux cap time))
    (word : Template source) (state : Qubits (arenaWidth n rounds extra)) (msg : Str)
    (hWork : P.work = programWorkPlacement (rounds := rounds) step M slot hWidth)
    (hMsg : f (instantiate (state ∘ P.source) word) = msg)
    (hZero : ∀ j, state (P.work j) = false) (hTime : M.time.eval word.length ≤ time)
    (hCap : word.length + time * pushMax M.tm.m ≤ cap) :
    let ports := ofProgram step M slot hWidth
    ∃ final, runLayered (programCircuit M cap time P word) (basisAmplitudes state) = basisAmplitudes final ∧
      (∀ j, (final ∘ arenaTail n rounds extra ∘ ports.tape) (ports.bank.input j) = (padEnc msg).getD j.val false) ∧
      (∀ j, final (arenaTail n rounds extra (ports.tape (ports.bank.scratch j))) =
        state (arenaTail n rounds extra (ports.tape (ports.bank.scratch j)))) ∧
      (∀ j, final (arenaTail n rounds extra (ports.report j)) = state (arenaTail n rounds extra (ports.report j))) := by
  intro ports
  obtain ⟨z,hRun,hOut⟩ := programCircuit_basis M cap time P word state hZero hTime hCap
  let final := Steane.replaceBits P.work state z
  have hPorts : final ∘ (Padded.outputWire M.toTM2ComputableAux cap time).trans P.work = paddedBank cap msg := by
    have hRead : final ∘ (Padded.outputWire M.toTM2ComputableAux cap time).trans P.work =
        z ∘ Padded.outputWire M.toTM2ComputableAux cap time := by
      funext j
      exact Steane.replaceBits_inside _ _ _ _
    rw [hRead,hOut,hMsg]
  rw [hWork] at hPorts
  refine ⟨final,hRun,ofProgram_bank_input step M slot hWidth final msg hPorts,?_,?_⟩
  · intro j
    apply Steane.replaceBits_outside
    rw [hWork]
    exact (ofProgram_work_off_scratch_report (rounds := rounds) step M slot hWidth).1 j
  · intro j
    apply Steane.replaceBits_outside
    rw [hWork]
    exact (ofProgram_work_off_scratch_report (rounds := rounds) step M slot hWidth).2 j

/-- The two reply banks per attempt have product-bounded width even
when the submitted prover skips a step or repeats input destinations. -/
theorem originalStep_size_le (P : Prover) (i : ℕ) :
    let s := markedOriginalStep P i
    s.inW.length + numInstr s.circ + s.outW.length ≤ P.size := by
  cases hs : P.steps[i]? with
  | none =>
    simp only [markedOriginalStep,hs,Option.getD_none,List.length_nil,numInstr,List.map_nil,List.sum_nil,Nat.zero_add]
    exact Nat.zero_le _
  | some s =>
    let cost (t : RoundStep P.n) := t.inW.length + numInstr t.circ + t.outW.length
    have hStep : cost s ≤ (P.steps.map cost).sum := List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hs))
    rw [markedOriginalStep_present P i s hs]
    exact hStep.trans (Nat.le_add_left _ _)

private def cvqcPrivate8_scheduleSlot (base slots stride len : ℕ) (i : Fin slots) (hLen : len ≤ stride) :
    Fin len ↪ Fin (base + slots*stride) where
  toFun j := ⟨base + stride*i.val + j.val,by
    have hEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ,Nat.mul_comm stride slots] at hEnd
    have hj := j.isLt
    omega⟩
  inj' := fun a b h => Fin.ext (by have hs := congrArg Fin.val h; dsimp only at hs; omega)

private theorem cvqcPrivate8_scheduleSlot_disjoint (base slots stride len other : ℕ) (i j : Fin slots)
    (hLen : len ≤ stride) (hOther : other ≤ stride) (h : i ≠ j) (u : Fin len) (v : Fin other) :
    cvqcPrivate8_scheduleSlot base slots stride len i hLen u ≠ cvqcPrivate8_scheduleSlot base slots stride other j hOther v := by
  intro he
  have hv : base + stride*i.val + u.val = base + stride*j.val + v.val := congrArg Fin.val he
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hij | hji
  · have hEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hij)
    rw [Nat.mul_succ] at hEnd
    have hu := u.isLt
    omega
  · have hEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hji)
    rw [Nat.mul_succ] at hEnd
    have hv' := v.isLt
    omega

/-- The chronological reply number is its original prover step index. -/
def scheduledStepIndex {rounds : ℕ} (i : Fin rounds) (second : Bool) : Fin (2*rounds) :=
  ⟨2*i.val+second.toNat,by
    cases second
    · simp only [Bool.toNat_false,Nat.add_zero]
      omega
    · simp only [Bool.toNat_true]
      omega⟩

theorem scheduledStepIndex_injective {rounds : ℕ} :
    Function.Injective (fun p : Fin rounds × Bool => scheduledStepIndex p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hv : 2*i.val+a.toNat = 2*j.val+b.toNat := congrArg Fin.val h
  have hAttempt : i.val = j.val := by
    cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at hv <;> omega
  have hSecond : a = b := by
    cases a <;> cases b <;> try rfl
    all_goals simp only [Bool.toNat_false,Bool.toNat_true] at hv; omega
  exact Prod.ext (Fin.ext hAttempt) hSecond

private theorem cvqcPrivate8_programSlotWidth_fit (P : Prover) (work i : ℕ) :
    programSlotWidth (markedOriginalStep P i) work ≤ work+P.size+4 := by
  have h := originalStep_size_le P i
  change work+((markedOriginalStep P i).inW.length+4)+(markedOriginalStep P i).outW.length ≤ _
  dsimp only at h
  omega

private def cvqcPrivate8_scheduledRawProgramSlot (P : Prover) (base work : ℕ) {jobs : ℕ} (i : Fin jobs) :
    Fin (programSlotWidth (markedOriginalStep P i.val) work) ↪ Fin (base + jobs*(work+P.size+4)) :=
  cvqcPrivate8_scheduleSlot base _ _ _ i (cvqcPrivate8_programSlotWidth_fit P work i.val)

/-- Place all independent message programs, loaders and raw replies at
fixed disjoint offsets. The prefix region can hold the original fair
tape, independent forced-axis tape and private formatting programs. -/
def scheduledProgramSlot (P : Prover) (base work : ℕ) {rounds : ℕ} (i : Fin rounds) (second : Bool) :
    Fin (programSlotWidth (markedOriginalStep P (2*i.val+second.toNat)) work) ↪
      Fin (base + (2*rounds)*(work+P.size+4)) :=
  cvqcPrivate8_scheduledRawProgramSlot P base work (scheduledStepIndex i second)

theorem scheduledProgramSlot_disjoint (P : Prover) (base work : ℕ) {rounds : ℕ} (i j : Fin rounds)
    (a b : Bool) (h : (i,a) ≠ (j,b))
    (u : Fin (programSlotWidth (markedOriginalStep P (2*i.val+a.toNat)) work))
    (v : Fin (programSlotWidth (markedOriginalStep P (2*j.val+b.toNat)) work)) :
    scheduledProgramSlot P base work i a u ≠ scheduledProgramSlot P base work j b v :=
  cvqcPrivate8_scheduleSlot_disjoint _ _ _ _ _ _ _ (cvqcPrivate8_programSlotWidth_fit P work _) (cvqcPrivate8_programSlotWidth_fit P work _)
    (fun he => h (scheduledStepIndex_injective he)) u v

/-- The placed reply slot never targets the private base bank. -/
theorem scheduledProgramSlot_afterPrefix (P : Prover) (base work : ℕ) {rounds : ℕ} (i : Fin rounds) (b : Bool)
    (u : Fin (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat)) work)) :
    base ≤ (scheduledProgramSlot P base work i b u).val := by
  change base ≤ base + (work+P.size+4)*(2*i.val+b.toNat) + u.val
  omega

/-- Assemble the two message programs of every attempt against their
literal original prover indices. All programs read the same private
prepass region and use disjoint work, loader, and reply registers. -/
noncomputable def scheduledMessageLayout {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hCap : P.size ≤ 2*cap) :
    let work := Padded.width M.toTM2ComputableAux cap time
    ProgramListLayout (arenaWidth P.n rounds (base + (2*rounds)*(work+P.size+4))) base (2*rounds) work :=
  let work := Padded.width M.toTM2ComputableAux cap time
  let tail := arenaTail P.n rounds (base + (2*rounds)*(work+P.size+4))
  let source := (coreWire base ((2*rounds)*(work+P.size+4))).trans tail
  let fit (i : Fin (2*rounds)) : (markedOriginalStep P i.val).inW.length ≤ 2*cap :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((originalStep_size_le P i.val).trans hCap))
  let workspace (i : Fin (2*rounds)) := programWorkPlacement (rounds := rounds) (markedOriginalStep P i.val) M
    (cvqcPrivate8_scheduledRawProgramSlot P base work i) (fit i)
  { source := source
    workspace := ⟨fun p => workspace p.1 p.2,by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      by_cases hij : i = j
      · subst j
        exact Prod.ext rfl ((workspace i).injective h)
      · exfalso
        apply cvqcPrivate8_scheduleSlot_disjoint base (2*rounds) (work+P.size+4) _ _ i j
          (cvqcPrivate8_programSlotWidth_fit P work i.val) (cvqcPrivate8_programSlotWidth_fit P work j.val) hij
          (coreWire _ _ (coreWire _ _ u)) (coreWire _ _ (coreWire _ _ v))
        exact tail.injective h⟩
    disjoint := by
      intro i j h
      have hd := tail.injective h
      have hv := congrArg Fin.val hd
      change i.val = base + (work+P.size+4)*j.1.val +
        (coreWire _ _ (coreWire _ _ j.2) : Fin (programSlotWidth (markedOriginalStep P j.1.val) work)).val at hv
      omega }

theorem scheduledSlot_afterWork_off_workspace {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (b : Bool) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base+(2*rounds)*(W+P.size+4)
    ∀ u : Fin (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat)) W), W ≤ u.val →
      arenaTail P.n rounds extra (scheduledProgramSlot P base W i b u) ∉
        Set.range (scheduledMessageLayout (time := time) P rounds base M hWidth).workspace := by
  intro W extra u hu
  let k := scheduledStepIndex i b
  rintro ⟨⟨j,v⟩,hj⟩
  have hEq := (arenaTail P.n rounds extra).injective hj
  change cvqcPrivate8_scheduledRawProgramSlot P base W j (coreWire _ _ (coreWire _ _ v)) = cvqcPrivate8_scheduledRawProgramSlot P base W k u at hEq
  by_cases he : j = k
  · subst j
    have hv := congrArg Fin.val ((cvqcPrivate8_scheduledRawProgramSlot P base W k).injective hEq)
    change v.val = u.val at hv
    have hlt := v.isLt
    omega
  · exact cvqcPrivate8_scheduleSlot_disjoint base (2*rounds) (W+P.size+4) _ _ j k
      (cvqcPrivate8_programSlotWidth_fit P W j.val) (cvqcPrivate8_programSlotWidth_fit P W k.val) he _ _ hEq

/-- The chronological auxiliary program list actually writes every
original reply loader's declared input bank from its own framed word. -/
theorem scheduledMessageLayout_basis {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (words : Fin (2*rounds) → Template base)
    (x : Qubits (arenaWidth P.n rounds (base + (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4))))
    (hZero : ∀ i j, x (((scheduledMessageLayout (time := time) P rounds base M hWidth).slot i).work j) = false)
    (hTime : ∀ i, M.time.eval (words i).length ≤ time)
    (hCap : ∀ i, (words i).length + time * pushMax M.tm.m ≤ cap) :
    let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
    let W := Padded.width M.toTM2ComputableAux cap time
    let tail := arenaTail P.n rounds (base + (2*rounds)*(W+P.size+4))
    ∃ y, runLayered (programListCircuit M cap time layout words) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range layout.workspace → y j = x j) ∧
      ∀ (i : Fin rounds) (second : Bool),
        let idx := scheduledStepIndex i second
        let s := markedOriginalStep P idx.val
        let msg := f (instantiate (x ∘ layout.source) (words idx))
        let fit : s.inW.length ≤ 2*cap := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
          ((originalStep_size_le P idx.val).trans hWidth))
        let ports := ofProgram s M (scheduledProgramSlot P base W i second) fit
        ∀ j, (y ∘ tail ∘ ports.tape) (ports.bank.input j) = (padEnc msg).getD j.val false := by
  intro layout W tail
  obtain ⟨y,hRun,hOff,hRead⟩ := programListCircuit_basis M cap time layout words x hZero hTime hCap
  refine ⟨y,hRun,hOff,?_⟩
  intro i second idx s msg fit ports j
  exact congrFun (hRead idx) (Fin.castLE fit j)

/-- Every occupied basis fiber of the coherent prepass uses its own
protected original tape and produces the exact scheduled message.
Its two reply ports therefore retain the prover's original load order. -/
theorem scheduledMessageLayout_support {cap time : ℕ} {f : Str → Str}
    (P : Prover) (rounds base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (words : Fin (2*rounds) → Template base)
    (ψ : QState (arenaWidth P.n rounds (base + (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4))))
    (hZero : ∀ x, ψ x ≠ 0 → ∀ i j, x (((scheduledMessageLayout (time := time) P rounds base M hWidth).slot i).work j) = false)
    (hTime : ∀ i, M.time.eval (words i).length ≤ time)
    (hCap : ∀ i, (words i).length + time * pushMax M.tm.m ≤ cap) :
    let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
    let W := Padded.width M.toTM2ComputableAux cap time
    let tail := arenaTail P.n rounds (base + (2*rounds)*(W+P.size+4))
    ∀ y, runLayered (programListCircuit M cap time layout words) ψ y ≠ 0 →
      ∃ x, ψ x ≠ 0 ∧ (∀ j, j ∉ Set.range layout.workspace → y j = x j) ∧
        ∀ (i : Fin rounds) (second : Bool),
          let idx := scheduledStepIndex i second
          let s := markedOriginalStep P idx.val
          let msg := f (instantiate (y ∘ layout.source) (words idx))
          let fit : s.inW.length ≤ 2*cap := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
            ((originalStep_size_le P idx.val).trans hWidth))
          let ports := ofProgram s M (scheduledProgramSlot P base W i second) fit
          ∀ j, (y ∘ tail ∘ ports.tape) (ports.bank.input j) = (padEnc msg).getD j.val false := by
  classical
  intro layout W tail y hy
  let width := arenaWidth P.n rounds (base + (2*rounds)*(W+P.size+4))
  let body := programListCircuit M cap time layout words
  have hExpand : ψ = ∑ x : Qubits width, ψ x • basisAmplitudes x := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisAmplitudes,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hx
      exact if_neg hx.symm
    · simp
  have hLayer : runLayered body ψ = ∑ x : Qubits width, ψ x • runLayered body (basisAmplitudes x) := by
    rw [← nativeCircuitLinear_apply]
    conv_lhs => rw [hExpand,map_sum]
    simp only [map_smul,nativeCircuitLinear_apply]
  obtain ⟨x,hx,hyBasis⟩ : ∃ x : Qubits width, ψ x ≠ 0 ∧ runLayered body (basisAmplitudes x) y ≠ 0 := by
    by_contra hn
    apply hy
    change runLayered body ψ y = 0
    rw [hLayer,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : ψ x = 0
    · simp [hx]
    · have h := fun hRun => hn ⟨x,hx,hRun⟩
      simp [show runLayered body (basisAmplitudes x) y = 0 from not_not.mp h]
  obtain ⟨z,hRun,hOff,hPorts⟩ := scheduledMessageLayout_basis P rounds base M hWidth words x (hZero x hx) hTime hCap
  have hyz : y = z := by
    apply Classical.byContradiction
    intro hne
    apply hyBasis
    unfold body
    rw [hRun]
    exact if_neg hne
  subst y
  have hTape : z ∘ layout.source = x ∘ layout.source := by
    funext j
    apply hOff
    rintro ⟨i,hi⟩
    exact layout.disjoint j i hi.symm
  refine ⟨x,hx,hOff,?_⟩
  intro i second idx s msg fit ports j
  change (z ∘ tail ∘ ports.tape) (ports.bank.input j) =
    (padEnc (f (instantiate (z ∘ layout.source) (words idx)))).getD j.val false
  rw [hTape]
  exact hPorts i second j

/-- The reply port allocation used by each scheduled original prover
step, with its native loader and untouched original raw reply order. -/
noncomputable def scheduledPorts {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (second : Bool) :
    let W := Padded.width M.toTM2ComputableAux cap time
    MarkedReplyPorts (markedOriginalStep P (2*i.val+second.toNat)) (base + (2*rounds)*(W+P.size+4)) :=
  let W := Padded.width M.toTM2ComputableAux cap time
  let s := markedOriginalStep P (2*i.val+second.toNat)
  let fit : s.inW.length ≤ 2*cap :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((originalStep_size_le P (2*i.val+second.toNat)).trans hWidth))
  ofProgram s M (scheduledProgramSlot P base W i second) fit

/-- Distinct scheduled steps have separate input banks, loader scratch
and raw reports. Their only shared mutable coordinates are the prover core. -/
theorem scheduledProgramSlot_off_placedReply {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i j : Fin rounds) (a b : Bool) (h : (i,a) ≠ (j,b)) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base + (2*rounds)*(W+P.size+4)
    let slot := scheduledProgramSlot P base W i a
    let next := scheduledPorts (time := time) P base M hWidth j b
    ∀ r, arenaTail P.n rounds extra (slot r) ∉ Set.range (next.placement rounds) := by
  intro W extra slot next r
  rintro ⟨g,hg⟩
  rcases next.placement_mem_core_or_bank rounds g with hCore | hTape | hReply
  · rcases hCore with ⟨k,hk⟩
    have hv := congrArg Fin.val (hk.trans hg)
    change k.val = P.n + 326*rounds + (slot r).val at hv
    omega
  · rcases hTape with ⟨k,hk⟩
    have hh := (arenaTail P.n rounds extra).injective (hk.trans hg)
    exact scheduledProgramSlot_disjoint P base W j i b a (fun hNe => h hNe.symm)
      (coreWire _ _ k) r hh
  · rcases hReply with ⟨k,hk⟩
    have hh := (arenaTail P.n rounds extra).injective (hk.trans hg)
    exact scheduledProgramSlot_disjoint P base W j i b a (fun hNe => h hNe.symm)
      (packetWire _ _ k) r hh

/-- An earlier original raw reply cannot be overwritten by any other
literal prover round, including the reserved second reply of the same
attempt. Its private continuation may use this raw report as a control. -/
theorem scheduledRawReport_off_placedReply {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i j : Fin rounds) (a b : Bool) (h : (i,a) ≠ (j,b))
    (r : Fin (markedOriginalStep P (2*i.val+a.toNat)).outW.length) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base + (2*rounds)*(W+P.size+4)
    let first := scheduledPorts (time := time) P base M hWidth i a
    let next := scheduledPorts (time := time) P base M hWidth j b
    arenaTail P.n rounds extra (first.report r) ∉ Set.range (next.placement rounds) :=
  scheduledProgramSlot_off_placedReply (time := time) P base M hWidth i j a b h (packetWire _ _ r)

/-- The scheduled coherent attempt combines the literal two prover
steps with the private formatter and its own extraction slot. -/
noncomputable def scheduledMarkedAttempt {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i : Fin rounds)
    (formatRecord : Layered (arenaWidth P.n rounds (base +
      (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)))) (anchor : Fin 9) :
    MarkedRuntimeAttempt P.n rounds (base + (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)) :=
  MarkedRuntimeAttempt.ofProver P i (scheduledPorts (time := time) P base M hWidth i false)
    (scheduledPorts (time := time) P base M hWidth i true) formatRecord anchor

/-- Measuring an older original report commutes with the new scheduled
attempt. The original first and second responses and the current
extraction preserve it by the actual disjoint slot allocation. -/
theorem scheduledMarkedAttempt_rawFiber {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i old : Fin rounds) (b : Bool) (hOld : old < i)
    (formatRecord : Layered (arenaWidth P.n rounds (base +
      (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)))) (anchor : Fin 9) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let extra := base + (2*rounds)*(W+P.size+4)
    let A := scheduledMarkedAttempt (time := time) P base M hWidth i formatRecord anchor
    let prior := scheduledPorts (time := time) P base M hWidth old b
    let wire := prior.report.trans (arenaTail P.n rounds extra)
    ∀ raw : Qubits (markedOriginalStep P (2*old.val+b.toNat)).outW.length,
    (∀ l ∈ formatRecord, ∀ g ∈ l, ∀ u, historyMixingWire g = some u → ∀ j, wire j ≠ u) →
    ∀ ψ : QState (arenaWidth P.n rounds extra),
      markedHistoryFiber (fun x => x ∘ wire) raw (runLayered (A.circuit i) ψ) =
        runLayered (A.circuit i) (markedHistoryFiber (fun x => x ∘ wire) raw ψ) := by
  intro W extra A prior wire raw hFormat ψ
  have hNe (second : Bool) : (old,b) ≠ (i,second) := fun he => hOld.ne (congrArg Prod.fst he)
  have hFirst := scheduledRawReport_off_placedReply (time := time) P base M hWidth old i b false (hNe false)
  have hSecond := scheduledRawReport_off_placedReply (time := time) P base M hWidth old i b true (hNe true)
  have hKeep (j : Fin (markedOriginalStep P (2*old.val+b.toNat)).outW.length) :
      wire j ∉ Set.range (attemptPlacement P.n rounds extra i) := arenaTail_off_attempt P.n rounds extra i (prior.report j)
  exact MarkedRuntimeAttempt.circuit_historyFiber A i wire id raw hFirst hSecond hKeep hFormat ψ

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticTemplate


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate Turing HonestSourceEval UnaryTupleArithmetic

/-- Frames the complete private input used by one native message program.
The mark word and one-hot family rows come from the physical sampler;
the independent axes field is read from its own fair tape region. -/
def independentMarkedStaticFields {size width : ℕ} (original : Fin size ↪ Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (marks : Template width) (families : List (Template width))
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) : Template width :=
  let index : NativeTapeTemplate.Template width := (rspIndexedRequestTemplate size C₀ d κ L bits (round/2) modes).map
    (Sum.map (id : Bool → Bool) (fun i : Fin size => original i))
  let originalBlock : NativeTapeTemplate.Template width := NativeTapeTemplate.tuple
    [index, marks, NativeTapeTemplate.tuple families, NativeTapeTemplate.literal (unary modes.length),
      NativeTapeTemplate.literal (unary d), NativeTapeTemplate.literal (unary (round%2))]
  let axisBlock : NativeTapeTemplate.Template width := (NativeTapeTemplate.tapeBits (tagSampleBits bits)).map
    (Sum.map (id : Bool → Bool) (fun i : Fin (tagSampleBits bits) => fresh i))
  NativeTapeTemplate.tuple [originalBlock,axisBlock]

/-- Installing the verified mark and family fields in the actual prepass
input gives the literal independent marked runtime message input. -/
theorem independentMarkedStaticFields_instantiate {size width : ℕ} (original : Fin size ↪ Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (marks : Template width) (families : List (Template width))
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (aux : RSPMarkedTape modes.length)
    (hMark : instantiate x marks = aux.markWord) (hFamily : families.map (instantiate x) = aux.familyWords) :
    instantiate x (independentMarkedStaticFields original C₀ d κ L bits round modes marks families fresh) =
      independentMarkedStaticInput C₀ d κ L bits round modes (List.ofFn (x ∘ original)) aux (x ∘ fresh) := by
  let index : Template width := (rspIndexedRequestTemplate size C₀ d κ L bits (round/2) modes).map (Sum.map id original)
  let answer := List.ofFn (x ∘ original)
  let indexed := rspIndexedRequestInput C₀ d κ L bits (round/2) modes answer
  let fields : List (Template width) := [index,marks,tuple families,literal (unary modes.length),literal (unary d),literal (unary (round%2))]
  let axisCode : Template width := (tapeBits (tagSampleBits bits)).map (Sum.map id fresh)
  let old := rspIndexedMarkedStaticInput C₀ d κ L bits round modes answer aux
  have hIndex : instantiate x index = indexed :=
    (instantiate_tape_placement original x (rspIndexedRequestTemplate size C₀ d κ L bits (round/2) modes)).trans
      (rspIndexedRequestTemplate_instantiate C₀ d κ L bits (round/2) modes (x ∘ original))
  have hTable : instantiate x (tuple families) = tup aux.familyWords :=
    (instantiate_tuple x families).trans (congrArg tup hFamily)
  have hFields : fields.map (instantiate x) =
      [indexed,aux.markWord,tup aux.familyWords,unary modes.length,unary d,unary (round%2)] := by
    simp only [fields,List.map_cons,List.map_nil,hIndex,hMark,hTable,instantiate_literal]
  have hOld : instantiate x (tuple fields) = old :=
    (instantiate_tuple x fields).trans (congrArg tup hFields)
  have hAxes : instantiate x axisCode = List.ofFn (x ∘ fresh) :=
    (instantiate_tape_placement fresh x (tapeBits (tagSampleBits bits))).trans (instantiate_tapeBits (x ∘ fresh))
  have hPair : ([tuple fields,axisCode] : List (Template width)).map (instantiate x) = [old,List.ofFn (x ∘ fresh)] := by
    simp only [List.map_cons,List.map_nil,hOld,hAxes]
  exact (instantiate_tuple x [tuple fields,axisCode]).trans (congrArg tup hPair)

/-- One bounded-stack machine writes every physical first and second
message from the full private tape and its per-attempt fresh field. -/
theorem independentMarkedStaticMachine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (original : Fin size ↪ Fin width)
        (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
        (marks : Template width) (families : List (Template width))
        (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        instantiate x marks = aux.markWord → families.map (instantiate x) = aux.familyWords →
        f (instantiate x (independentMarkedStaticFields original C₀ d κ L bits round modes marks families fresh)) =
          independentMarkedStaticMessage S κ L bits C₀ d round modes (List.ofFn (x ∘ original)) reference aux (x ∘ fresh) := by
  obtain ⟨f,⟨M⟩,hM⟩ := independentMarkedStaticMessage_polytime hS reference
  refine ⟨f,M,?_⟩
  intro size width original C₀ d κ L bits round modes marks families fresh x aux hC hd hK hMark hFamily
  exact (congrArg f (independentMarkedStaticFields_instantiate original C₀ d κ L bits round modes marks families fresh x aux hMark hFamily)).trans
    (hM C₀ d κ L bits round modes (List.ofFn (x ∘ original)) aux (x ∘ fresh) hC hd hK)

/-- The mark word is read from the allocated fair-ticket outcome wires. -/
def nativeMarksTemplate {K width : ℕ} (marks : Fin K ↪ Fin width) : Template width :=
  List.ofFn fun i => .inr (marks i)

/-- Each retained slot contributes its actual family indicator row. The
final row is the empty family used after the complete retained bank. -/
def nativeFamiliesTemplate {K width : ℕ} (families : Fin K × Fin 121 ↪ Fin width) :
    List (Template width) :=
  List.ofFn (fun i => List.ofFn fun j => .inr (families (i,j))) ++
    [literal (List.ofFn fun j : Fin 121 => decide (sourceDefectFamilyIndex none = j))]

theorem nativeMarksTemplate_instantiate {K width : ℕ} (marks : Fin K ↪ Fin width)
    (x : Qubits width) (aux : RSPMarkedTape K) (h : ∀ i, x (marks i) = aux.marks i) :
    instantiate x (nativeMarksTemplate marks) = aux.markWord := by
  simp only [nativeMarksTemplate, instantiate, List.map_ofFn, RSPMarkedTape.markWord]
  exact congrArg List.ofFn (funext h)

theorem nativeFamiliesTemplate_instantiate {K width : ℕ} (families : Fin K × Fin 121 ↪ Fin width)
    (x : Qubits width) (aux : RSPMarkedTape K)
    (h : ∀ i j, x (families (i,j)) = decide (sourceDefectFamilyIndex (aux.families i) = j)) :
    (nativeFamiliesTemplate families).map (instantiate x) = aux.familyWords := by
  unfold nativeFamiliesTemplate RSPMarkedTape.familyWords
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, instantiate_literal]
  congr 1
  apply congrArg List.ofFn
  funext i
  change (List.ofFn (fun j : Fin 121 => Sum.inr (families (i,j)) : Fin 121 → Bool ⊕ Fin width)).map
    (Sum.elim id x) = List.ofFn (fun j => decide (sourceDefectFamilyIndex (aux.families i) = j))
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (h i))

/-- Instantiating the whole source message from the original private
tape, actual coherent mark/family bank, and separate fresh axes gives
exactly the runtime's first or second packet. -/
theorem independentMarkedStaticMachine_nativeBanks {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (original : Fin size ↪ Fin width) (C₀ d κ L bits round : ℕ)
        (modes : List RSPComputationMode) (marks : Fin modes.length ↪ Fin width)
        (families : Fin modes.length × Fin 121 ↪ Fin width)
        (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → (∀ i, x (marks i) = aux.marks i) →
        (∀ i j, x (families (i,j)) = decide (sourceDefectFamilyIndex (aux.families i) = j)) →
        f (instantiate x (independentMarkedStaticFields original C₀ d κ L bits round modes
          (nativeMarksTemplate marks) (nativeFamiliesTemplate families) fresh)) =
          independentMarkedStaticMessage S κ L bits C₀ d round modes (List.ofFn (x ∘ original)) reference aux (x ∘ fresh) := by
  obtain ⟨f,M,hM⟩ := independentMarkedStaticMachine hS reference
  refine ⟨f,M,?_⟩
  intro size width original C₀ d κ L bits round modes marks families fresh x aux hC hd hK hMark hFamily
  exact hM original C₀ d κ L bits round modes (nativeMarksTemplate marks) (nativeFamiliesTemplate families)
    fresh x aux hC hd hK (nativeMarksTemplate_instantiate marks x aux hMark)
    (nativeFamiliesTemplate_instantiate families x aux hFamily)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedAbortCarry


set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

private def cvqcPrivate10_previousAttempt {N : ℕ} (i : Fin N) (hi : 0 < i.val) : Fin N :=
  ⟨i.val - 1, by have h := i.isLt; omega⟩

def priorAbortPort (n N extra : ℕ) (i : Fin N) : Fin (arenaWidth n N extra) :=
  attemptPlacement n N extra i (outcome n .priorAbort)

private def cvqcPrivate10_abortPort (n N extra : ℕ) (i : Fin N) : Fin (arenaWidth n N extra) :=
  attemptPlacement n N extra i (outcome n .abortNext)

private theorem cvqcPrivate10_outcome_off_prover (n : ℕ) (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) :
    outcome n w ∉ Set.range (proverCore n) := by
  rintro ⟨j, h⟩
  apply (kept n).outcomeOff w hw
  exact ⟨regularTagInputWire n j, h⟩

private theorem cvqcPrivate10_abort_ne_prior (n N extra : ℕ) (i j : Fin N) (hij : i ≠ j) :
    cvqcPrivate10_abortPort n N extra i ≠ priorAbortPort n N extra j :=
  attemptPlacement_disjoint_ancillas n N extra i j hij _ _
    (cvqcPrivate10_outcome_off_prover n .abortNext (by decide)) (cvqcPrivate10_outcome_off_prover n .priorAbort (by decide))

/-- Carry the old private abort record into the current attempt. The first
attempt uses the already blank record. Later attempts copy a single bit
and retain the entire preceding history. -/
def priorAbortLoad (n N extra : ℕ) (i : Fin N) : Layered (arenaWidth n N extra) :=
  if hi : 0 < i.val then
    [[.cnot (cvqcPrivate10_abortPort n N extra (cvqcPrivate10_previousAttempt i hi)) (priorAbortPort n N extra i)
      (cvqcPrivate10_abort_ne_prior n N extra (cvqcPrivate10_previousAttempt i hi) i (fun e => by
        have he : i.val - 1 = i.val := congrArg Fin.val e
        omega))]]
  else []

def priorAbortRead {n N extra : ℕ} (i : Fin N) (x : Qubits (arenaWidth n N extra)) : Bool :=
  if hi : 0 < i.val then x (cvqcPrivate10_abortPort n N extra (cvqcPrivate10_previousAttempt i hi)) else false

theorem priorAbortRead_agree {n N extra : ℕ} (i : Fin N) (x y : Qubits (arenaWidth n N extra))
    (h : ∀ j : Fin N, j < i → x (attemptPlacement n N extra j (outcome n .abortNext)) =
      y (attemptPlacement n N extra j (outcome n .abortNext))) :
    priorAbortRead i x = priorAbortRead i y := by
  by_cases hi : 0 < i.val
  · simp only [priorAbortRead,dif_pos hi]
    exact h (cvqcPrivate10_previousAttempt i hi) (Nat.sub_lt hi (by decide))
  · simp only [priorAbortRead,dif_neg hi]

theorem priorAbortRead_eq_outcomeRead {n N extra : ℕ} (i : Fin N) (x : Qubits (arenaWidth n N extra)) :
    priorAbortRead i x = if 0 < i.val then MarkedRuntimeAttempt.outcomeRead x .abortNext (i.val-1) else false := by
  by_cases hi : 0 < i.val
  · have hRound : i.val - 1 < N := (cvqcPrivate10_previousAttempt i hi).isLt
    simp only [priorAbortRead,dif_pos hi,if_pos hi,MarkedRuntimeAttempt.outcomeRead,dif_pos hRound]
    rfl
  · simp only [priorAbortRead,dif_neg hi,if_neg hi]

theorem priorAbortLoad_numInstr (n N extra : ℕ) (i : Fin N) : numInstr (priorAbortLoad n N extra i) ≤ 1 := by
  unfold priorAbortLoad
  split <;> simp [numInstr]

/-- The abort carrier reads the preceding record without changing any
coordinate other than the fresh current carrier. -/
theorem priorAbortLoad_apply {n N extra : ℕ} (i : Fin N) (ψ : QState (arenaWidth n N extra)) (x : Qubits (arenaWidth n N extra)) :
    runLayered (priorAbortLoad n N extra i) ψ x =
      ψ (Function.update x (priorAbortPort n N extra i) (xor (x (priorAbortPort n N extra i)) (priorAbortRead i x))) := by
  unfold priorAbortLoad priorAbortRead
  by_cases hi : 0 < i.val
  · rw [dif_pos hi, dif_pos hi]
    rfl
  · rw [dif_neg hi, dif_neg hi, Bool.xor_false, Function.update_eq_self]
    rfl

/-- On every occupied output of the installed carrier, its value is exactly
the last recorded abort bit, or false at the first attempt. -/
theorem priorAbortLoad_occupied {n N extra : ℕ} (i : Fin N) (ψ : QState (arenaWidth n N extra))
    (hBlank : ∀ x, x (priorAbortPort n N extra i) = true → ψ x = 0)
    (x : Qubits (arenaWidth n N extra)) (hx : runLayered (priorAbortLoad n N extra i) ψ x ≠ 0) :
    x (priorAbortPort n N extra i) = priorAbortRead i x := by
  rw [priorAbortLoad_apply] at hx
  have hXor : xor (x (priorAbortPort n N extra i)) (priorAbortRead i x) = false := by
    by_contra ht
    exact hx (hBlank _ (by simp only [Function.update_self]; exact Bool.eq_true_of_not_eq_false ht))
  cases hx₁ : x (priorAbortPort n N extra i) <;> cases hx₂ : priorAbortRead i x <;> simp_all

/-- The occupied predecessor of a loaded carrier has the same older
abort bit and every other coordinate has the same value. -/
theorem priorAbortLoad_predecessor {n N extra : ℕ} (i : Fin N) (ψ : QState (arenaWidth n N extra))
    (hBlank : ∀ x, x (priorAbortPort n N extra i) = true → ψ x = 0)
    (x : Qubits (arenaWidth n N extra)) (hx : runLayered (priorAbortLoad n N extra i) ψ x ≠ 0) :
    ∃ y, ψ y ≠ 0 ∧ (∀ j, j ≠ priorAbortPort n N extra i → x j = y j) ∧
      x (priorAbortPort n N extra i) = priorAbortRead i y := by
  have hBit := priorAbortLoad_occupied i ψ hBlank x hx
  rw [priorAbortLoad_apply] at hx
  let y := Function.update x (priorAbortPort n N extra i) (xor (x (priorAbortPort n N extra i)) (priorAbortRead i x))
  refine ⟨y,hx,fun j hj => (Function.update_of_ne hj _ _).symm,?_⟩
  rw [hBit]
  unfold priorAbortRead
  split
  · rename_i hi
    have hOff := cvqcPrivate10_abort_ne_prior n N extra (cvqcPrivate10_previousAttempt i hi) i (fun h => by
      have he : i.val - 1 = i.val := congrArg Fin.val h
      omega)
    exact (Function.update_of_ne hOff _ _).symm
  · rfl

/-- Both the second response and the subsequent original packet leave the
prior abort bit outside the live shared prover register. -/
theorem priorAbortPort_ne_core (n N extra : ℕ) (i : Fin N) (j : Fin n) :
    priorAbortPort n N extra i ≠ arenaCore n N extra j := by
  rw [← attemptPlacement_core n N extra i j]
  intro h
  exact cvqcPrivate10_outcome_off_prover n .priorAbort (by decide) ⟨j, (attemptPlacement n N extra i).injective h.symm⟩

/-- The abort word for an event at the given clock comes from the last
completed attempt. Clock zero reads a protected blank wire. -/
def prefixAbortWire (n N extra : ℕ) (zero : Fin extra) : ℕ → Fin (arenaWidth n N extra)
  | 0 => arenaTail n N extra zero
  | i+1 => if hi : i < N then cvqcPrivate10_abortPort n N extra ⟨i, hi⟩ else arenaTail n N extra zero

open MarkedRuntimeAttempt in
/-- Once each attempted call has placed its native abort output, the
counter program reads the exact absorbing abort at its requested clock. -/
theorem prefixAbortWire_read {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (zero : Fin extra) (i : ℕ) (hi : i ≤ N)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (seed : Fin seedWidth ↪ Fin extra) (tape : RSPMarkedTape modes.length) (x : Qubits (arenaWidth n N extra))
    (hZero : x (arenaTail n N extra zero) = false)
    (hEach : ∀ j < i, outcomeRead x .abortNext j =
      (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) (j+1) x).aborted) :
    x (prefixAbortWire n N extra zero i) =
      (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) i x).aborted := by
  cases i with
  | zero => exact hZero
  | succ j =>
    have hj : j < N := by omega
    change x (if h : j < N then cvqcPrivate10_abortPort n N extra ⟨j, h⟩ else arenaTail n N extra zero) = _
    rw [dif_pos hj]
    simpa only [outcomeRead, dif_pos hj, cvqcPrivate10_abortPort] using hEach j (Nat.lt_succ_self j)

/-- Insert the abort carrier between the actual first reply and the
private formatting stage, before the marked operation consumes it. -/
def MarkedRuntimeAttempt.withAbortLoad {n N extra : ℕ} (A : MarkedRuntimeAttempt n N extra)
    (i : Fin N) : MarkedRuntimeAttempt n N extra :=
  { A with formatRecord := priorAbortLoad n N extra i ++ A.formatRecord }

theorem MarkedRuntimeAttempt.circuit_run_withAbortLoad {n N extra : ℕ} (A : MarkedRuntimeAttempt n N extra)
    (i : Fin N) (ψ : QState (arenaWidth n N extra)) :
    runLayered ((A.withAbortLoad i).circuit i) ψ =
      runLayered (A.secondPorts.circuit N) (runLayered (placedCircuit (extra := extra) i A.second A.anchor)
        (runLayered A.formatRecord (runLayered (priorAbortLoad n N extra i) (runLayered (A.firstPorts.circuit N) ψ)))) := by
  rw [MarkedRuntimeAttempt.circuit_run]
  simp only [MarkedRuntimeAttempt.withAbortLoad, runLayered, List.foldl_append]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedCausality


set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

variable {S : QFHEScheme} {κ L bits : ℕ}

private theorem cvqcPrivate11_keptIndices_coins_congr (C₀ K d i : ℕ) (a b : ℕ → RSPAttemptCoins S κ L bits)
    (h : ∀ j < i, a j = b j) :
    rspKeptIndices (rspIndexedChoice C₀ K d a) K i = rspKeptIndices (rspIndexedChoice C₀ K d b) K i := by
  unfold rspKeptIndices
  congr 1
  apply List.filter_congr
  intro j hj
  simp only [rspIndexedChoice, h j (List.mem_range.mp hj)]

theorem rspIndexedRequest_prefix_congr (C₀ d i : ℕ) (modes : List RSPComputationMode) (a b : ℕ → RSPAttemptCoins S κ L bits)
    (h : ∀ j ≤ i, a j = b j) : rspIndexedRequest C₀ d modes a i = rspIndexedRequest C₀ d modes b i := by
  have hKept := cvqcPrivate11_keptIndices_coins_congr C₀ modes.length d i a b (fun j hj => h j hj.le)
  unfold rspIndexedRequest
  rw [hKept, h i le_rfl]

/-- A call consults only the marked tape through its current retained slot.
When all slots are filled its request is already in the real continuation. -/
theorem RSPMarkedTape.substitution_prefix_congr {K : ℕ} (a b : RSPMarkedTape K) (d kept : ℕ)
    (hMarks : ∀ i : Fin K, i.val ≤ kept → a.marks i = b.marks i)
    (hFamily : ∀ i : Fin K, i.val = kept → a.families i = b.families i) :
    a.substitution d kept = b.substitution d kept := by
  by_cases h : kept < K
  · have hCount : SourceCounters.tapeCount a.marks kept = SourceCounters.tapeCount b.marks kept := by
      unfold SourceCounters.tapeCount
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < kept
      · rw [if_pos hi, if_pos hi, hMarks i hi.le]
      · simp [hi]
    simp [RSPMarkedTape.substitution, h, RSPMarkedTape.familyAt, SourceCounters.nextTapeMark,
      hCount, hFamily ⟨kept, h⟩ rfl, hMarks ⟨kept, h⟩ le_rfl]
  · simp [RSPMarkedTape.substitution, h]

/-- The compiled request at a round needs only earlier original coins,
its own original coin block, and marked data up to its current slot. -/
theorem rspIndexedMarkedMessage_prefix_congr (S : QFHEScheme) (κ L bits C₀ d round : ℕ)
    (modes : List RSPComputationMode) (a b : Str) (reference : Question 9) (aux₀ aux₁ : RSPMarkedTape modes.length)
    (hCoins : ∀ j ≤ round / 2, rspAttemptCoinsAt S κ L bits j a = rspAttemptCoinsAt S κ L bits j b)
    (hMarks : ∀ i : Fin modes.length, i.val ≤ rspIndexedMarkedKept C₀ modes.length d
      (fun j => rspAttemptCoinsAt S κ L bits j a) (round / 2) → aux₀.marks i = aux₁.marks i)
    (hFamily : ∀ i : Fin modes.length, i.val = rspIndexedMarkedKept C₀ modes.length d
      (fun j => rspAttemptCoinsAt S κ L bits j a) (round / 2) → aux₀.families i = aux₁.families i) :
    rspIndexedMarkedMessage S κ L bits C₀ d round modes a reference aux₀ =
      rspIndexedMarkedMessage S κ L bits C₀ d round modes b reference aux₁ := by
  let coins₀ := fun j => rspAttemptCoinsAt S κ L bits j a
  let coins₁ := fun j => rspAttemptCoinsAt S κ L bits j b
  let i := round / 2
  have hKept : rspIndexedMarkedKept C₀ modes.length d coins₀ i = rspIndexedMarkedKept C₀ modes.length d coins₁ i :=
    congrArg List.length (cvqcPrivate11_keptIndices_coins_congr C₀ modes.length d i coins₀ coins₁ (fun j hj => hCoins j hj.le))
  have hRequest := rspIndexedRequest_prefix_congr C₀ d i modes coins₀ coins₁ hCoins
  have hPolicy : aux₀.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₀ i) =
      aux₁.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₁ i) := by
    rw [← hKept]
    exact aux₀.substitution_prefix_congr aux₁ d _ hMarks hFamily
  have hCurrent : coins₀ i = coins₁ i := hCoins i le_rfl
  change (if round % 2 = 0 then rspMarkedFirstPacket (rspIndexedRequest C₀ d modes coins₀ i) reference
    (aux₀.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₀ i)) (coins₀ i) else
    (rspIndexedRequest C₀ d modes coins₀ i).secondMessage) = _
  rw [hRequest, hPolicy, hCurrent]
  rfl

/-- Changing a future original coin block leaves every earlier emitted
public message identical, with all marked and quantum records unrestricted. -/
theorem rspIndexedMarkedMessage_update_future (S : QFHEScheme) (κ L bits C₀ d round N : ℕ)
    (modes : List RSPComputationMode) (reference : Question 9) (aux : RSPMarkedTape modes.length)
    (blocks : Fin N → Qubits (rspAttemptCoinWidth S κ L bits))
    (j : Fin N) (new : Qubits (rspAttemptCoinWidth S κ L bits)) (h : round / 2 < j.val) :
    let e := rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits)
    rspIndexedMarkedMessage S κ L bits C₀ d round modes (List.ofFn (e.symm (Function.update blocks j new))) reference aux =
      rspIndexedMarkedMessage S κ L bits C₀ d round modes (List.ofFn (e.symm blocks)) reference aux := by
  dsimp only
  apply rspIndexedMarkedMessage_prefix_congr
  · intro k hk
    let f : Fin N := ⟨k, (hk.trans_lt h).trans j.isLt⟩
    rw [← show f.val = k from rfl, rspAttemptCoinsAt_block S κ L bits N _ f, rspAttemptCoinsAt_block S κ L bits N _ f,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.update_of_ne]
    exact fun hEq => (Nat.ne_of_lt (hk.trans_lt h)) (congrArg Fin.val hEq)
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

/-- Replaying the counter event at time `n` reads only completed attempts.
In particular its exact replayer is blind to the next original coin block. -/
theorem rspIndexedMarkedCounters_prefix_congr (decode : RSPFirstDecoder) (C₀ d n : ℕ)
    (modes : List RSPComputationMode) (a b : ℕ → RSPAttemptCoins S κ L bits) (r₀ r₁ : ℕ → Str × Str)
    (tape : RSPMarkedTape modes.length) (bad₀ bad₁ expected₀ expected₁ : ℕ → Bool)
    (hCoins : ∀ j < n, a j = b j) (hReplies : ∀ j < n, r₀ j = r₁ j)
    (hBad : ∀ j < n, bad₀ j = bad₁ j) (hExpected : ∀ j < n, expected₀ j = expected₁ j) :
    rspIndexedMarkedCounters decode C₀ d modes a r₀ tape bad₀ expected₀ n =
      rspIndexedMarkedCounters decode C₀ d modes b r₁ tape bad₁ expected₁ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hSmall (j : ℕ) (hj : j < n) : j < n+1 := hj.trans (Nat.lt_succ_self n)
    have hOld := ih (fun j hj => hCoins j (hSmall j hj)) (fun j hj => hReplies j (hSmall j hj))
      (fun j hj => hBad j (hSmall j hj)) (fun j hj => hExpected j (hSmall j hj))
    have hCurrent := hCoins n (Nat.lt_succ_self n)
    have hChoice : rspIndexedChoice C₀ modes.length d a n = rspIndexedChoice C₀ modes.length d b n := by
      simp only [rspIndexedChoice, hCurrent]
    have hRequest := rspIndexedRequest_prefix_congr C₀ d n modes a b (fun j hj => hCoins j (Nat.lt_succ_of_le hj))
    have hWin : rspIndexedWin decode C₀ d modes a r₀ n = rspIndexedWin decode C₀ d modes b r₁ n := by
      simp only [rspIndexedWin, hRequest, hCurrent, hReplies n (Nat.lt_succ_self n)]
    simp only [rspIndexedMarkedCounters, hOld, rspIndexedMarkedCounterReport, hChoice, hWin,
      hBad n (Nat.lt_succ_self n), hExpected n (Nat.lt_succ_self n)]

/-- The terminal prefix at a reached-slot cutoff is independent of all
marks and families at and after that cutoff. This includes both the
counted failures and the absorbing abort flag. -/
theorem rspIndexedMarkedCounters_unreached_slots (decode : RSPFirstDecoder) (C₀ d : ℕ)
    (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str)
    (aux₀ aux₁ : RSPMarkedTape modes.length) (bad expectedBad : ℕ → Bool) (cut n : ℕ)
    (hMarks : ∀ j : Fin modes.length, j.val < cut → aux₀.marks j = aux₁.marks j)
    (hFamily : ∀ j : Fin modes.length, j.val < cut → aux₀.families j = aux₁.families j)
    (hLimit : rspIndexedMarkedKept C₀ modes.length d coins n ≤ cut) :
    rspIndexedMarkedCounters decode C₀ d modes coins reply aux₀ bad expectedBad n =
      rspIndexedMarkedCounters decode C₀ d modes coins reply aux₁ bad expectedBad n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let choose := rspIndexedChoice C₀ modes.length d coins
    let slots := rspKeptIndices choose modes.length
    have hGrow : (slots n).length ≤ (slots (n + 1)).length := by
      dsimp only [slots]
      rw [rspKeptIndices_succ]
      split <;> simp
    have hOld := ih (hGrow.trans hLimit)
    simp only [rspIndexedMarkedCounters, ← hOld]
    let c := rspIndexedMarkedCounters decode C₀ d modes coins reply aux₀ bad expectedBad n
    change (rspIndexedMarkedCounterReport decode C₀ d modes coins reply aux₀ bad expectedBad n c.keeps.val).advance c =
      (rspIndexedMarkedCounterReport decode C₀ d modes coins reply aux₁ bad expectedBad n c.keeps.val).advance c
    congr 1
    unfold rspIndexedMarkedCounterReport
    by_cases hChoose : choose n = true
    · have hc : rspIndexedChoice C₀ modes.length d coins n = true := hChoose
      rw [if_pos hc, if_pos hc]
      by_cases hFit : c.keeps.val < modes.length
      · have hKept := (rspIndexedMarkedCounters_log decode C₀ d modes coins reply aux₀ bad expectedBad n).1
        change c.keeps.val = (List.filter choose (List.range n)).length at hKept
        have hSlots : (slots n).length = c.keeps.val := by
          dsimp only [slots]
          rw [rspKeptIndices_count, ← hKept, min_eq_right hFit.le]
        have hNext : (slots (n+1)).length = c.keeps.val + 1 := by
          dsimp only [slots] at hSlots ⊢
          rw [rspKeptIndices_succ, hSlots, hChoose]
          simp [hFit, hSlots]
        have hCut : c.keeps.val < cut := by
          change (slots (n+1)).length ≤ cut at hLimit
          omega
        simp only [SourceCounters.nextTapeMark, RSPMarkedTape.familyAt, hFit, dite_true,
          hMarks ⟨c.keeps.val, hFit⟩ hCut, hFamily ⟨c.keeps.val, hFit⟩ hCut]
      · simp [SourceCounters.nextTapeMark, RSPMarkedTape.familyAt, hFit]
    · have hc : ¬rspIndexedChoice C₀ modes.length d coins n = true := hChoose
      rw [if_neg hc, if_neg hc]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeScheduledFormatter


set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 450000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativeTapeTemplate NativePacket
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace MarkedFormatterPorts

/-- A formatter gate writes one machine workspace or an installed record. -/
theorem programCircuit_target_record {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) {l : List (Instr (arenaWidth n rounds extra))}
    (hl : l ∈ S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) {g : Instr (arenaWidth n rounds extra)}
    (hg : g ∈ l) {u : Fin (arenaWidth n rounds extra)} (hu : historyMixingWire g = some u) :
    u ∈ Set.range P₀.work ∨ u ∈ Set.range P₁.work ∨ u ∈ Set.range (S.layout i).output := by
  unfold programCircuit at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact Or.inl (NativeTapeTemplate.programCircuit_target_mem D _ _ P₀ w₀ hl hg hu)
    · exact Or.inr (Or.inl (NativeTapeTemplate.programCircuit_target_mem C _ _ P₁ w₁ hl hg hu))
  · exact Or.inr (Or.inr (gather_target_mem (S.layout (n := n) i) hl hg hu))

/-- The physical formatter may depend on earlier raw reports, while all its
targets lie in the two machine workspaces or the current attempt's slot. -/
theorem programCircuit_target_mem {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) {l : List (Instr (arenaWidth n rounds extra))}
    (hl : l ∈ S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) {g : Instr (arenaWidth n rounds extra)}
    (hg : g ∈ l) {u : Fin (arenaWidth n rounds extra)} (hu : historyMixingWire g = some u) :
    u ∈ Set.range P₀.work ∨ u ∈ Set.range P₁.work ∨ u ∈ Set.range (attemptPlacement n rounds extra i) := by
  rcases S.programCircuit_target_record i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁ hl hg hu with h | h | ⟨j,hj⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_,hj⟩)

end MarkedFormatterPorts

/-- The formatter work is reserved within the tail prefix, before the first
literal message loader and prover reply. -/
def markedFormatterBaseWire (n rounds base reserved : ℕ) :
    Fin base ↪ Fin (arenaWidth n rounds (base+reserved)) :=
  (coreWire base reserved).trans (arenaTail n rounds (base+reserved))

namespace MarkedReplyPorts

/-- Every wire in the original reply and its physical loader lies outside
the formatter prefix. This covers the full padded tape and report bank. -/
theorem scheduledPorts_off_formatterBase {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (b : Bool) (j : Fin base) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let ports := scheduledPorts (time := time) P base M hWidth i b
    markedFormatterBaseWire P.n rounds base reserved j ∉ Set.range (ports.placement rounds) := by
  intro W reserved ports
  let extra := base + reserved
  let tail := arenaTail P.n rounds extra
  let slot := scheduledProgramSlot P base W i b
  have hSlot (k : Fin (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat)) W)) :
      tail (slot k) ≠ markedFormatterBaseWire P.n rounds base reserved j := by
    intro h
    have he := congrArg Fin.val (tail.injective h)
    change (slot k).val = j.val at he
    have hAfter : base ≤ (slot k).val := scheduledProgramSlot_afterPrefix P base W i b k
    exact (Nat.not_lt_of_ge hAfter) (he.symm ▸ j.isLt)
  rintro ⟨k,hk⟩
  rcases ports.placement_mem_core_or_bank rounds k with ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩
  · have he := congrArg Fin.val (ha.trans hk)
    change a.val = P.n + 326*rounds + j.val at he
    omega
  · exact hSlot (coreWire _ _ a) (ha.trans hk)
  · exact hSlot (packetWire _ _ a) (ha.trans hk)

theorem scheduledReport_off_formatterBase {rounds cap time : ℕ} {f : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (old : Fin rounds) (b : Bool)
    (j : Fin (markedOriginalStep P (2*old.val+b.toNat)).outW.length) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let prior := scheduledPorts (time := time) P base M hWidth old b
    arenaTail P.n rounds (base+reserved) (prior.report j) ∉
      Set.range (markedFormatterBaseWire P.n rounds base reserved) := by
  intro W reserved prior
  rintro ⟨k, hk⟩
  have he := congrArg Fin.val ((arenaTail P.n rounds (base+reserved)).injective hk)
  change k.val = (prior.report j).val at he
  have hReport : base ≤ (prior.report j).val :=
    scheduledProgramSlot_afterPrefix P base W old b (packetWire _ _ j)
  have hK := k.isLt
  omega

/-- The complete compiled formatter and both original prover replies
commute with projection onto an earlier raw report. The private
formatter still reads that report coherently when its program needs it. -/
theorem scheduledMarkedAttempt_formatter_rawFiber {rounds cap time tape₀ tape₁ : ℕ} {f f₀ f₁ : Str → Str}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) (i old : Fin rounds) (b : Bool) (hOld : old < i)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ r, Fintype (D.tm.Γ r)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ r, Fintype (C.tm.Γ r)]
    (cap₀ time₀ cap₁ time₁ : ℕ) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base + reserved
    let area := arenaWidth P.n rounds extra
    let before := markedFormatterBaseWire P.n rounds base reserved
    ∀ (S : MarkedFormatterPorts extra)
      (P₀ : ProgramLayout area tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
      (P₁ : ProgramLayout area tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
      (w₀ : Template tape₀) (w₁ : Template tape₁) (anchor : Fin 9),
    (∀ j, P₀.work j ∈ Set.range before) →
    (∀ j, P₁.work j ∈ Set.range before) →
    let formatRecord := S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁
    let A := scheduledMarkedAttempt (time := time) P base M hWidth i formatRecord anchor
    let prior := scheduledPorts (time := time) P base M hWidth old b
    let wire := prior.report.trans (arenaTail P.n rounds extra)
    ∀ (raw : Qubits (markedOriginalStep P (2*old.val+b.toNat)).outW.length) (ψ : QState area),
      markedHistoryFiber (fun x => x ∘ wire) raw (runLayered (A.circuit i) ψ) =
        runLayered (A.circuit i) (markedHistoryFiber (fun x => x ∘ wire) raw ψ) := by
  intro W reserved extra area before S P₀ P₁ w₀ w₁ anchor hWork₀ hWork₁ formatRecord A prior wire raw ψ
  apply scheduledMarkedAttempt_rawFiber (time := time) P base M hWidth i old b hOld formatRecord anchor raw _ ψ
  intro l hl g hg u hu j he
  have hOff := scheduledReport_off_formatterBase (time := time) P base M hWidth old b j
  have hOffAttempt := arenaTail_off_attempt P.n rounds extra i (prior.report j)
  rcases S.programCircuit_target_mem i D C _ _ _ _ P₀ P₁ w₀ w₁ hl hg hu with h | h | h
  · obtain ⟨k, hk⟩ := h
    exact hOff (he.symm ▸ hk ▸ hWork₀ k)
  · obtain ⟨k, hk⟩ := h
    exact hOff (he.symm ▸ hk ▸ hWork₁ k)
  · exact hOffAttempt (he.symm ▸ h)

end MarkedReplyPorts

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePrepassLayout


set_option autoImplicit false
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket SourceMarkNativeTicket NativeMarkedKeepLayout
open NativeTapeTemplate

abbrev protectedWidth (original rounds bits : ℕ) := original + rounds * (tagSampleBits bits + (19 + 1))

/-- The verifier's original tape and the independent diagnosis and
continuation coins fit before the retained mark/family work and zero wire. -/
abbrev width (original rounds K bits : ℕ) := protectedWidth original rounds bits + K * MarkFamilySlot.width bits + 1

def protectedCoins (original rounds K bits : ℕ) :
    Fin (protectedWidth original rounds bits) ↪ Fin (width original rounds K bits) :=
  (coreWire _ _).trans (coreWire _ 1)

def originalCoins (original rounds K bits : ℕ) : Fin original ↪ Fin (width original rounds K bits) :=
  (coreWire _ _).trans (protectedCoins original rounds K bits)

def ticketBank (original rounds K bits : ℕ) :
    Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin (width original rounds K bits) :=
  (finProdFinEquiv.toEmbedding.trans (packetWire _ _)).trans (coreWire _ 1)

theorem protectedCoins_off_ticketBank (original rounds K bits : ℕ) (j : Fin (protectedWidth original rounds bits)) :
    protectedCoins original rounds K bits j ∉ Set.range (ticketBank original rounds K bits) := by
  rintro ⟨k,hk⟩
  have h := congrArg Fin.val hk
  change protectedWidth original rounds bits + (finProdFinEquiv k).val = j.val at h
  omega

def attemptCoins (original rounds K bits : ℕ) (i : Fin rounds) :
    Fin (tagSampleBits bits + (19 + 1)) ↪ Fin (width original rounds K bits) :=
  let row : Fin (tagSampleBits bits + (19 + 1)) ↪ Fin rounds × Fin (tagSampleBits bits + (19 + 1)) :=
    ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩
  (row.trans (finProdFinEquiv.toEmbedding.trans (packetWire _ _))).trans (protectedCoins original rounds K bits)

def diagnosisCoins (original rounds K bits : ℕ) (i : Fin rounds) :
    Fin (tagSampleBits bits) ↪ Fin (width original rounds K bits) :=
  (coreWire _ _).trans (attemptCoins original rounds K bits i)

def twirlCoins (original rounds K bits : ℕ) (i : Fin rounds) :
    Fin 19 ↪ Fin (width original rounds K bits) :=
  ((coreWire 19 1).trans (packetWire _ (19+1))).trans (attemptCoins original rounds K bits i)

def phaseCoin (original rounds K bits : ℕ) (i : Fin rounds) : Fin (width original rounds K bits) :=
  attemptCoins original rounds K bits i (packetWire _ (19+1) (packetWire 19 1 0))

def zeroWire (original rounds K bits : ℕ) : Fin (width original rounds K bits) :=
  packetWire _ 1 0

def tapeLayout (original rounds K bits : ℕ) : NativeMarkedTapeLayout original K (width original rounds K bits) :=
  markedTicketTapeLayout (ticketBank original rounds K bits) (originalCoins original rounds K bits)

def marks (original rounds K bits : ℕ) : Fin K ↪ Fin (width original rounds K bits) :=
  markedTicketMarkBank (ticketBank original rounds K bits)

def families (original rounds K bits : ℕ) : Fin K × Fin 121 ↪ Fin (width original rounds K bits) :=
  markedTicketFamilyBank (ticketBank original rounds K bits)

def fairCoins (original rounds K bits : ℕ) :
    Fin (protectedWidth original rounds bits + K * (bits + bits)) ↪ Fin (width original rounds K bits) :=
  markedSourceFairArray (ticketBank original rounds K bits) (protectedCoins original rounds K bits)
    (protectedCoins_off_ticketBank original rounds K bits)

/-- The fair source seed and independent native mark draws are installed
before the original scheduled message compilation reads any address. -/
noncomputable def circuit (original rounds K bits d : ℕ) : Layered (width original rounds K bits) :=
  fairTapeCircuit (fairCoins original rounds K bits) ++ markedTicketTapeCircuit (ticketBank original rounds K bits) d

theorem circuit_mass (original rounds K bits d : ℕ) (hd : d ≤ K)
    (seed : Qubits (protectedWidth original rounds bits)) (target : Fin K → Bool × Option SourceDefectFamily) :
    let A := markedTicketTapeLayout (ticketBank original rounds K bits) (protectedCoins original rounds K bits)
    let ψ := runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits))
    (∑ x : Qubits (width original rounds K bits), if decide (x ∘ protectedCoins original rounds K bits = seed ∧
        ∀ i, ((A.read x).marks i,(A.read x).families i) = target i) then ‖ψ x‖^2 else 0) =
      (2^protectedWidth original rounds bits : ℝ)⁻¹ * ∏ i,
        FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false (target i).1 *
        ((sourceDefectFamilyTicketCount (2^bits) (target i).2 : ℝ)/(2^bits : ℕ)) := by
  classical
  have h := markedSourceFairArray_mass (ticketBank original rounds K bits) (protectedCoins original rounds K bits)
    (protectedCoins_off_ticketBank original rounds K bits) d hd seed target
  dsimp only at h ⊢
  simpa only [circuit,List.foldl_append,runLayered,fairCoins] using h

/-- All formatter work banks sit after the initial protected tape and
before the scheduled original message and raw-reply banks. -/
abbrev formatWidth (diagnosis continuation policy : ℕ) := diagnosis + continuation + policy

abbrev baseWidth (original rounds K bits diagnosis continuation policy : ℕ) :=
  width original rounds K bits + rounds * formatWidth diagnosis continuation policy

def initialInBase (original rounds K bits diagnosis continuation policy : ℕ) :
    Fin (width original rounds K bits) ↪ Fin (baseWidth original rounds K bits diagnosis continuation policy) :=
  coreWire _ _

def formatInBase (original rounds K bits diagnosis continuation policy : ℕ) (i : Fin rounds) :
    Fin (formatWidth diagnosis continuation policy) ↪ Fin (baseWidth original rounds K bits diagnosis continuation policy) :=
  let row : Fin (formatWidth diagnosis continuation policy) ↪ Fin rounds × Fin (formatWidth diagnosis continuation policy) :=
    ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩
  row.trans (finProdFinEquiv.toEmbedding.trans (packetWire _ _))

theorem initialInBase_off_formatInBase (original rounds K bits diagnosis continuation policy : ℕ) (i : Fin rounds)
    (j : Fin (width original rounds K bits)) :
    initialInBase original rounds K bits diagnosis continuation policy j ∉
      Set.range (formatInBase original rounds K bits diagnosis continuation policy i) := by
  rintro ⟨k,hk⟩
  have h := congrArg Fin.val hk
  change width original rounds K bits + (finProdFinEquiv (i,k)).val = j.val at h
  omega

theorem formatInBase_disjoint (original rounds K bits diagnosis continuation policy : ℕ) (i j : Fin rounds) (h : i ≠ j) :
    Disjoint (Set.range (formatInBase original rounds K bits diagnosis continuation policy i))
      (Set.range (formatInBase original rounds K bits diagnosis continuation policy j)) := by
  apply Set.disjoint_left.mpr
  rintro k ⟨a,ha⟩ ⟨b,hb⟩
  let base := width original rounds K bits
  let W := formatWidth diagnosis continuation policy
  have e : packetWire base (rounds*W) (finProdFinEquiv (i,a)) =
      packetWire base (rounds*W) (finProdFinEquiv (j,b)) := ha.trans hb.symm
  exact h (congrArg Prod.fst (finProdFinEquiv.injective ((packetWire base (rounds*W)).injective e)))

/-- The complete initial state is placed before both the formatter work
and the literal scheduled messages. The live prover core starts blank. -/
def initialPlace (n original rounds K bits diagnosis continuation policy reserved : ℕ) :
    Fin (width original rounds K bits) ↪
      Fin (arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)) :=
  (initialInBase original rounds K bits diagnosis continuation policy).trans
    (markedFormatterBaseWire n rounds (baseWidth original rounds K bits diagnosis continuation policy) reserved)

noncomputable def placedCircuit (n original rounds K bits diagnosis continuation policy reserved d : ℕ) :
    Layered (arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)) :=
  Steane.embedCircuit (initialPlace n original rounds K bits diagnosis continuation policy reserved)
    (circuit original rounds K bits d)

theorem placedCircuit_run (n original rounds K bits diagnosis continuation policy reserved d : ℕ) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let place := initialPlace n original rounds K bits diagnosis continuation policy reserved
    runLayered (placedCircuit n original rounds K bits diagnosis continuation policy reserved d)
        (zeroState (arenaWidth n rounds (base+reserved))) =
      Steane.onRegister place (runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits))) := by
  intro base place
  have hZero : zeroState (arenaWidth n rounds (base+reserved)) =
      Steane.onRegister place (zeroState (width original rounds K bits)) := (Steane.onRegister_zero place).symm
  rw [hZero,placedCircuit]
  exact Steane.run_onRegister place _ _

theorem placedCircuit_blank (n original rounds K bits diagnosis continuation policy reserved d : ℕ) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let place := initialPlace n original rounds K bits diagnosis continuation policy reserved
    ∀ (x : Qubits (arenaWidth n rounds (base+reserved))) (j : Fin (arenaWidth n rounds (base+reserved))),
      runLayered (placedCircuit n original rounds K bits diagnosis continuation policy reserved d)
          (zeroState (arenaWidth n rounds (base+reserved))) x ≠ 0 →
      j ∉ Set.range place → x j = false := by
  intro base place x j hx hj
  rw [placedCircuit_run] at hx
  change Steane.onRegister place _ x ≠ 0 at hx
  by_contra h
  have hOutside : ¬Steane.outsideZero place x := fun hz => h (hz j hj)
  exact hx (by simp only [Steane.onRegister,if_neg hOutside])

/-- The dedicated zero carry is initialized outside every fair tape and
ticket comparator in the actual source prepass. -/
theorem placedCircuit_zeroWire (n original rounds K bits diagnosis continuation policy reserved d : ℕ) (hd : d ≤ K) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let place := initialPlace n original rounds K bits diagnosis continuation policy reserved
    ∀ x : Qubits (arenaWidth n rounds (base+reserved)),
      runLayered (placedCircuit n original rounds K bits diagnosis continuation policy reserved d)
        (zeroState (arenaWidth n rounds (base+reserved))) x ≠ 0 → x (place (zeroWire original rounds K bits)) = false := by
  intro base place x hx
  have hRun (a b : Layered (width original rounds K bits)) (ψ : QState (width original rounds K bits)) :
      runLayered (a++b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..
  have hLocal : runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits)) (x ∘ place) ≠ 0 := by
    intro h
    rw [placedCircuit_run] at hx
    change Steane.onRegister place (runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits))) x ≠ 0 at hx
    exact hx (by simp [Steane.onRegister,h])
  rw [circuit,hRun] at hLocal
  obtain ⟨_,_,hBlank⟩ := markedSourceFairArray_occupied (ticketBank original rounds K bits) (protectedCoins original rounds K bits)
    (protectedCoins_off_ticketBank original rounds K bits) d hd (x ∘ place) hLocal
  apply hBlank
  · rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change protectedWidth original rounds bits + (finProdFinEquiv j).val = protectedWidth original rounds bits + K*MarkFamilySlot.width bits at h
    have hj' := (finProdFinEquiv j).isLt
    omega
  · rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change j.val = protectedWidth original rounds bits + K*MarkFamilySlot.width bits at h
    omega

/-- The initial occupied branches give the literal mark and one-hot
family readouts on the same placed private tape. -/
theorem placedCircuit_records (n original rounds K bits diagnosis continuation policy reserved d : ℕ) (hd : d ≤ K) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let place := initialPlace n original rounds K bits diagnosis continuation policy reserved
    let A := tapeLayout original rounds K bits
    ∀ x : Qubits (arenaWidth n rounds (base+reserved)),
    let v := x ∘ place
    let tape := A.read v
    runLayered (placedCircuit n original rounds K bits diagnosis continuation policy reserved d)
      (zeroState (arenaWidth n rounds (base+reserved))) x ≠ 0 →
      (∀ i, v (marks original rounds K bits i) = tape.marks i) ∧
      ∀ i j, v (families original rounds K bits (i,j)) = decide (sourceDefectFamilyIndex (tape.families i) = j) := by
  intro base place A x v tape hx
  rw [placedCircuit_run] at hx
  have h : runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits)) v ≠ 0 := by
    intro hZero
    apply hx
    unfold Steane.onRegister
    split
    · exact hZero
    · rfl
  have hRun : runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits)) =
      runLayered (markedTicketTapeCircuit (ticketBank original rounds K bits) d)
        (runLayered (fairTapeCircuit (fairCoins original rounds K bits)) (zeroState (width original rounds K bits))) :=
    List.foldl_append ..
  rw [hRun] at h
  obtain ⟨hMarks,hFamilies,_⟩ := markedSourceFairArray_occupied (ticketBank original rounds K bits)
    (protectedCoins original rounds K bits) (protectedCoins_off_ticketBank original rounds K bits) d hd v h
  exact ⟨hMarks,hFamilies⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end


