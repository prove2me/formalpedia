-- Prove2me | Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
-- name    : CVQC_StatePreparation_9c0aac89d2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T00:47:52.352953+00:00
-- url     : https://prove2.me/theorems/50e9301d-3423-556a-a2a8-0e432993a475
-- title:
--   RSP Attempt Replay
-- statement:
--   - **RSP Attempt Replay.** The computation qubit is either a dummy Z preparation or an equatorial preparation. Tag bases are drawn independently of the computation mode.
--   - **RSP Tag Schedule.** The four forward Margulis–Gabber–Galil maps. Their inverses determine the incoming edges and are used to identify the individual qubit ports.
--   - **RSP Verifier Prefix.** Locate the six nonoverlapping fair-coin fields for one attempt.
--   - **RSP Parameter Complexity.** The complete tape length and the source round count each have uniform polynomial-time arithmetic on their original public unary parameters.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPAttemptReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAttemptReplay.lean), [Lem_QSampVerif_RSPTagSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagSchedule.lean), [Lem_QSampVerif_RSPVerifierPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPVerifierPrefix.lean), [Lem_QSampVerif_RSPParameterComplexity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPParameterComplexity.lean), [Lem_QSampVerif_RSPTapeField](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTapeField.lean), [Lem_QSampVerif_RSPVerifierChoices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPVerifierChoices.lean), [Lem_QSampVerif_RSPAttemptCoinFields](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAttemptCoinFields.lean), [Lem_QSampVerif_RSPIndexedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndexedReplay.lean), [Lem_QSampVerif_RSPQuestionSampler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPQuestionSampler.lean), [Lem_QSampVerif_RSPEncryptedPacket](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPEncryptedPacket.lean), [Lem_QSampVerif_RSPKeepSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPKeepSchedule.lean), [Lem_QSampVerif_RSPRequestCodes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRequestCodes.lean), [Lem_QSampVerif_RSPRequestRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRequestRuntime.lean), [Lem_QSampVerif_RSPAttemptReplies](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAttemptReplies.lean), [Lem_QSampVerif_RSPVoteRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPVoteRuntime.lean), [Lem_QSampVerif_RSPCounterRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCounterRuntime.lean), [Lem_QSampVerif_RSPCounterDecision](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCounterDecision.lean), [Lem_QSampVerif_RSPNextSelection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNextSelection.lean), [Lem_QSampVerif_RSPTagMessageRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagMessageRuntime.lean), [Lem_QSampVerif_RSPNextRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNextRuntime.lean), [Lem_QSampVerif_RSPGrid](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPGrid.lean), [Lem_QSampVerif_RSPPublicSetup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPublicSetup.lean), [Lem_QSampVerif_HNSourceCompiledCompleteness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceCompiledCompleteness.lean), [Lem_QSampVerif_RSPSetupCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPSetupCompiler.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAttemptReplay.lean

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

import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586
import Definitions.hex_16.hex_3c.Def_CVQC_StatePreparation_acb4759610
import Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_a7.hex_9d.Def_QSampVerif_mggGraph
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_78.hex_eb.Def_CVQC_StatePreparation_3a8efd0cdb
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_1d.hex_91.Def_CVQC_StatePreparation_6a1ecef70f
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
import Definitions.hex_dc.hex_26.Def_CVQC_StatePreparation_7cfb3070fa


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPAttemptReplay


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- The computation qubit is either a dummy Z preparation or an equatorial
preparation. Tag bases are drawn independently of the computation mode. -/
inductive RSPComputationMode
  | computational
  | equatorial
  deriving DecidableEq

def RSPComputationMode.axis (mode : RSPComputationMode) (choice : Fin 4) : Axis :=
  match mode with
  | .computational => Z
  | .equatorial => ![X, Y, F, G] choice

/-- Extra fair bits for eight independent choices from five tag bases. -/
abbrev tagSampleBits (bits : ℕ) : ℕ := bits + 19

def sampleRSPTagAxes (bits : ℕ) (seed : Qubits (tagSampleBits bits)) : Fin 8 → Axis :=
  letI : NeZero (5 ^ 8 : ℕ) := ⟨by decide⟩
  finFunctionFinEquiv.symm (residueTicket (bitsEquivFin (tagSampleBits bits) seed))

def rspPreparationAxes (mode : RSPComputationMode) (choice : Fin 4) (tags : Fin 8 → Axis) : Fin 9 → Axis :=
  Fin.cons (mode.axis choice) tags

@[simp] theorem rspPreparationAxes_computation (mode : RSPComputationMode) (choice : Fin 4) (tags : Fin 8 → Axis) :
    rspPreparationAxes mode choice tags 0 = mode.axis choice := rfl

@[simp] theorem rspPreparationAxes_tag (mode : RSPComputationMode) (choice : Fin 4) (tags : Fin 8 → Axis) (i : Fin 8) :
    rspPreparationAxes mode choice tags i.succ = tags i := rfl

inductive RSPAttemptRequest
  | test (trial : Trial 9)
  | prepare (axes : Fin 9 → Axis)

def RSPAttemptRequest.first : RSPAttemptRequest → Question 9
  | .test trial => trial.first
  | .prepare axes => preparationQuestion 9 axes

/-- Reserve a second reply slot in the fixed-round verifier. A preparation
uses an empty verifier message and its second reply is ignored. -/
def RSPAttemptRequest.secondMessage : RSPAttemptRequest → Str
  | .test trial => trial.second.code
  | .prepare _ => []

@[ext] structure RSPAttemptCoins (S : QFHEScheme) (κ L bits : ℕ) where
  keep : Qubits bits
  test : Qubits (bits + 120)
  tags : Qubits (tagSampleBits bits)
  equatorial : Qubits 2
  keygen : Qubits (S.genCoins κ L)
  encrypt : Qubits (S.encCoins κ (Question.frameWidth 9))

structure RSPRetainedPreparation where
  attempt : ℕ
  axes : Fin 9 → Axis
  label : Qubits 9

/-- Store retained preparations in reverse order for constant-time update.
The attempt indices locate their still-live prover data for the tag stage. -/
structure RSPAttemptLog where
  attempts : ℕ
  tests : ℕ
  wins : ℕ
  retained : List RSPRetainedPreparation

def RSPAttemptLog.empty : RSPAttemptLog := ⟨0, 0, 0, []⟩

def rspAttemptRequestAtCount {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (retained : ℕ) (r : RSPAttemptCoins S κ L bits) : RSPAttemptRequest :=
  if rspChoosePreparation C₀ modes.length d r.keep then
    let mode := modes.getD retained .computational
    .prepare (rspPreparationAxes mode (bitsEquivFin 2 r.equatorial) (sampleRSPTagAxes bits r.tags))
  else
    .test (sourceTrial (sampleSourceCoins (bits + 120) r.test))

def rspAttemptRequest {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (r : RSPAttemptCoins S κ L bits) : RSPAttemptRequest :=
  rspAttemptRequestAtCount C₀ d modes log.retained.length r

/-- The original two-field (evaluation key, ciphertext question) packet. -/
def rspAttemptFirstPacket {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest)
    (r : RSPAttemptCoins S κ L bits) : Str :=
  let (sk, ek) := S.gen κ L (List.ofFn r.keygen)
  let msg := A.first.fixedCode (Question.frameWidth 9)
  tup [ek, S.enc κ sk msg (List.ofFn r.encrypt)]

def rspAttemptDecode {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (A : RSPAttemptRequest) (r : RSPAttemptCoins S κ L bits) (raw : Str) : Str :=
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  decode S sk (A.first.fixedCode (Question.frameWidth 9)) (rspAttemptFirstPacket A r) raw

theorem rspAttemptDecode_eq_original {S : QFHEScheme} {κ L bits answers : ℕ} (decode : RSPFirstDecoder)
    (A : RSPAttemptRequest) (r : RSPAttemptCoins S κ L bits) (a : Qubits answers) :
    rspAttemptDecode decode A r (List.ofFn a) =
      compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (r.keygen, r.encrypt, a)
        (A.first.fixedCode (Question.frameWidth 9)) decode := rfl

def rspRecordAttempt (K : ℕ) (log : RSPAttemptLog) (A : RSPAttemptRequest) (decoded second : Str) : RSPAttemptLog :=
  match A with
  | .test trial =>
    { log with
      attempts := log.attempts + 1, tests := log.tests + 1,
      wins := log.wins + (trial.acceptsReport decoded second).toNat }
  | .prepare axes =>
    { log with
      attempts := log.attempts + 1,
      retained := if log.retained.length < K then
        ⟨log.attempts, axes, fun i => decoded.getD i.val false⟩ :: log.retained
      else log.retained }

def rspReplayAttempt {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (r : RSPAttemptCoins S κ L bits) (reply : Str × Str) : RSPAttemptLog :=
  let A := rspAttemptRequest C₀ d modes log r
  rspRecordAttempt modes.length log A (rspAttemptDecode decode A r reply.1) reply.2

def rspReplayAttempts {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (transcript : List (RSPAttemptCoins S κ L bits × (Str × Str))) : RSPAttemptLog :=
  transcript.foldl (fun state record => rspReplayAttempt decode C₀ d modes state record.1 record.2) log

theorem rspRecordAttempt_count (K : ℕ) (log : RSPAttemptLog) (A : RSPAttemptRequest) (decoded second : Str) :
    (rspRecordAttempt K log A decoded second).attempts = log.attempts + 1 := by cases A <;> rfl

theorem rspRecordAttempt_invariants (K : ℕ) (log : RSPAttemptLog) (A : RSPAttemptRequest) (decoded second : Str)
    (hKeep : log.retained.length ≤ K) (hWins : log.wins ≤ log.tests) (hTests : log.tests ≤ log.attempts) :
    let next := rspRecordAttempt K log A decoded second
    next.retained.length ≤ K ∧ next.wins ≤ next.tests ∧ next.tests ≤ next.attempts := by
  cases A with
  | test trial =>
    have hBit : (trial.acceptsReport decoded second).toNat ≤ 1 := by cases trial.acceptsReport decoded second <;> decide
    simp only [rspRecordAttempt]
    omega
  | prepare axes =>
    simp only [rspRecordAttempt]
    split <;> simp_all <;> omega

theorem rspReplayAttempts_count {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (tr : List (RSPAttemptCoins S κ L bits × (Str × Str))) :
    (rspReplayAttempts decode C₀ d modes log tr).attempts = log.attempts + tr.length := by
  induction tr generalizing log with
  | nil => simp [rspReplayAttempts]
  | cons row tr ih =>
    change (rspReplayAttempts decode C₀ d modes (rspReplayAttempt decode C₀ d modes log row.1 row.2) tr).attempts = _
    rw [ih]
    simp only [rspReplayAttempt, rspRecordAttempt_count, List.length_cons]
    omega

theorem rspReplayAttempts_invariants {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (tr : List (RSPAttemptCoins S κ L bits × (Str × Str)))
    (hKeep : log.retained.length ≤ modes.length) (hWins : log.wins ≤ log.tests) (hTests : log.tests ≤ log.attempts) :
    let out := rspReplayAttempts decode C₀ d modes log tr
    out.retained.length ≤ modes.length ∧ out.wins ≤ out.tests ∧ out.tests ≤ out.attempts := by
  induction tr generalizing log with
  | nil => exact ⟨hKeep, hWins, hTests⟩
  | cons row tr ih =>
    let new := rspReplayAttempt decode C₀ d modes log row.1 row.2
    have hNew : new.retained.length ≤ modes.length ∧ new.wins ≤ new.tests ∧ new.tests ≤ new.attempts :=
      rspRecordAttempt_invariants modes.length log _ _ _ hKeep hWins hTests
    exact ih new hNew.1 hNew.2.1 hNew.2.2

def rspAttemptChecks (C₀ d K : ℕ) (log : RSPAttemptLog) : Bool :=
  decide (K ≤ log.retained.length) && rspScoreAccepted C₀ K d log.tests log.wins

theorem rspAttemptChecks_iff (C₀ d K : ℕ) (log : RSPAttemptLog) (hCal : 0 < rspCalibrationNumerator C₀ K d) :
    rspAttemptChecks C₀ d K log = true ↔
      K ≤ log.retained.length ∧
      ((22 + Real.sqrt 2) / 24) * (log.tests : ℝ) - log.wins ≤
        rspScoreTolerance C₀ K d * rspAttemptCount C₀ K d := by
  simp only [rspAttemptChecks, Bool.and_eq_true, decide_eq_true_eq, rspScoreAccepted_iff C₀ K d _ _ hCal]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagSchedule


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

abbrev RSPTagVertex (r : ℕ) := ZMod r × ZMod r
abbrev RSPTagEdge (r : ℕ) := RSPTagVertex r × Fin 4

/-- The four forward Margulis–Gabber–Galil maps. Their inverses determine
the incoming edges and are used to identify the individual qubit ports. -/
def rspTagForward (r : ℕ) (direction : Fin 4) : Equiv.Perm (RSPTagVertex r) where
  toFun v := ![(v.1 + 2 * v.2, v.2), (v.1 + (2 * v.2 + 1), v.2),
    (v.1, v.2 + 2 * v.1), (v.1, v.2 + (2 * v.1 + 1))] direction
  invFun v := ![(v.1 - 2 * v.2, v.2), (v.1 - (2 * v.2 + 1), v.2),
    (v.1, v.2 - 2 * v.1), (v.1, v.2 - (2 * v.1 + 1))] direction
  left_inv := by
    rintro ⟨x, y⟩
    fin_cases direction <;> simp
  right_inv := by
    rintro ⟨x, y⟩
    fin_cases direction <;> simp

/-- Position each outgoing and incoming incidence at a distinct private
tag qubit. This also gives two distinct ports for self-loops. -/
def rspTagPort (r : ℕ) : (RSPTagEdge r × Bool) ≃ (RSPTagVertex r × Fin 8) :=
  let encode : (Fin 4 ⊕ Fin 4) ≃ Fin 8 := finSumFinEquiv
  { toFun := fun e =>
      if e.2 then (rspTagForward r e.1.2 e.1.1, encode (.inr e.1.2))
      else (e.1.1, encode (.inl e.1.2))
    invFun := fun p =>
      match encode.symm p.2 with
      | .inl i => ((p.1, i), false)
      | .inr i => (((rspTagForward r i).symm p.1, i), true)
    left_inv := by
      rintro ⟨⟨v, i⟩, b⟩
      cases b <;> simp [encode]
    right_inv := by
      rintro ⟨v, j⟩
      obtain ⟨i, rfl⟩ := encode.surjective j
      cases i <;> simp [encode] }

theorem rspTagPort_left (r : ℕ) (e : RSPTagEdge r) : (rspTagPort r (e, false)).1 = e.1 := rfl

theorem rspTagPort_right (r : ℕ) (e : RSPTagEdge r) :
    (rspTagPort r (e, true)).1 = rspTagForward r e.2 e.1 := rfl

theorem rspTagEdge_distinct_ports (r : ℕ) (e : RSPTagEdge r) :
    rspTagPort r (e, false) ≠ rspTagPort r (e, true) := by
  intro h
  exact Bool.noConfusion (congrArg Prod.snd ((rspTagPort r).injective h))

/-- These incidences enumerate the same multigraph as Definition 3.14,
including multiplicities when modular arithmetic creates parallel edges. -/
theorem rspTagSchedule_eq_mggGraph (r : ℕ) [NeZero r] :
    (mggGraph r).edges = (Finset.univ : Finset (RSPTagVertex r)).val.bind fun v =>
      ((List.finRange 4).map fun i => s(v, rspTagForward r i v)) := by
  unfold mggGraph
  congr 1

/-- The verifier checks only equal X, Y, or Z tag bases. The Y eigenvalue
bit is the complement of the XOR of the two actual Bell report bits. -/
def rspTagEdgeAccepted (left right : Axis × Bool) (rawX rawZ : Bool) : Bool :=
  if left.1 = right.1 then
    if left.1 = X then xor left.2 right.2 == rawX
    else if left.1 = Y then xor left.2 right.2 == !(xor rawX rawZ)
    else if left.1 = Z then xor left.2 right.2 == rawZ
    else true
  else true

theorem rspTagEdgeAccepted_equal (w : Axis) (a b rawX rawZ : Bool) :
    rspTagEdgeAccepted (w, a) (w, b) rawX rawZ = true ↔
      (w = X → xor a b = rawX) ∧
      (w = Y → xor a b = !(xor rawX rawZ)) ∧
      (w = Z → xor a b = rawZ) := by
  fin_cases w <;> simp [rspTagEdgeAccepted, X, Y, Z, Fin.ext_iff]

theorem rspTagEdgeAccepted_mixed (left right : Axis × Bool) (rawX rawZ : Bool) (h : left.1 ≠ right.1) :
    rspTagEdgeAccepted left right rawX rawZ = true := if_neg h

/-- Lookup follows chronological keep order and uses one distinct qubit
per incidence, offset by the computation qubit at coordinate zero. -/
def rspTagPrivateLabel (r : ℕ) (log : RSPAttemptLog) (p : RSPTagVertex r × Fin 8) : Axis × Bool :=
  let index := p.1.1.val * r + p.1.2.val
  match log.retained.reverse[index]? with
  | none => (Z, false)
  | some kept => (kept.axes p.2.succ, kept.label p.2.succ)

def rspTagEdgeReportIndex (r : ℕ) (e : RSPTagEdge r) : ℕ :=
  2 * (4 * (e.1.1.val * r + e.1.2.val) + e.2.val)

def rspTagReplyAccepted (r : ℕ) [NeZero r] (log : RSPAttemptLog) (raw : Str) : Bool :=
  decide (8 * r ^ 2 ≤ raw.length) &&
    (List.finRange r).all fun x =>
      (List.finRange r).all fun y =>
        (List.finRange 4).all fun i =>
          let e : RSPTagEdge r := ((x.val, y.val), i)
          let j := rspTagEdgeReportIndex r e
          rspTagEdgeAccepted (rspTagPrivateLabel r log (rspTagPort r (e, false)))
            (rspTagPrivateLabel r log (rspTagPort r (e, true))) (raw.getD j false) (raw.getD (j + 1) false)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPVerifierPrefix


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

def rspAttemptCoinWidth (S : QFHEScheme) (κ L bits : ℕ) : ℕ :=
  bits + (bits + 120) + tagSampleBits bits + 2 +
    S.genCoins κ L + S.encCoins κ (Question.frameWidth 9)

private def cvqcPrivate3_rspCoinField (raw : Str) (offset width : ℕ) : Qubits width :=
  fun i => raw.getD (offset + i.val) false

/-- Locate the six nonoverlapping fair-coin fields for one attempt. -/
def rspAttemptCoinsAt (S : QFHEScheme) (κ L bits attempt : ℕ) (raw : Str) : RSPAttemptCoins S κ L bits :=
  let start := attempt * rspAttemptCoinWidth S κ L bits
  let atTest := start + bits
  let atTag := atTest + (bits + 120)
  let atEquator := atTag + tagSampleBits bits
  let atKeygen := atEquator + 2
  let atEncrypt := atKeygen + S.genCoins κ L
  { keep := cvqcPrivate3_rspCoinField raw start bits
    test := cvqcPrivate3_rspCoinField raw atTest (bits + 120)
    tags := cvqcPrivate3_rspCoinField raw atTag (tagSampleBits bits)
    equatorial := cvqcPrivate3_rspCoinField raw atEquator 2
    keygen := cvqcPrivate3_rspCoinField raw atKeygen (S.genCoins κ L)
    encrypt := cvqcPrivate3_rspCoinField raw atEncrypt (S.encCoins κ (Question.frameWidth 9)) }

theorem rspAttemptCoinsAt_encrypt_index (S : QFHEScheme) (κ L bits attempt : ℕ) (raw : Str)
    (i : Fin (S.encCoins κ (Question.frameWidth 9))) :
    (rspAttemptCoinsAt S κ L bits attempt raw).encrypt i =
      raw.getD (attempt * rspAttemptCoinWidth S κ L bits +
        (bits + (bits + 120) + tagSampleBits bits + 2 + S.genCoins κ L) + i.val) false := by
  simp only [rspAttemptCoinsAt, cvqcPrivate3_rspCoinField, add_assoc]

/-- Extra private randomness after a complete source prefix leaves every one
of its attempt coins exactly the same. -/
theorem rspAttemptCoinsAt_append (S : QFHEScheme) (κ L bits N attempt : ℕ)
    (pre suffix : Str) (hLength : pre.length = N*rspAttemptCoinWidth S κ L bits) (hAttempt : attempt < N) :
    rspAttemptCoinsAt S κ L bits attempt (pre ++ suffix) = rspAttemptCoinsAt S κ L bits attempt pre := by
  have hFit : attempt*rspAttemptCoinWidth S κ L bits + rspAttemptCoinWidth S κ L bits ≤ pre.length := by
    rw [hLength,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hAttempt
  unfold rspAttemptCoinsAt cvqcPrivate3_rspCoinField
  dsimp only
  congr 1 <;> funext j <;> apply List.getD_append <;>
    have hj := j.isLt <;> unfold rspAttemptCoinWidth at hFit ⊢ <;> omega

/-- The fixed tape is exactly one independent block of multipurpose coins
per attempt. This equivalence keeps the same packing as the verifier. -/
def rspCoinTapeBlocks (N width : ℕ) : Qubits (N * width) ≃ (Fin N → Qubits width) where
  toFun tape attempt i := tape (finProdFinEquiv (attempt, i))
  invFun blocks i := blocks (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv tape := by
    funext i
    change tape (finProdFinEquiv (finProdFinEquiv.symm i)) = tape i
    rw [Equiv.apply_symm_apply]
  right_inv blocks := by
    funext attempt i
    change blocks (finProdFinEquiv.symm (finProdFinEquiv (attempt, i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (attempt, i))).2 = _
    rw [Equiv.symm_apply_apply]

theorem rspCoinTapeBlocks_sum (N width : ℕ) (f : Fin N → Qubits width → ℝ) :
    (∑ tape : Qubits (N * width), ∏ j, f j (rspCoinTapeBlocks N width tape j)) = ∏ j, ∑ coin, f j coin := by
  calc
    _ = ∑ blocks : Fin N → Qubits width, ∏ j, f j (blocks j) :=
      (rspCoinTapeBlocks N width).sum_comp _
    _ = _ := (Fintype.prod_sum f).symm

private theorem cvqcPrivate3_rspCoinField_read_block {N width w : ℕ} (tape : Qubits (N * width))
    (attempt : Fin N) (offset : ℕ) (hFit : offset + w ≤ width) :
    cvqcPrivate3_rspCoinField (List.ofFn tape) (attempt.val * width + offset) w =
      cvqcPrivate3_rspCoinField (List.ofFn (rspCoinTapeBlocks N width tape attempt)) offset w := by
  funext i
  let j : Fin width := ⟨offset + i.val, by have h := i.isLt; omega⟩
  let k := finProdFinEquiv (attempt, j)
  have hIndex : k.val = attempt.val * width + offset + i.val := by
    change offset + i.val + width * attempt.val = _
    ac_rfl
  unfold cvqcPrivate3_rspCoinField
  rw [← hIndex, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.getElem?_ofFn]
  rw [dif_pos k.isLt, dif_pos j.isLt]
  rfl

theorem rspAttemptCoinsAt_block (S : QFHEScheme) (κ L bits N : ℕ)
    (tape : Qubits (N * rspAttemptCoinWidth S κ L bits)) (attempt : Fin N) :
    rspAttemptCoinsAt S κ L bits attempt.val (List.ofFn tape) =
      rspAttemptCoinsAt S κ L bits 0 (List.ofFn (rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits) tape attempt)) := by
  let W := rspAttemptCoinWidth S κ L bits
  have hRead (offset w : ℕ) (hFit : offset + w ≤ W) := cvqcPrivate3_rspCoinField_read_block tape attempt offset hFit
  apply RSPAttemptCoins.ext <;> simp only [rspAttemptCoinsAt, Nat.zero_mul, zero_add, add_assoc]
  · simpa only [Nat.add_zero] using hRead 0 bits (by unfold W rspAttemptCoinWidth; omega)
  · exact hRead bits (bits + 120) (by unfold W rspAttemptCoinWidth; omega)
  · simpa only [add_assoc] using hRead (bits + (bits + 120)) (tagSampleBits bits) (by unfold W rspAttemptCoinWidth; omega)
  · simpa only [add_assoc] using hRead (bits + (bits + 120) + tagSampleBits bits) 2 (by unfold W rspAttemptCoinWidth; omega)
  · simpa only [add_assoc] using hRead (bits + (bits + 120) + tagSampleBits bits + 2) (S.genCoins κ L)
      (by unfold W rspAttemptCoinWidth; omega)
  · simpa only [add_assoc] using hRead (bits + (bits + 120) + tagSampleBits bits + 2 + S.genCoins κ L)
      (S.encCoins κ (Question.frameWidth 9)) (by unfold W rspAttemptCoinWidth; omega)

def rspCompletedReplies : List Str → List (Str × Str)
  | first :: second :: rest => (first, second) :: rspCompletedReplies rest
  | _ => []

theorem rspCompletedReplies_length (raw : List Str) : (rspCompletedReplies raw).length = raw.length / 2 := by
  match raw with
  | [] => rfl
  | [_] => simp [rspCompletedReplies]
  | _ :: _ :: rest =>
    simp only [rspCompletedReplies, List.length_cons, rspCompletedReplies_length rest]
    omega

def rspPrefixRows (S : QFHEScheme) (κ L bits : ℕ) (coins : Str) (raw : List Str) :
    List (RSPAttemptCoins S κ L bits × (Str × Str)) :=
  (rspCompletedReplies raw).zipIdx.map fun p => (rspAttemptCoinsAt S κ L bits p.2 coins, p.1)

/-- Recompute the private completed-attempt log from the original random
tape and the clipped transcript. No secret record is transmitted. -/
def rspVerifierPrefixLog (S : QFHEScheme) (κ L bits C₀ d : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) : RSPAttemptLog :=
  rspReplayAttempts decode C₀ d modes RSPAttemptLog.empty (rspPrefixRows S κ L bits coins raw)

theorem rspVerifierPrefixLog_count (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) :
    (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).attempts = raw.length / 2 := by
  simp only [rspVerifierPrefixLog, rspReplayAttempts_count, RSPAttemptLog.empty, zero_add,
    rspPrefixRows, List.length_map, List.length_zipIdx, rspCompletedReplies_length]

/-- The tag message tells the prover which attempt banks were retained.
The prescribed bases, outcomes and scores stay in the private log. -/
def rspVerifierTagMessage (r : ℕ) (log : RSPAttemptLog) : Str :=
  tup [unary r, tup (log.retained.reverse.map fun kept => unary kept.attempt)]

/-- The source-stage verifier message in the fixed round interaction. The
Bell question follows the last complete attempt. -/
def rspVerifierNext (S : QFHEScheme) (κ L bits C₀ d r : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) : Str :=
  let N := rspAttemptCount C₀ modes.length d
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
  if log.attempts < N then
    let p := rspAttemptCoinsAt S κ L bits log.attempts coins
    let request := rspAttemptRequest C₀ d modes log p
    if raw.length % 2 = 0 then rspAttemptFirstPacket request p else request.secondMessage
  else if raw.length = 2 * N ∧ rspAttemptChecks C₀ d modes.length log then rspVerifierTagMessage r log else []

/-- The exact Boolean decision after the source stage. It applies the
integer test-score check before the original private tag comparisons. -/
def rspVerifierAccepted (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r] (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) : Bool :=
  let N := rspAttemptCount C₀ modes.length d
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins (raw.take (2 * N))
  decide (raw.length = 2 * N + 1) && rspAttemptChecks C₀ d modes.length log &&
    rspTagReplyAccepted r log (raw.getD (2 * N) [])

theorem rspVerifierNext_first (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length / 2 < rspAttemptCount C₀ modes.length d) (hParity : raw.length % 2 = 0) :
    let state := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    let seed := rspAttemptCoinsAt S κ L bits (raw.length / 2) coins
    rspVerifierNext S κ L bits C₀ d r modes decode coins raw =
      rspAttemptFirstPacket (rspAttemptRequest C₀ d modes state seed) seed := by
  simp only [rspVerifierNext, rspVerifierPrefixLog_count, hRound, if_true, hParity]

theorem rspVerifierNext_second (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length / 2 < rspAttemptCount C₀ modes.length d) (hParity : raw.length % 2 = 1) :
    let state := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    let seed := rspAttemptCoinsAt S κ L bits (raw.length / 2) coins
    rspVerifierNext S κ L bits C₀ d r modes decode coins raw =
      (rspAttemptRequest C₀ d modes state seed).secondMessage := by
  simp only [rspVerifierNext, rspVerifierPrefixLog_count, hRound, if_true, hParity, Nat.one_ne_zero, if_false]

theorem rspVerifierNext_tag (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length = 2 * rspAttemptCount C₀ modes.length d) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    rspVerifierNext S κ L bits C₀ d r modes decode coins raw =
      if rspAttemptChecks C₀ d modes.length log then rspVerifierTagMessage r log else [] := by
  have hCount : ¬raw.length / 2 < rspAttemptCount C₀ modes.length d := by omega
  simp only [rspVerifierNext, rspVerifierPrefixLog_count]
  rw [if_neg hCount]
  simp only [hRound, true_and]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPParameterComplexity


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity UnaryTupleArithmetic

private theorem cvqcPrivate4_powerProgram {k : ℕ} {f : (Fin k → ℕ) → ℕ} (h : HasProgram f) (n : ℕ) :
    HasProgram (fun a => f a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (constant 1 : HasProgram (fun _ : Fin k → ℕ => 1))
  | succ n ih => simpa only [pow_succ] using mul ih h

theorem rspCalibrationNumerator_program :
    HasProgram (fun a : Fin 3 → ℕ => rspCalibrationNumerator (a 0) (a 1) (a 2)) :=
  mul (argument 0) (sub (mul (constant (2 * rspCalibrationScale)) (cvqcPrivate4_powerProgram (argument 1) 2))
    (cvqcPrivate4_powerProgram (argument 2) 2))

theorem rspKeepNumerator_program :
    HasProgram (fun a : Fin 3 → ℕ => rspKeepNumerator (a 1) (a 2)) :=
  mul (argument 1) (cvqcPrivate4_powerProgram (argument 2) 3)

theorem rspKeepDenominator_program :
    HasProgram (fun a : Fin 3 → ℕ => rspKeepDenominator (a 0) (a 1) (a 2)) :=
  cvqcPrivate4_powerProgram rspCalibrationNumerator_program 2

theorem rspAttemptCount_program :
    HasProgram (fun a : Fin 3 → ℕ => rspAttemptCount (a 0) (a 1) (a 2)) := by
  let den (a : Fin 3 → ℕ) := (a 2)^3
  have hDen : HasProgram den := cvqcPrivate4_powerProgram (argument 2) 3
  have hNumerator := mul (constant 4) (cvqcPrivate4_powerProgram rspCalibrationNumerator_program 2)
  have h := UnaryVariableDivision.div (sub (add hNumerator hDen) (constant 1)) hDen
  simpa only [rspAttemptCount, Nat.ceilDiv_eq_add_pred_div, rspKeepDenominator, den] using h

theorem rspAttemptRounds_program :
    HasProgram (fun a : Fin 3 → ℕ => 2 * rspAttemptCount (a 0) (a 1) (a 2) + 1) :=
  add (mul (constant 2) rspAttemptCount_program) (constant 1)

theorem rspGenCoinWidth_program {S : QFHEScheme} (hS : S.Efficient) {k : ℕ}
    {κ depth : (Fin k → ℕ) → ℕ} (hκ : HasProgram κ) (hDepth : HasProgram depth) :
    HasProgram (fun a => S.genCoins (κ a) (depth a)) := by
  obtain ⟨_, _, ⟨gen, hGen, hGenEq⟩, _⟩ := hS
  have hG : HasProgram (fun a : Fin 2 → ℕ => S.genCoins (a 0) (a 1)) := by
    refine ⟨gen, hGen, ?_⟩
    intro a
    change gen (tup [unary (a 0), unary (a 1)]) = _
    exact hGenEq _ _
  apply reindex hG (![κ, depth] : Fin 2 → (Fin k → ℕ) → ℕ)
  intro i
  fin_cases i
  · exact hκ
  · exact hDepth

theorem rspEncCoinWidth_program {S : QFHEScheme} (hS : S.Efficient) {k : ℕ}
    {κ : (Fin k → ℕ) → ℕ} (hκ : HasProgram κ) :
    HasProgram (fun a => S.encCoins (κ a) (Question.frameWidth 9)) := by
  obtain ⟨_, _, _, ⟨enc, hEnc, hEncEq⟩, _⟩ := hS
  have hE : HasProgram (fun a : Fin 2 → ℕ => S.encCoins (a 0) (a 1)) := by
    refine ⟨enc, hEnc, ?_⟩
    intro a
    change enc (tup [unary (a 0), unary (a 1)]) = _
    exact hEncEq _ _
  apply reindex hE (![κ, fun _ => Question.frameWidth 9] : Fin 2 → (Fin k → ℕ) → ℕ)
  intro i
  fin_cases i
  · exact hκ
  · exact constant _

theorem rspAttemptCoinWidth_program {S : QFHEScheme} (hS : S.Efficient) :
    HasProgram (fun a : Fin 3 → ℕ => rspAttemptCoinWidth S (a 0) (a 1) (a 2)) := by
  have hGenProgram : HasProgram (fun a : Fin 3 → ℕ => S.genCoins (a 0) (a 1)) :=
    rspGenCoinWidth_program hS (argument 0) (argument 1)
  have hEncProgram : HasProgram (fun a : Fin 3 → ℕ => S.encCoins (a 0) (Question.frameWidth 9)) :=
    rspEncCoinWidth_program hS (argument 0)
  have hBits : HasProgram (fun a : Fin 3 → ℕ => a 2) := argument 2
  have hTag : HasProgram (fun a : Fin 3 → ℕ => tagSampleBits (a 2)) := add hBits (constant 19)
  exact add (add (add (add (add hBits (add hBits (constant 120))) hTag) (constant 2)) hGenProgram) hEncProgram

/-- The complete tape length and the source round count each have uniform
polynomial-time arithmetic on their original public unary parameters. -/
theorem rspSourceCoinLen_program {S : QFHEScheme} (hS : S.Efficient) :
    HasProgram (fun a : Fin 6 → ℕ =>
      rspAttemptCount (a 0) (a 1) (a 2) * rspAttemptCoinWidth S (a 3) (a 4) (a 5)) := by
  let counts : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0, fun a => a 1, fun a => a 2]
  let sizes : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 3, fun a => a 4, fun a => a 5]
  have hCounts (i : Fin 3) : HasProgram (counts i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  have hSizes (i : Fin 3) : HasProgram (sizes i) := by
    fin_cases i
    · exact argument 3
    · exact argument 4
    · exact argument 5
  exact mul (reindex rspAttemptCount_program counts hCounts)
    (reindex (rspAttemptCoinWidth_program hS) sizes hSizes)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTapeField


set_option autoImplicit false

namespace QSampVerif.RSPTapeField

open QAlgorithms QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open Steane.UnaryTM2

private inductive cvqcPrivate5_Stack | input | skip | quota | reversed | output
  deriving DecidableEq

private instance cvqcPrivate5_instFintypeStack : Fintype cvqcPrivate5_Stack where
  elems := {.input, .skip, .quota, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate5_Label | readOffset | readWidth | drop | collect | copy
  deriving DecidableEq

private instance cvqcPrivate5_instFintypeLabel : Fintype cvqcPrivate5_Label where
  elems := {.readOffset, .readWidth, .drop, .collect, .copy}
  complete k := by cases k <;> decide

private def cvqcPrivate5_program : cvqcPrivate5_Label → Stmt cvqcPrivate5_Stack cvqcPrivate5_Label
  | .readOffset => scanUnary .input [(.skip, true)] .readOffset (jump .readWidth)
  | .readWidth => scanUnary .input [(.quota, true)] .readWidth (jump .drop)
  | .drop => onPop .skip (fun _ => onPop .input (fun _ => jump .drop) (jump .drop)) (jump .collect)
  | .collect => onPop .quota
      (fun _ => onPop .input (fun b => write [(.reversed, b)] (jump .collect))
        (write [(.reversed, false)] (jump .collect))) (jump .copy)
  | .copy => sweep .reversed (fun b => [(.output, b)]) .copy (.load (fun _ => none) .halt)

private abbrev cvqcPrivate5_Config := Cfg cvqcPrivate5_Stack cvqcPrivate5_Label
private abbrev cvqcPrivate5_Run (a b : cvqcPrivate5_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate5_program) a (some b) t

private def cvqcPrivate5_store (input skip quota rev out : Str) : Stacks cvqcPrivate5_Stack
  | .input => input
  | .skip => skip
  | .quota => quota
  | .reversed => rev
  | .output => out

private def cvqcPrivate5_live (label : cvqcPrivate5_Label) (input : Str) (skip quota : ℕ) (rev : Str) : cvqcPrivate5_Config :=
  cfg label (cvqcPrivate5_store input (unary skip) (unary quota) rev [])

private def cvqcPrivate5_done (input out : Str) : cvqcPrivate5_Config := ⟨none, none, cvqcPrivate5_store input [] [] [] out⟩

private def cvqcPrivate5_loadOffset (a b : ℕ) (raw : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .readOffset (encNat a ++ (encNat b ++ raw)) 0 0 [])
      (cvqcPrivate5_live .readWidth (encNat b ++ raw) a 0 []) (a+1) := by
  let s := cvqcPrivate5_store (encNat a ++ (encNat b ++ raw)) [] [] [] []
  have h := scanUnaryExecution cvqcPrivate5_program cvqcPrivate5_Stack.input [(cvqcPrivate5_Stack.skip, true)] .readOffset (jump .readWidth)
    rfl (by decide) s a (encNat b ++ raw) (by simp [s, cvqcPrivate5_store, encNat])
  rw [stepAux_jump] at h
  have hr : deposit (List.replicate a [(cvqcPrivate5_Stack.skip, true)]).flatten
      (Function.update s cvqcPrivate5_Stack.input (encNat b ++ raw)) = cvqcPrivate5_store (encNat b ++ raw) (unary a) [] [] [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [s, cvqcPrivate5_store, unary]
  rw [hr] at h
  exact h

private def cvqcPrivate5_loadWidth (a b : ℕ) (raw : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .readWidth (encNat b ++ raw) a 0 []) (cvqcPrivate5_live .drop raw a b []) (b+1) := by
  let s := cvqcPrivate5_store (encNat b ++ raw) (unary a) [] [] []
  have h := scanUnaryExecution cvqcPrivate5_program cvqcPrivate5_Stack.input [(cvqcPrivate5_Stack.quota, true)] .readWidth (jump .drop)
    rfl (by decide) s b raw (by simp [s, cvqcPrivate5_store, encNat])
  rw [stepAux_jump] at h
  have hr : deposit (List.replicate b [(cvqcPrivate5_Stack.quota, true)]).flatten
      (Function.update s cvqcPrivate5_Stack.input raw) = cvqcPrivate5_store raw (unary a) (unary b) [] [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [s, cvqcPrivate5_store, unary]
  rw [hr] at h
  exact h

private def cvqcPrivate5_dropOne (a b : ℕ) (raw : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .drop raw (a+1) b []) (cvqcPrivate5_live .drop raw.tail a b []) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate5_program .drop) none _) = _
  rw [cvqcPrivate5_program, stepAux_onPop]
  cases raw <;> simp [cvqcPrivate5_live, cvqcPrivate5_store, unary, List.replicate_succ, stepAux_onPop, stepAux_jump, cfg]
  all_goals funext k; cases k <;> rfl

private def cvqcPrivate5_dropRun (a b : ℕ) (raw : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .drop raw a b []) (cvqcPrivate5_live .collect (raw.drop a) 0 b []) (a+1) := by
  induction a generalizing raw with
  | zero =>
    apply oneStep
    change some (stepAux (cvqcPrivate5_program .drop) none _) = _
    rw [cvqcPrivate5_program, stepAux_onPop]
    rfl
  | succ a ih =>
    have hRaw : raw.tail.drop a = raw.drop (a+1) := by cases raw <;> simp [List.drop_succ_cons]
    simpa only [hRaw, Nat.add_comm 1 (a+1)] using thenRun (cvqcPrivate5_dropOne a b raw) (ih raw.tail)

private def cvqcPrivate5_collectOne (b : ℕ) (raw rev : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .collect raw 0 (b+1) rev) (cvqcPrivate5_live .collect raw.tail 0 b (raw.getD 0 false :: rev)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate5_program .collect) none _) = _
  rw [cvqcPrivate5_program, stepAux_onPop]
  cases raw <;> simp [cvqcPrivate5_live, cvqcPrivate5_store, unary, List.replicate_succ, stepAux_onPop, stepAux_write, stepAux_jump, cfg]
  all_goals funext k; cases k <;> rfl

private def cvqcPrivate5_collectRun (b : ℕ) (raw rev : Str) :
    cvqcPrivate5_Run (cvqcPrivate5_live .collect raw 0 b rev)
      (cvqcPrivate5_live .copy (raw.drop b) 0 0 ((List.ofFn (fun i : Fin b => raw.getD i.val false)).reverse ++ rev)) (b+1) := by
  induction b generalizing raw rev with
  | zero =>
    apply oneStep
    change some (stepAux (cvqcPrivate5_program .collect) none _) = _
    rw [cvqcPrivate5_program, stepAux_onPop]
    rfl
  | succ b ih =>
    have hRaw : raw.tail.drop b = raw.drop (b+1) := by cases raw <;> simp [List.drop_succ_cons]
    have hBit (i : Fin b) : raw.tail.getD i.val false = raw.getD i.succ.val false := by cases raw <;> rfl
    have hBits : (fun i : Fin b => raw.tail.getD i.val false) = (fun i => raw.getD i.succ.val false) :=
      funext hBit
    have run := thenRun (cvqcPrivate5_collectOne b raw rev) (ih raw.tail (raw.getD 0 false :: rev))
    simpa only [hRaw, hBits, List.ofFn_succ, Fin.val_zero, List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.add_comm 1 (b+1)] using run

private def cvqcPrivate5_copyRun (raw rev : Str) : cvqcPrivate5_Run (cvqcPrivate5_live .copy raw 0 0 rev) (cvqcPrivate5_done raw rev.reverse) (rev.length+1) := by
  let s := cvqcPrivate5_store raw [] [] rev []
  have hr := sweepExecution cvqcPrivate5_program cvqcPrivate5_Stack.reversed (fun b => [(cvqcPrivate5_Stack.output, b)]) .copy
    (.load (fun _ => none) .halt) rfl (by
      intro b w hw
      simp at hw
      subst w
      change cvqcPrivate5_Stack.output ≠ cvqcPrivate5_Stack.reversed
      decide) s
  have hStore : deposit ((s cvqcPrivate5_Stack.reversed).flatMap fun b => [(cvqcPrivate5_Stack.output, b)])
      (Function.update s cvqcPrivate5_Stack.reversed []) = cvqcPrivate5_store raw [] [] [] rev.reverse := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [s, cvqcPrivate5_store]
  change cvqcPrivate5_Run (cvqcPrivate5_live .copy raw 0 0 rev) ⟨none, none, _⟩ (rev.length+1) at hr
  rw [hStore] at hr
  exact hr

/-- Read a contiguous field from a fair-coin tape with the actual verifier's
false padding on short input. The offset and width are supplied in unary. -/
theorem read_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (offset width : ℕ) (raw : Str),
      f (encNat offset ++ (encNat width ++ raw)) =
        List.ofFn (fun i : Fin width => raw.getD (offset+i.val) false) := by
  let D := ℕ × ℕ × Str
  let input (p : D) := encNat p.1 ++ (encNat p.2.1 ++ p.2.2)
  let output (p : D) := List.ofFn (fun i : Fin p.2.1 => p.2.2.getD (p.1+i.val) false)
  have hClock (p : D) :
      ∃ t ≤ ((input p).length+3)^2, ∃ cf : cvqcPrivate5_Config,
        (flip bind (TM2.step cvqcPrivate5_program))^[t+1] (some (cvqcPrivate5_live .readOffset (input p) 0 0 [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = output p := by
    obtain ⟨a, b, raw⟩ := p
    let field := List.ofFn (fun i : Fin b => (raw.drop a).getD i.val false)
    have hRead := cvqcPrivate5_collectRun b (raw.drop a) []
    rw [List.append_nil] at hRead
    have hRun := thenRun (thenRun (thenRun (thenRun (cvqcPrivate5_loadOffset a b raw) (cvqcPrivate5_loadWidth a b raw))
      (cvqcPrivate5_dropRun a b raw)) hRead) (cvqcPrivate5_copyRun ((raw.drop a).drop b) field.reverse)
    have hp : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      cases congrArg (fun cf : cvqcPrivate5_Config => cf.l) (Option.some.inj he)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have he := hRun.evals_in_steps
    rw [ht] at he
    let cf := cvqcPrivate5_done ((raw.drop a).drop b) field.reverse.reverse
    refine ⟨t, ?_, cf, he, rfl, ?_⟩
    · have hLength : (input (a,b,raw)).length = a+b+raw.length+2 := by simp [input, encNat]; omega
      have hFieldLen : field.reverse.length = b := by simp [field]
      have hTime := hRun.steps_le_m
      rw [ht, hFieldLen] at hTime
      rw [hLength, pow_two]
      nlinarith
    · change field.reverse.reverse = output (a,b,raw)
      rw [List.reverse_reverse]
      change List.ofFn (fun i : Fin b => (raw.drop a).getD i.val false) =
        List.ofFn (fun i : Fin b => raw.getD (a+i.val) false)
      apply congrArg List.ofFn
      funext i
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate5_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate5_program .readOffset 3 2 none
    (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate5_Stack => ([] : Str)) .input (input p) = cvqcPrivate5_store (input p) [] [] [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate5_live, cfg, hInit, unary, List.replicate_zero] using hClock p)
  exact ⟨f, hf, fun a b raw => hs (a,b,raw)⟩

end QSampVerif.RSPTapeField

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPVerifierChoices


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic

/-- The keep/test branch has a uniform polynomial-time program on the
actual unary verifier parameters and fair-coin field. -/
theorem rspChoosePreparation_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ K d : ℕ) {bits : ℕ} (coin : Qubits bits), 1 ≤ C₀ → 0 < d → d ≤ K →
      f (tup [unary C₀, unary K, unary d, List.ofFn coin]) = [rspChoosePreparation C₀ K d coin] := by
  obtain ⟨compare, hCompare, hCompareSpec⟩ := RationalCoinMachine.compare_polytime
  obtain ⟨den, hDen, hDenSpec⟩ := rspKeepDenominator_program
  obtain ⟨num, hNum, hNumSpec⟩ := rspKeepNumerator_program
  obtain ⟨first, hFirst, hFirstSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨second, hSecond, hSecondSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨third, hThird, hThirdSpec⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨fourth, hFourth, hFourthSpec⟩ := TupleFieldEmitter.extractField_polytime 3
  let pack (w : Str) := tup [first w, second w, third w]
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime [first, second, third]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hFirst
    · exact hSecond
    · exact hThird
  let frame := TicketWordAssembly.affineField 1 0
  have hFrame (p : ℕ) : frame (unary p) = encNat p := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  refine ⟨fun w => compare (frame (den (pack w)) ++ (frame (num (pack w)) ++ fourth w)), ?_, ?_⟩
  · apply hCompare.comp
    exact ((TicketWordAssembly.affineField_polytime _ _).comp (hDen.comp hPack)).append
      (((TicketWordAssembly.affineField_polytime _ _).comp (hNum.comp hPack)).append hFourth)
  · intro C₀ K d bits coin hC hd hdK
    let w := tup [unary C₀, unary K, unary d, List.ofFn coin]
    let raw := List.ofFn coin
    let a : Fin 3 → ℕ := ![C₀, K, d]
    have h₀ : first w = unary C₀ := hFirstSpec [] rfl (unary C₀) (tup [unary K, unary d, raw])
    have h₁ : second w = unary K := by
      have h := hSecondSpec [unary C₀] rfl (unary K) (tup [unary d, raw])
      simpa only [w, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, raw] using h
    have h₂ : third w = unary d := by
      have h := hThirdSpec [unary C₀, unary K] rfl (unary d) (selfDelim raw)
      simpa only [w, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, raw] using h
    have h₃ : fourth w = raw := by
      have h := hFourthSpec [unary C₀, unary K, unary d] rfl raw []
      simpa only [w, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, raw] using h
    have hFields : pack w = input a := by
      unfold pack
      rw [h₀, h₁, h₂]
      rfl
    have hBound : rspKeepNumerator K d < rspKeepDenominator C₀ K d :=
      rspKeepNumerator_lt_denominator C₀ K d hC (hd.trans_le hdK) hdK
    have hPositive : 0 < rspKeepDenominator C₀ K d := Nat.zero_lt_of_lt hBound
    change compare (frame (den (pack w)) ++ (frame (num (pack w)) ++ fourth w)) = _
    rw [hFields, hDenSpec, hNumSpec, h₃]
    change compare (frame (unary (rspKeepDenominator C₀ K d)) ++
      (frame (unary (rspKeepNumerator K d)) ++ raw)) = _
    rw [hFrame, hFrame, hCompareSpec _ _ _ hBound]
    change [RationalCoinMachine.compare _ (List.ofFn coin) _] = _
    rw [RationalCoinMachine.compare_ofFn, ← rspChoosePreparationStreaming_eq C₀ K d coin hC hd hdK]
    unfold rspChoosePreparationStreaming
    rw [if_neg hPositive.ne', if_neg (not_le_of_gt hBound)]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPAttemptCoinFields


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Turn the six private tape regions into self-delimiting fields without
transmitting them. The order is keep/test, test, tags, equator, keygen, encryption. -/
def RSPAttemptCoins.fields {S : QFHEScheme} {κ L bits : ℕ} (r : RSPAttemptCoins S κ L bits) : Fin 6 → Str :=
  ![List.ofFn r.keep, List.ofFn r.test, List.ofFn r.tags, List.ofFn r.equatorial,
    List.ofFn r.keygen, List.ofFn r.encrypt]

def RSPAttemptCoins.encode {S : QFHEScheme} {κ L bits : ℕ} (r : RSPAttemptCoins S κ L bits) : Str :=
  tup [List.ofFn r.keep, List.ofFn r.test, List.ofFn r.tags, List.ofFn r.equatorial,
    List.ofFn r.keygen, List.ofFn r.encrypt]

set_option maxRecDepth 4096 in
theorem RSPAttemptCoins.encode_fields {S : QFHEScheme} {κ L bits : ℕ} (r : RSPAttemptCoins S κ L bits) :
    r.encode = tup (List.ofFn r.fields) := by
  simp only [RSPAttemptCoins.fields, List.ofFn_succ, List.ofFn_zero, RSPAttemptCoins.encode]
  rfl

private def cvqcPrivate7_widths (S : QFHEScheme) (a : Fin 4 → ℕ) : Fin 6 → ℕ :=
  ![a 2, a 2 + 120, tagSampleBits (a 2), 2, S.genCoins (a 0) (a 1), S.encCoins (a 0) (Question.frameWidth 9)]

private def cvqcPrivate7_starts (S : QFHEScheme) (a : Fin 4 → ℕ) : Fin 6 → ℕ :=
  let start := a 3 * rspAttemptCoinWidth S (a 0) (a 1) (a 2)
  let w := cvqcPrivate7_widths S a
  ![start, start+w 0, start+w 0+w 1, start+w 0+w 1+w 2, start+w 0+w 1+w 2+w 3,
    start+w 0+w 1+w 2+w 3+w 4]

private theorem cvqcPrivate7_widths_program {S : QFHEScheme} (hS : S.Efficient) (j : Fin 6) :
    HasProgram (fun a => cvqcPrivate7_widths S a j) := by
  fin_cases j
  · exact argument 2
  · exact add (argument 2) (constant 120)
  · exact add (argument 2) (constant 19)
  · exact constant 2
  · exact rspGenCoinWidth_program hS (argument 0) (argument 1)
  · exact rspEncCoinWidth_program hS (argument 0)

private theorem cvqcPrivate7_starts_program {S : QFHEScheme} (hS : S.Efficient) (j : Fin 6) :
    HasProgram (fun a => cvqcPrivate7_starts S a j) := by
  let fields : Fin 3 → (Fin 4 → ℕ) → ℕ := ![fun a => a 0, fun a => a 1, fun a => a 2]
  have hFields (i : Fin 3) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  have hSize : HasProgram (fun a : Fin 4 → ℕ => rspAttemptCoinWidth S (a 0) (a 1) (a 2)) :=
    reindex (rspAttemptCoinWidth_program hS) fields hFields
  have hStart := mul (argument 3) hSize
  have hTest := add hStart (cvqcPrivate7_widths_program hS 0)
  have hTag := add hTest (cvqcPrivate7_widths_program hS 1)
  have hEquator := add hTag (cvqcPrivate7_widths_program hS 2)
  have hKeygen := add hEquator (cvqcPrivate7_widths_program hS 3)
  have hEncrypt := add hKeygen (cvqcPrivate7_widths_program hS 4)
  fin_cases j
  · exact hStart
  · exact hTest
  · exact hTag
  · exact hEquator
  · exact hKeygen
  · exact hEncrypt

/-- One polynomial-time program extracts the full original padded tape
block for any indexed attempt, using the scheme's actual coin lengths. -/
theorem rspAttemptCoinFields_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (κ L bits attempt : ℕ) (raw : Str),
      f (tup [unary κ, unary L, unary bits, unary attempt, raw]) =
        (rspAttemptCoinsAt S κ L bits attempt raw).encode := by
  obtain ⟨read, hRead, hR⟩ := RSPTapeField.read_polytime
  choose extract hExtract hX using (fun i : Fin 5 => tupField_polytime i)
  choose count hCount hC using cvqcPrivate7_widths_program hS
  choose seek hSeek hS' using cvqcPrivate7_starts_program hS
  let pack (w : Str) := tup [extract 0 w, extract 1 w, extract 2 w, extract 3 w]
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime [extract 0, extract 1, extract 2, extract 3]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals apply hExtract
  let frame := TicketWordAssembly.affineField 1 0
  have hFrame (a : ℕ) : frame (unary a) = encNat a := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  let readField (i : Fin 6) (w : Str) :=
    read (frame (seek i (pack w)) ++ (frame (count i (pack w)) ++ extract 4 w))
  have hField (i : Fin 6) : PolyTimeComputable (readField i) := by
    apply hRead.comp
    exact ((TicketWordAssembly.affineField_polytime _ _).comp ((hSeek i).comp hPack)).append
      (((TicketWordAssembly.affineField_polytime _ _).comp ((hCount i).comp hPack)).append (hExtract 4))
  let fs := List.ofFn readField
  refine ⟨fun w => tup (fs.map fun f => f w), tuple_polytime fs ?_, ?_⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact hField i
  · intro κ L bits attempt raw
    let a : Fin 4 → ℕ := ![κ, L, bits, attempt]
    let w := tup [unary κ, unary L, unary bits, unary attempt, raw]
    have hw : w = tup (List.ofFn (![unary κ, unary L, unary bits, unary attempt, raw] : Fin 5 → Str)) := rfl
    have hTuple : pack w = input a := by
      simp only [pack, hw, hX]
      rfl
    have hRaw : extract 4 w = raw := hX 4 ![unary κ, unary L, unary bits, unary attempt, raw]
    have hEach (i : Fin 6) : readField i w =
        List.ofFn (fun j : Fin (cvqcPrivate7_widths S a i) => raw.getD (cvqcPrivate7_starts S a i + j.val) false) := by
      dsimp only [readField]
      rw [hTuple, hS', hC, hFrame, hFrame, hRaw]
      exact hR _ _ _
    change tup (fs.map (fun f => f w)) = _
    simp only [fs, List.map_ofFn]
    change tup (List.ofFn (fun i => readField i w)) = _
    simp_rw [hEach]
    rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndexedReplay


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Retained attempt indices are a function of the private branch coins.
Neither the encrypted first reply nor the second reply influences the order. -/
def rspKeptIndices (choose : ℕ → Bool) (K attempts : ℕ) : List ℕ :=
  ((List.range attempts).filter choose).take K

theorem rspKeptIndices_count (choose : ℕ → Bool) (K attempts : ℕ) :
    (rspKeptIndices choose K attempts).length = min K ((List.range attempts).filter choose).length :=
  List.length_take

theorem rspKeptIndices_succ (choose : ℕ → Bool) (K i : ℕ) :
    rspKeptIndices choose K (i+1) =
      if choose i && decide ((rspKeptIndices choose K i).length < K) then
        rspKeptIndices choose K i ++ [i] else rspKeptIndices choose K i := by
  unfold rspKeptIndices
  rw [List.range_succ, List.filter_append]
  cases h : choose i
  · simp [h]
  · simp only [List.filter_cons, h, if_true, List.filter_nil, Bool.true_and,
      decide_eq_true_eq, List.length_take]
    let kept := (List.range i).filter choose
    change (kept ++ [i]).take K = if min K kept.length < K then kept.take K ++ [i] else kept.take K
    by_cases hSize : kept.length < K
    · have hMin : min K kept.length < K := by rw [min_eq_right hSize.le]; exact hSize
      have hOne : [i].length ≤ K - kept.length := by simp; omega
      rw [if_pos hMin, List.take_append, List.take_of_length_le hOne]
    · have hBound := Nat.le_of_not_gt hSize
      simp [min_eq_left hBound, List.take_append_of_le_length hBound]

variable {S : QFHEScheme} {κ L bits : ℕ}

def rspIndexedChoice (C₀ K d : ℕ) (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : Bool :=
  rspChoosePreparation C₀ K d (coins i).keep

/-- The query at an attempt depends only on the supplied seed and the
count of preceding retained indices. -/
def rspIndexedRequest (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : RSPAttemptRequest :=
  rspAttemptRequestAtCount C₀ d modes
    (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length (coins i)

def rspIndexedWin (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) : Bool :=
  match rspIndexedRequest C₀ d modes coins i with
  | .test trial => trial.acceptsReport
      (rspAttemptDecode decode (.test trial) (coins i) (reply i).1) (reply i).2
  | .prepare _ => false

def rspIndexedRetained (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) : RSPRetainedPreparation :=
  let request := rspIndexedRequest C₀ d modes coins i
  let axes := match request with
    | .prepare axes => axes
    | .test _ => fun _ => Z
  let label := rspAttemptDecode decode request (coins i) (reply i).1
  ⟨i, axes, fun j => label.getD j.val false⟩

/-- The same replay expressed as independent indexed computations and
counts. In particular the work for each reply need not retain old replies. -/
def rspIndexedLog (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (attempts : ℕ) : RSPAttemptLog :=
  let choose := rspIndexedChoice C₀ modes.length d coins
  { attempts := attempts
    tests := ((List.range attempts).filter (fun i => !(choose i))).length
    wins := ((List.range attempts).filter (rspIndexedWin decode C₀ d modes coins reply)).length
    retained := ((rspKeptIndices choose modes.length attempts).map
      (rspIndexedRetained decode C₀ d modes coins reply)).reverse }

private theorem cvqcPrivate8_filterLength_succ (f : ℕ → Bool) (n : ℕ) :
    ((List.range (n+1)).filter f).length = ((List.range n).filter f).length + (f n).toNat := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [h]

theorem rspIndexedLog_succ (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (i : ℕ) :
    rspIndexedLog decode C₀ d modes coins reply (i+1) =
      rspReplayAttempt decode C₀ d modes (rspIndexedLog decode C₀ d modes coins reply i) (coins i) (reply i) := by
  let choose := rspIndexedChoice C₀ modes.length d coins
  let kept := rspKeptIndices choose modes.length i
  let state := rspIndexedLog decode C₀ d modes coins reply i
  have hCount : state.retained.length = kept.length := by simp [state, rspIndexedLog, kept, choose]
  have hRequest : rspAttemptRequest C₀ d modes state (coins i) = rspIndexedRequest C₀ d modes coins i := by
    change rspAttemptRequestAtCount C₀ d modes state.retained.length (coins i) =
      rspAttemptRequestAtCount C₀ d modes kept.length (coins i)
    rw [hCount]
  change rspIndexedLog decode C₀ d modes coins reply (i+1) = rspReplayAttempt decode C₀ d modes state (coins i) (reply i)
  unfold rspReplayAttempt
  rw [hRequest]
  cases h : choose i
  · let trial := sourceTrial (sampleSourceCoins (bits+120) (coins i).test)
    have hChoice : rspIndexedChoice C₀ modes.length d coins i = false := h
    have hTest : rspIndexedRequest C₀ d modes coins i = .test trial := by
      have ht : rspChoosePreparation C₀ modes.length d (coins i).keep = false := hChoice
      simp only [rspIndexedRequest, rspAttemptRequestAtCount, ht, Bool.false_eq_true, if_false, trial]
    rw [hTest]
    have hWin : rspIndexedWin decode C₀ d modes coins reply i =
        trial.acceptsReport (rspAttemptDecode decode (.test trial) (coins i) (reply i).1) (reply i).2 := by
      unfold rspIndexedWin
      rw [hTest]
    simp only [rspRecordAttempt, state, rspIndexedLog, cvqcPrivate8_filterLength_succ, rspKeptIndices_succ, hChoice,
      Bool.false_and, Bool.false_eq_true, if_false, Bool.not_false, Bool.toNat_true, hWin]
  · let axes := rspPreparationAxes (modes.getD kept.length .computational)
      (bitsEquivFin 2 (coins i).equatorial) (sampleRSPTagAxes bits (coins i).tags)
    have hChoice : rspIndexedChoice C₀ modes.length d coins i = true := h
    have hPrep : rspIndexedRequest C₀ d modes coins i = .prepare axes := by
      have ht : rspChoosePreparation C₀ modes.length d (coins i).keep = true := hChoice
      simp only [rspIndexedRequest, rspAttemptRequestAtCount, ht, if_true, axes, kept, choose]
    rw [hPrep]
    have hWin : rspIndexedWin decode C₀ d modes coins reply i = false := by
      unfold rspIndexedWin
      rw [hPrep]
    have hRetained : rspIndexedRetained decode C₀ d modes coins reply i =
        ⟨i, axes, fun j => (rspAttemptDecode decode (.prepare axes) (coins i) (reply i).1).getD j.val false⟩ := by
      unfold rspIndexedRetained
      rw [hPrep]
    simp only [rspRecordAttempt, state, rspIndexedLog, cvqcPrivate8_filterLength_succ, rspKeptIndices_succ, hChoice,
      Bool.true_and, decide_eq_true_eq, Bool.not_true, Bool.toNat_false, Nat.add_zero, hWin,
      List.length_reverse, List.length_map]
    by_cases hKeep : (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length < modes.length
    · simp only [hKeep, if_true, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, hRetained]
    · simp only [hKeep, if_false]

/-- Equivalence to the original state-threaded replay for every sequence of
coins and replies. -/
theorem rspIndexedLog_eq_replay (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (attempts : ℕ) :
    rspIndexedLog decode C₀ d modes coins reply attempts =
      rspReplayAttempts decode C₀ d modes RSPAttemptLog.empty
        ((List.range attempts).map fun i => (coins i, reply i)) := by
  induction attempts with
  | zero => simp [rspIndexedLog, rspReplayAttempts, rspKeptIndices, RSPAttemptLog.empty]
  | succ i ih =>
    rw [rspIndexedLog_succ, ih, List.range_succ, List.map_append]
    simp only [rspReplayAttempts, List.map_cons, List.map_nil, List.foldl_concat]

/-- The completed-attempt log used verbatim by the verifier can be computed
by indexed rows. The final incomplete reply pair is ignored in both views. -/
theorem rspVerifierPrefixLog_eq_indexed (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) :
    rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw =
      rspIndexedLog decode C₀ d modes (fun i => rspAttemptCoinsAt S κ L bits i tape)
        (fun i => (rspCompletedReplies raw).getD i ([], [])) (raw.length / 2) := by
  rw [rspIndexedLog_eq_replay, rspVerifierPrefixLog, ← rspCompletedReplies_length]
  congr 1
  unfold rspPrefixRows
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    let replies := rspCompletedReplies raw
    have hi : i < replies.length := by simpa [replies] using h₁
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_range]
    rw [List.getD_eq_getElem replies _ hi]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPQuestionSampler


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private def cvqcPrivate9_residueStep {m : ℕ} (hm : 0 < m) (state : Fin m) (bit : Bool) : Fin m :=
  ⟨(2 * state.val + bit.toNat) % m, Nat.mod_lt _ hm⟩

private theorem cvqcPrivate9_accumulateResidue {m : ℕ} (hm : 0 < m) (start : Fin m) (k : ℕ) (coin : Qubits k) :
    ((List.ofFn coin).foldl (cvqcPrivate9_residueStep hm) start).val = (start.val * 2^k + bitsToNat coin) % m := by
  induction k generalizing start with
  | zero => simp [bitsToNat, Nat.mod_eq_of_lt start.isLt]
  | succ k ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih, bitsToNat_cons, pow_succ]
    change ((((2 * start.val + (coin 0).toNat) % m) * 2^k) + bitsToNat (Fin.tail coin)) % m = _
    let leader := 2 * start.val + (coin 0).toNat
    let tail := bitsToNat (Fin.tail coin)
    have hReset : ((leader % m) * 2^k + tail) % m = (leader * 2^k + tail) % m := by
      rw [Nat.add_mod ((leader % m) * 2^k), Nat.add_mod (leader * 2^k),
        Nat.mul_mod (leader % m), Nat.mod_mod, ← Nat.mul_mod leader]
    rw [hReset]
    congr 1
    dsimp only [leader, tail]
    ring

private theorem cvqcPrivate9_finiteResidueReadout_polytime {m : ℕ} (hm : 0 < m) (code : Fin m → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (k : ℕ) (coin : Qubits k),
      letI : NeZero m := ⟨hm.ne'⟩
      f (List.ofFn coin) = code (residueTicket (bitsEquivFin k coin)) := by
  let start : Fin m := ⟨0, hm⟩
  refine ⟨fun raw => code (raw.foldl (cvqcPrivate9_residueStep hm) start),
    FiniteStateReadout.polytime (cvqcPrivate9_residueStep hm) code start, ?_⟩
  intro k coin
  apply congrArg code
  apply Fin.ext
  rw [cvqcPrivate9_accumulateResidue hm start]
  simp [start, residueTicket, bitsEquivFin_apply]

/-- Original test questions are emitted from the fair-coin field by a fixed
residue scan and the exact test decoder. -/
theorem rspTestQuestionCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : ℕ) (coin : Qubits k),
      let trial := sourceTrial (sampleSourceCoins k coin)
      f (List.ofFn coin) = tup [trial.first.fixedCode (Question.frameWidth 9), trial.second.code] := by
  let code (j : Fin sourceCoinCount) : Str :=
    let t := sourceTrial (sourceCoinEquiv.symm j)
    tup [t.first.fixedCode (Question.frameWidth 9), t.second.code]
  obtain ⟨f, hf, hSpec⟩ := cvqcPrivate9_finiteResidueReadout_polytime sourceCoinCount_pos code
  exact ⟨f, hf, fun k coin => hSpec k coin⟩

/-- A fixed readout of the sampled preparation axes is emitted by the same
exact residue scan as the original packet. -/
theorem rspPreparationReadout_polytime (mode : RSPComputationMode) (choice : Fin 4)
    (readout : (Fin 9 → Axis) → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      f (List.ofFn coin) = readout (rspPreparationAxes mode choice (sampleRSPTagAxes bits coin)) := by
  let code (j : Fin (5^8)) : Str := readout (rspPreparationAxes mode choice (finFunctionFinEquiv.symm j))
  obtain ⟨f, hf, hSpec⟩ := cvqcPrivate9_finiteResidueReadout_polytime (m := 5^8) (by decide) code
  exact ⟨f, hf, fun bits coin => hSpec (tagSampleBits bits) coin⟩

/-- A fixed rerouting of the plaintext can be compiled without changing
the original preparation-axis sampler. -/
theorem rspPreparationQuestionCode_map_polytime (mode : RSPComputationMode) (choice : Fin 4)
    (request : (Fin 9 → Axis) → Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      let q := request (rspPreparationAxes mode choice (sampleRSPTagAxes bits coin))
      f (List.ofFn coin) = q.fixedCode (Question.frameWidth 9) :=
  rspPreparationReadout_polytime mode choice (fun axes => (request axes).fixedCode (Question.frameWidth 9))

/-- Original preparation questions are emitted with the exact tag-axis
sampler, for each of the two computation modes and four equatorial choices. -/
theorem rspPreparationQuestionCode_polytime (mode : RSPComputationMode) (choice : Fin 4) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      let q := preparationQuestion 9 (rspPreparationAxes mode choice (sampleRSPTagAxes bits coin))
      f (List.ofFn coin) = q.fixedCode (Question.frameWidth 9) :=
  rspPreparationQuestionCode_map_polytime mode choice (preparationQuestion 9)

/-- Emit the tag-axis tuple with a leading empty field for the computation
coordinate, so a tag port is addressed by its full preparation-coordinate index. -/
theorem rspTagAxesWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      f (List.ofFn coin) = tup ([] :: List.ofFn (fun i => unary (sampleRSPTagAxes bits coin i).val)) := by
  let code (j : Fin (5^8)) : Str :=
    tup ([] :: List.ofFn fun i => unary ((finFunctionFinEquiv.symm j : Fin 8 → Axis) i).val)
  obtain ⟨f, hf, hSpec⟩ := cvqcPrivate9_finiteResidueReadout_polytime (m := 5^8) (by decide) code
  exact ⟨f, hf, fun bits coin => hSpec (tagSampleBits bits) coin⟩

private theorem cvqcPrivate9_questionAnswer_le (q : Question 9) (h : q.jointSize ≤ 3) : q.answerBits ≤ 9 := by
  cases q with
  | basis | small => simp [Question.answerBits]
  | joint qs => exact h.trans (by decide)
  | bell shifted => cases shifted <;> decide

private theorem cvqcPrivate9_sourceTrial_clip (c : SourceTestCoins) (first second : Str) :
    (sourceTrial c).acceptsReport (first.take 9) (second.take 9) = (sourceTrial c).acceptsReport first second := by
  have h : (sourceTrial c).WithinFrame := cliffordTrial_withinFrame c
  unfold Trial.acceptsReport
  rw [List.take_take, List.take_take, min_eq_left (cvqcPrivate9_questionAnswer_le _ h.1), min_eq_left (cvqcPrivate9_questionAnswer_le _ h.2)]

private def cvqcPrivate9_rankBits (j : Fin sourceCoinCount) : Qubits 120 :=
  (bitsEquivFin 120).symm ⟨j.val, j.isLt.trans_le sourceCoinCount_le⟩

private theorem cvqcPrivate9_decodeRankBits (j : Fin sourceCoinCount) :
    sampleSourceCoins 120 (fun i => (List.ofFn (cvqcPrivate9_rankBits j)).getD i.val false) = sourceCoinEquiv.symm j := by
  have hRead : (fun i : Fin 120 => (List.ofFn (cvqcPrivate9_rankBits j)).getD i.val false) = cvqcPrivate9_rankBits j := by
    funext i
    have hi : i.val < (List.ofFn (cvqcPrivate9_rankBits j)).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  rw [hRead]
  unfold sampleSourceCoins cvqcPrivate9_rankBits
  rw [Equiv.apply_symm_apply]
  apply congrArg sourceCoinEquiv.symm
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

open HonestSourceEval UnaryTupleArithmetic

private def cvqcPrivate9_voteOnPacked (w : Str) : Str :=
  let tag := packetEvaluationKey w
  let labels := packetCiphertext w
  let first := packetEvaluationKey labels
  let second := packetCiphertext labels
  let trial := sourceTrial (sampleSourceCoins 120 (fun j => tag.getD j.val false))
  [trial.acceptsReport first second]

/-- The exact private win bit for every raw pair of reports, including short
reports and reports with arbitrary suffixes. -/
theorem rspTestAcceptsReport_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : ℕ) (coin : Qubits k) (first second : Str),
      f (tup [List.ofFn coin, first, second]) =
        [(sourceTrial (sampleSourceCoins k coin)).acceptsReport first second] := by
  obtain ⟨rank, hRank, hr⟩ := cvqcPrivate9_finiteResidueReadout_polytime sourceCoinCount_pos (fun j => List.ofFn (cvqcPrivate9_rankBits j))
  obtain ⟨take, hTake, ht⟩ := takePrefix_polytime
  obtain ⟨vote, hVote, hv⟩ := FiniteStateReadout.bounded_polytime 320 cvqcPrivate9_voteOnPacked
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let size := StringTransducers.rewriteBits (unary 9) [] (fun _ => [])
  have hSize : PolyTimeComputable size := StringTransducers.rewriteBits_polytime ..
  have hSizeEq (w : Str) : size w = unary 9 := by simp [size, StringTransducers.rewriteBits]
  let limit (i : Fin 3) (w : Str) := take (tup [size w, field i w])
  have hLimit (i : Fin 3) : PolyTimeComputable (limit i) := hTake.comp (hSize.tup2 (hField i))
  let prepare (w : Str) := tup [rank (field 0 w), tup [limit 1 w, limit 2 w]]
  refine ⟨vote ∘ prepare, hVote.comp (((hRank.comp (hField 0)).tup2 ((hLimit 1).tup2 (hLimit 2)))), ?_⟩
  intro k coin first second
  let w := tup [List.ofFn coin, first, second]
  let _ : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
  let selected : Fin sourceCoinCount := residueTicket (bitsEquivFin k coin)
  have hW : w = tup (List.ofFn (![List.ofFn coin, first, second] : Fin 3 → Str)) := rfl
  have hLim₁ : limit 1 w = first.take 9 := by
    dsimp only [limit]
    rw [hSizeEq, hW, hF]
    exact ht _ _
  have hLim₂ : limit 2 w = second.take 9 := by
    dsimp only [limit]
    rw [hSizeEq, hW, hF]
    exact ht _ _
  have hRankEq : rank (field 0 w) = List.ofFn (cvqcPrivate9_rankBits selected) := by rw [hW, hF]; exact hr k coin
  have hPrep : prepare w = tup [List.ofFn (cvqcPrivate9_rankBits selected), tup [first.take 9, second.take 9]] := by
    simp only [prepare, hRankEq, hLim₁, hLim₂]
  have hLen : (prepare w).length ≤ 320 := by
    rw [hPrep]
    simp only [tup, List.flatMap_cons, List.flatMap_nil, List.length_append, selfDelim_length,
      List.length_ofFn, List.length_take, List.length_nil]
    have h₁ := Nat.min_le_left 9 first.length
    have h₂ := Nat.min_le_left 9 second.length
    omega
  change vote (prepare w) = _
  rw [hv _ hLen, hPrep]
  simp only [cvqcPrivate9_voteOnPacked, packetCiphertext_tup, packetEvaluationKey_tup, cvqcPrivate9_decodeRankBits]
  exact congrArg (fun x : Bool => [x]) (cvqcPrivate9_sourceTrial_clip (sourceCoinEquiv.symm selected) first second)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPEncryptedPacket


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Reconstruct the original two-field encrypted question and its private
secret key from the original keygen/encryption coin fields. -/
theorem rspEncryptedPacketWithKey_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (κ L : ℕ) (g question e : Str),
      let keys := S.gen κ L g
      f (tup [unary κ, unary L, g, question, e]) =
        tup [keys.1, tup [keys.2, S.enc κ keys.1 question e]] := by
  obtain ⟨_, _, _, _, ⟨gen, hGen, hg⟩, ⟨enc, hEnc, he⟩, _⟩ := hS
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  choose key hKey hK using (fun i : Fin 2 => tupField_polytime i)
  let genInput (w : Str) := tup [field 0 w, field 1 w, field 2 w]
  have hGenInput : PolyTimeComputable genInput := by
    apply tuple_polytime [field 0, field 1, field 2]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    all_goals apply hField
  let keys := gen ∘ genInput
  have hKeys : PolyTimeComputable keys := hGen.comp hGenInput
  let sk := key 0 ∘ keys
  let ek := key 1 ∘ keys
  have hSk : PolyTimeComputable sk := (hKey 0).comp hKeys
  have hEk : PolyTimeComputable ek := (hKey 1).comp hKeys
  let encInput (w : Str) := tup [field 0 w, sk w, field 3 w, field 4 w]
  have hEncInput : PolyTimeComputable encInput := by
    apply tuple_polytime [field 0, sk, field 3, field 4]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hSk
    · exact hField 3
    · exact hField 4
  refine ⟨fun w => tup [sk w, tup [ek w, enc (encInput w)]],
    hSk.tup2 (hEk.tup2 (hEnc.comp hEncInput)), ?_⟩
  intro κ L g question e
  let w := tup [unary κ, unary L, g, question, e]
  have hw : w = tup (List.ofFn (![unary κ, unary L, g, question, e] : Fin 5 → Str)) := rfl
  have hRun : keys w = tup [(S.gen κ L g).1, (S.gen κ L g).2] := by
    dsimp only [keys, genInput, Function.comp_apply]
    rw [hw, hF, hF, hF]
    exact hg κ L g
  have hSecret : sk w = (S.gen κ L g).1 := by
    dsimp only [sk, Function.comp_apply]
    rw [hRun]
    exact hK 0 ![(S.gen κ L g).1, (S.gen κ L g).2]
  have hEval : ek w = (S.gen κ L g).2 := by
    dsimp only [ek, Function.comp_apply]
    rw [hRun]
    exact hK 1 ![(S.gen κ L g).1, (S.gen κ L g).2]
  have hCipher : enc (encInput w) = S.enc κ (S.gen κ L g).1 question e := by
    dsimp only [encInput]
    rw [hSecret, hw, hF, hF, hF]
    exact he κ (S.gen κ L g).1 question e
  change tup [sk w, tup [ek w, enc (encInput w)]] = _
  rw [hSecret, hEval, hCipher]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPKeepSchedule


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Common public parameters and private tape shared by all indexed rows. -/
def rspReplayHeader (C₀ K d κ L bits : ℕ) (tape : Str) : Str :=
  tup [unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]

theorem rspIndexedCoinFields_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ K d κ L bits i : ℕ) (tape : Str),
        f (tup [rspReplayHeader C₀ K d κ L bits tape, unary i]) =
          (rspAttemptCoinsAt S κ L bits i tape).encode := by
  obtain ⟨coins, hCoins, hCoin⟩ := rspAttemptCoinFields_polytime hS
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose inner hInner hI using (fun i : Fin 7 => tupField_polytime i)
  let header := outer 0
  let index := outer 1
  let read (i : Fin 7) := inner i ∘ header
  have hRead (i : Fin 7) : PolyTimeComputable (read i) := (hInner i).comp (hOuter 0)
  let packed (w : Str) := tup [read 3 w, read 4 w, read 5 w, index w, read 6 w]
  have hPacked : PolyTimeComputable packed := by
    apply tuple_polytime [read 3, read 4, read 5, index, read 6]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hRead 3
    · exact hRead 4
    · exact hRead 5
    · exact hOuter 1
    · exact hRead 6
  refine ⟨coins ∘ packed, hCoins.comp hPacked, ?_⟩
  intro C₀ K d κ L bits i tape
  let h := rspReplayHeader C₀ K d κ L bits tape
  let w := tup [h, unary i]
  let a : Fin 7 → Str := ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  have hHeader : header w = h := hO 0 ![h, unary i]
  have hIndex : index w = unary i := hO 1 ![h, unary i]
  have hReadSpec (j : Fin 7) : read j w = a j := by
    change inner j (header w) = a j
    rw [hHeader]
    exact hI j a
  change coins (packed w) = _
  simp only [packed, hReadSpec, hIndex]
  exact hCoin κ L bits i tape

theorem rspIndexedKeepBit_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ K d κ L bits i : ℕ) (tape : Str), 1 ≤ C₀ → 0 < d → d ≤ K →
        f (tup [rspReplayHeader C₀ K d κ L bits tape, unary i]) =
          [rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape) i] := by
  obtain ⟨coins, hCoins, hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨choose, hChoose, hCh⟩ := rspChoosePreparation_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose inner hInner hI using (fun i : Fin 7 => tupField_polytime i)
  obtain ⟨coinField, hCoinField, hF⟩ := tupField_polytime (0 : Fin 6)
  let header := outer 0
  let read (i : Fin 7) := inner i ∘ header
  have hRead (i : Fin 7) : PolyTimeComputable (read i) := (hInner i).comp (hOuter 0)
  let keep := coinField ∘ coins
  have hKeep : PolyTimeComputable keep := hCoinField.comp hCoins
  let ready (w : Str) := tup [read 0 w, read 1 w, read 2 w, keep w]
  have hReady : PolyTimeComputable ready := by
    apply tuple_polytime [read 0, read 1, read 2, keep]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hRead 0
    · exact hRead 1
    · exact hRead 2
    · exact hKeep
  refine ⟨choose ∘ ready, hChoose.comp hReady, ?_⟩
  intro C₀ K d κ L bits i tape hC hd hdK
  let h := rspReplayHeader C₀ K d κ L bits tape
  let w := tup [h, unary i]
  let a : Fin 7 → Str := ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  let r := rspAttemptCoinsAt S κ L bits i tape
  have hHeader : header w = h := hO 0 ![h, unary i]
  have hReadSpec (j : Fin 7) : read j w = a j := by
    change inner j (header w) = a j
    rw [hHeader]
    exact hI j a
  have hKeepSpec : keep w = List.ofFn r.keep := by
    dsimp only [keep, Function.comp_apply]
    rw [hCoin, RSPAttemptCoins.encode_fields]
    change coinField (tup (List.ofFn r.fields)) = r.fields 0
    exact hF r.fields
  change choose (ready w) = _
  simp only [ready, hReadSpec, hKeepSpec]
  exact hCh C₀ K d r.keep hC hd hdK

private theorem cvqcPrivate11_countBitsSpec {A : Type} (xs : List A) (p : A → Bool) :
    StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
      (xs.flatMap fun x => [p x]) = unary (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp_all [StringTransducers.rewriteBits, unary, List.replicate_succ]

/-- Count preceding preparation branches by independently replaying their
private tape fields. The cap matches the exact retained-record count. -/
theorem rspIndexedKeepCount_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ K d κ L bits i : ℕ) (tape : Str), 1 ≤ C₀ → 0 < d → d ≤ K →
        f (tup [rspReplayHeader C₀ K d κ L bits tape, unary i]) =
          unary (rspKeptIndices (rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)) K i).length := by
  obtain ⟨row, hRow, hr⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨run, hRun, hRows⟩ := NativeTemplateStream.indexedRows_polytime hRow
  obtain ⟨cap, hCap, hc⟩ := min (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (1 : Fin 7)
  let count := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  let limit := get ∘ field 0
  refine ⟨fun w => cap (tup [limit w, count (run w)]),
    hCap.comp ((hGet.comp (hField 0)).tup2 (hCount.comp hRun)), ?_⟩
  intro C₀ K d κ L bits i tape hC hd hdK
  let h := rspReplayHeader C₀ K d κ L bits tape
  let w := tup [h, unary i]
  let isKeep := rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)
  have hK : limit w = unary K := by
    dsimp only [limit, Function.comp_apply]
    rw [show field 0 w = h from hF 0 ![h, unary i]]
    exact hg ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  have hRead : run w = (List.range i).flatMap (fun j => [isKeep j]) := by
    rw [hRows]
    apply List.flatMap_congr
    intro j _
    exact hr C₀ K d κ L bits j tape hC hd hdK
  have hCounted : count (run w) = unary ((List.range i).filter isKeep).length := by
    rw [hRead]
    exact cvqcPrivate11_countBitsSpec (List.range i) isKeep
  change cap (tup [limit w, count (run w)]) = unary (rspKeptIndices isKeep K i).length
  rw [hK, hCounted, rspKeptIndices_count]
  exact hc ![K, ((List.range i).filter isKeep).length]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRequestCodes


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

def RSPComputationMode.codeBit : RSPComputationMode → Bool
  | .computational => false
  | .equatorial => true

def rspModeWord (modes : List RSPComputationMode) : Str := modes.map RSPComputationMode.codeBit

private def cvqcPrivate12_preparationIndex (mode : RSPComputationMode) (choice : Fin 4) : Fin 8 :=
  ⟨4 * mode.codeBit.toNat + choice.val, by
    have h := choice.isLt
    cases mode <;> simp only [RSPComputationMode.codeBit, Bool.toNat_true, Bool.toNat_false] <;> omega⟩

private def cvqcPrivate12_preparationMode (j : Fin 8) : RSPComputationMode :=
  if j.val < 4 then .computational else .equatorial

private def cvqcPrivate12_preparationEquator (j : Fin 8) : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

@[simp] private theorem cvqcPrivate12_preparationMode_index (mode : RSPComputationMode) (choice : Fin 4) :
    cvqcPrivate12_preparationMode (cvqcPrivate12_preparationIndex mode choice) = mode := by
  have h := choice.isLt
  cases mode <;> simp [cvqcPrivate12_preparationMode, cvqcPrivate12_preparationIndex, RSPComputationMode.codeBit, h]

@[simp] private theorem cvqcPrivate12_preparationEquator_index (mode : RSPComputationMode) (choice : Fin 4) :
    cvqcPrivate12_preparationEquator (cvqcPrivate12_preparationIndex mode choice) = choice := by
  apply Fin.ext
  change (4 * mode.codeBit.toNat + choice.val) % 4 = choice.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt choice.isLt]

/-- Zero is the test sampler. The other indices specify the verifier's
computation mode and the two equatorial bits. -/
def rspRequestCodeIndex (prepare : Bool) (mode : RSPComputationMode) (choice : Fin 4) : Fin 9 :=
  if prepare then (cvqcPrivate12_preparationIndex mode choice).succ else 0

theorem rspRequestCodeIndex_program :
    HasProgram (fun a : Fin 3 → ℕ => if a 0 = 0 then 0 else 1 + 4 * a 1 + a 2) := by
  have h := ifLt (argument (0 : Fin 3)) (constant 1) (constant 0)
    (add (add (constant 1) (mul (constant 4) (argument 1))) (argument 2))
  convert h using 1
  funext a
  simp only [Nat.lt_one_iff]

theorem rspRequestCodeIndex_value (branch : Bool) (mode : RSPComputationMode) (choice : Fin 4) :
    (rspRequestCodeIndex branch mode choice).val =
      if branch.toNat = 0 then 0 else 1 + 4 * mode.codeBit.toNat + choice.val := by
  cases branch <;> simp [rspRequestCodeIndex, cvqcPrivate12_preparationIndex] <;> omega

private theorem cvqcPrivate12_modeWord_getD (modes : List RSPComputationMode) (i : ℕ) :
    (rspModeWord modes).getD i false = (modes.getD i .computational).codeBit := by
  simp only [rspModeWord, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases modes[i]? <;> rfl

/-- Read the mode at the retained index, including the protocol's
computational fallback once all requested states have been kept. -/
theorem rspModeAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (modes : List RSPComputationMode) (i : ℕ),
      f (tup [unary i, rspModeWord modes]) = unary (modes.getD i .computational).codeBit.toNat := by
  obtain ⟨read, hRead, hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let frame := TicketWordAssembly.affineField 1 0
  let tail := StringTransducers.rewriteBits (encNat 1) [] (fun b => [b])
  let count := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hTail : PolyTimeComputable tail := StringTransducers.rewriteBits_polytime ..
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  let prepare (w : Str) := frame (field 0 w) ++ tail (field 1 w)
  have hPrepare : PolyTimeComputable prepare :=
    ((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).append (hTail.comp (hField 1))
  refine ⟨count ∘ read ∘ prepare, hCount.comp (hRead.comp hPrepare), ?_⟩
  intro modes i
  let w := tup [unary i, rspModeWord modes]
  have h₀ : field 0 w = unary i := hF 0 ![unary i, rspModeWord modes]
  have h₁ : field 1 w = rspModeWord modes := hF 1 ![unary i, rspModeWord modes]
  have hFrame : frame (unary i) = encNat i := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hTailEq : tail (rspModeWord modes) = encNat 1 ++ rspModeWord modes := by
    simp [tail, StringTransducers.rewriteBits]
  change count (read (prepare w)) = _
  simp only [prepare, h₀, h₁, hFrame, hTailEq, hr, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Nat.add_zero, cvqcPrivate12_modeWord_getD]
  cases (modes.getD i .computational).codeBit <;> rfl

/-- The two equatorial coin bits are interpreted in the same order as the
original `bitsEquivFin`. -/
theorem rspEquatorIndex_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (coin : Qubits 2), f (List.ofFn coin) = unary (bitsEquivFin 2 coin).val := by
  let out (w : Str) := unary (bitsToNat (fun i : Fin 2 => w.getD i.val false))
  obtain ⟨f, hf, hs⟩ := FiniteStateReadout.bounded_polytime 2 out
  refine ⟨f, hf, fun coin => ?_⟩
  have hRead : (fun i : Fin 2 => (List.ofFn coin).getD i.val false) = coin := by
    funext i
    have hi : i.val < (List.ofFn coin).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  rw [hs _ (by simp), bitsEquivFin_apply]
  simp only [out, hRead]

/-- After the keep decision and the computation mode are selected, a single
polynomial-time program emits both literal question strings. -/
theorem rspAttemptQuestionCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
      (retained : ℕ) (r : RSPAttemptCoins S κ L bits),
      let branch := rspChoosePreparation C₀ modes.length d r.keep
      let mode := modes.getD retained .computational
      let j := rspRequestCodeIndex branch mode (bitsEquivFin 2 r.equatorial)
      let A := rspAttemptRequestAtCount C₀ d modes retained r
      f (tup [unary j.val, tup [List.ofFn r.tags, List.ofFn r.test]]) =
        tup [A.first.fixedCode (Question.frameWidth 9), A.secondMessage] := by
  obtain ⟨test, hTest, hT⟩ := rspTestQuestionCodes_polytime
  choose prep hPrep hP using (fun j : Fin 8 => rspPreparationQuestionCode_polytime
    (cvqcPrivate12_preparationMode j) (cvqcPrivate12_preparationEquator j))
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let close := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  have hEmpty (w : Str) : close w = [] := by
    simp [close, StringTransducers.rewriteBits]
  let p : Fin 9 → Str → Str := Fin.cases (test ∘ field 1)
    (fun i w => tup [prep i (field 0 w), []])
  have hp (i : Fin 9) : PolyTimeComputable (p i) := by
    cases i using Fin.cases with
    | zero => exact hTest.comp (hField 1)
    | succ j =>
      have hNil : PolyTimeComputable (fun _ : Str => ([] : Str)) := by
        have eq : close = fun _ : Str => ([] : Str) := funext hEmpty
        rw [← eq]
        exact hClose
      exact ((hPrep j).comp (hField 0)).tup2 hNil
  obtain ⟨f, hf, hs⟩ := finiteProgramChoice_polytime p hp
  refine ⟨f, hf, ?_⟩
  intro S κ L bits C₀ d modes retained r
  let mode := modes.getD retained .computational
  let eq := bitsEquivFin 2 r.equatorial
  let payload := tup [List.ofFn r.tags, List.ofFn r.test]
  have h₀ : field 0 payload = List.ofFn r.tags := hF 0 ![List.ofFn r.tags, List.ofFn r.test]
  have h₁ : field 1 payload = List.ofFn r.test := hF 1 ![List.ofFn r.tags, List.ofFn r.test]
  change f (tup [unary (rspRequestCodeIndex (rspChoosePreparation C₀ modes.length d r.keep) mode eq).val, payload]) = _
  rw [hs]
  cases hBranch : rspChoosePreparation C₀ modes.length d r.keep
  · simp only [rspRequestCodeIndex, Bool.false_eq_true, if_false, p, Fin.cases_zero, Function.comp_apply, h₁,
      rspAttemptRequestAtCount, hBranch, RSPAttemptRequest.first, RSPAttemptRequest.secondMessage]
    exact hT _ _
  · simp only [rspRequestCodeIndex, if_true, p, Fin.cases_succ, h₀, hP,
      cvqcPrivate12_preparationMode_index, cvqcPrivate12_preparationEquator_index, rspAttemptRequestAtCount, hBranch,
      RSPAttemptRequest.first, RSPAttemptRequest.secondMessage, mode, eq]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRequestRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- The input for one source request consists of its indexed tape record
and the verifier's ordered computation modes. -/
def rspIndexedRequestInput (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str) : Str :=
  tup [tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i], rspModeWord modes]

/-- Index of the request sampler used at a literal attempt. -/
def rspIndexedCodeIndex {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : Fin 9 :=
  let choose := rspIndexedChoice C₀ modes.length d coins
  let retained := (rspKeptIndices choose modes.length i).length
  rspRequestCodeIndex (choose i) (modes.getD retained .computational) (bitsEquivFin 2 (coins i).equatorial)

private theorem cvqcPrivate13_rspIndexedOrdinalAndCodes_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        let A := rspIndexedRequest C₀ d modes coins i
        f (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          tup [unary (rspIndexedCodeIndex C₀ d modes coins i).val,
            tup [A.first.fixedCode (Question.frameWidth 9), A.secondMessage]] := by
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨choose, hChoose, hCh⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨count, hCount, hN⟩ := rspIndexedKeepCount_polytime hS
  obtain ⟨getMode, hGetMode, hm⟩ := rspModeAt_polytime
  obtain ⟨getEquator, hGetEquator, he⟩ := rspEquatorIndex_polytime
  obtain ⟨makeIndex, hMakeIndex, hi⟩ := rspRequestCodeIndex_program
  obtain ⟨questions, hQuestions, hq⟩ := rspAttemptQuestionCodes_polytime
  choose get hGet hG using (fun j : Fin 2 => tupField_polytime j)
  choose coinField hCoinField hF using (fun j : Fin 6 => tupField_polytime j)
  let boolUnary := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hBoolUnary : PolyTimeComputable boolUnary := StringTransducers.rewriteBits_polytime ..
  let branch := boolUnary ∘ choose ∘ get 0
  let mode := getMode ∘ (fun w => tup [count (get 0 w), get 1 w])
  let coins (j : Fin 6) := coinField j ∘ readCoins ∘ get 0
  let equator := getEquator ∘ coins 3
  have hBranch : PolyTimeComputable branch := hBoolUnary.comp (hChoose.comp (hGet 0))
  have hMode : PolyTimeComputable mode := hGetMode.comp ((hCount.comp (hGet 0)).tup2 (hGet 1))
  have hField (j : Fin 6) : PolyTimeComputable (coins j) := (hCoinField j).comp (hCoins.comp (hGet 0))
  have hEquator : PolyTimeComputable equator := hGetEquator.comp (hField 3)
  let ordInput (w : Str) := tup [branch w, mode w, equator w]
  have hOrdInput : PolyTimeComputable ordInput := by
    apply tuple_polytime [branch, mode, equator]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hBranch
    · exact hMode
    · exact hEquator
  let ordinal := makeIndex ∘ ordInput
  let packed (w : Str) := tup [ordinal w, tup [coins 2 w, coins 1 w]]
  have hPacked : PolyTimeComputable packed := (hMakeIndex.comp hOrdInput).tup2 ((hField 2).tup2 (hField 1))
  refine ⟨fun w => tup [ordinal w, questions (packed w)], (hMakeIndex.comp hOrdInput).tup2 (hQuestions.comp hPacked), ?_⟩
  intro C₀ d κ L bits i modes tape hC hd hdK
  let r := rspAttemptCoinsAt S κ L bits i tape
  let K := modes.length
  let record := tup [rspReplayHeader C₀ K d κ L bits tape, unary i]
  let w := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let branchBit := rspChoosePreparation C₀ K d r.keep
  let retained := (rspKeptIndices (rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)) K i).length
  let nextMode := modes.getD retained .computational
  let equatorial := bitsEquivFin 2 r.equatorial
  have h₀ : get 0 w = record := hG 0 ![record, rspModeWord modes]
  have h₁ : get 1 w = rspModeWord modes := hG 1 ![record, rspModeWord modes]
  have hCoinFieldSpec (j : Fin 6) : coins j w = r.fields j := by
    dsimp only [coins, Function.comp_apply]
    rw [h₀, hc, RSPAttemptCoins.encode_fields]
    exact hF j r.fields
  have hBranchSpec : branch w = unary branchBit.toNat := by
    dsimp only [branch, Function.comp_apply]
    rw [h₀, hCh C₀ K d κ L bits i tape hC hd hdK]
    change boolUnary [branchBit] = _
    cases branchBit <;> rfl
  have hModeSpec : mode w = unary nextMode.codeBit.toNat := by
    change getMode (tup [count (get 0 w), get 1 w]) = _
    rw [h₀, h₁, hN C₀ K d κ L bits i tape hC hd hdK]
    exact hm modes retained
  have hEquatorSpec : equator w = unary equatorial.val := by
    change getEquator (coins 3 w) = _
    rw [hCoinFieldSpec]
    exact he r.equatorial
  have hOrdinalSpec : ordinal w = unary (rspRequestCodeIndex branchBit nextMode equatorial).val := by
    dsimp only [ordinal, ordInput, Function.comp_apply]
    rw [hBranchSpec, hModeSpec, hEquatorSpec, rspRequestCodeIndex_value]
    exact hi ![branchBit.toNat, nextMode.codeBit.toNat, equatorial.val]
  change tup [ordinal w, questions (packed w)] = _
  rw [hOrdinalSpec]
  apply congrArg (fun output => tup [unary (rspRequestCodeIndex branchBit nextMode equatorial).val, output])
  simp only [packed, hOrdinalSpec, hCoinFieldSpec]
  exact hq C₀ d modes retained r

theorem rspIndexedCodeIndex_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          unary (rspIndexedCodeIndex C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i).val := by
  obtain ⟨both, hBoth, hSpec⟩ := cvqcPrivate13_rspIndexedOrdinalAndCodes_polytime hS
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (0 : Fin 2)
  refine ⟨get ∘ both, hGet.comp hBoth, ?_⟩
  intro C₀ d κ L bits i modes tape hc hd hdK
  change get (both (rspIndexedRequestInput C₀ d κ L bits i modes tape)) = _
  rw [hSpec _ _ _ _ _ _ _ _ hc hd hdK]
  exact hg ![_,_]

/-- Emit the original plaintext and second-round questions directly from
one indexed tape record and the verifier's computation modes. -/
theorem rspIndexedRequestCodes_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        f (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          tup [A.first.fixedCode (Question.frameWidth 9), A.secondMessage] := by
  obtain ⟨both, hBoth, hSpec⟩ := cvqcPrivate13_rspIndexedOrdinalAndCodes_polytime hS
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨get ∘ both, hGet.comp hBoth, ?_⟩
  intro C₀ d κ L bits i modes tape hc hd hdK
  change get (both (rspIndexedRequestInput C₀ d κ L bits i modes tape)) = _
  rw [hSpec _ _ _ _ _ _ _ _ hc hd hdK]
  exact hg ![_,_]

/-- Compute the literal encrypted first packet, the corresponding secret
key, and the literal second question using the same indexed tape fields. -/
theorem rspIndexedRequestPacket_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let r := rspAttemptCoinsAt S κ L bits i tape
        let sk := (S.gen κ L (List.ofFn r.keygen)).1
        f (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          tup [tup [sk, rspAttemptFirstPacket A r], A.secondMessage] := by
  obtain ⟨query, hQuery, hq⟩ := rspIndexedRequestCodes_polytime hS
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨encrypt, hEncrypt, he⟩ := rspEncryptedPacketWithKey_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose headerField hHeaderField hH using (fun j : Fin 7 => tupField_polytime j)
  choose coinField hCoinField hC using (fun j : Fin 6 => tupField_polytime j)
  let header := field 0 ∘ field 0
  let getPublic (j : Fin 7) := headerField j ∘ header
  let getCoin (j : Fin 6) := coinField j ∘ readCoins ∘ field 0
  let plain := field 0 ∘ query
  let second := field 1 ∘ query
  have hPublic (j : Fin 7) : PolyTimeComputable (getPublic j) :=
    (hHeaderField j).comp ((hField 0).comp (hField 0))
  have hCoin (j : Fin 6) : PolyTimeComputable (getCoin j) := (hCoinField j).comp (hCoins.comp (hField 0))
  have hPlain : PolyTimeComputable plain := (hField 0).comp hQuery
  have hSecond : PolyTimeComputable second := (hField 1).comp hQuery
  let args (w : Str) := tup [getPublic 3 w, getPublic 4 w, getCoin 4 w, plain w, getCoin 5 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [getPublic 3, getPublic 4, getCoin 4, plain, getCoin 5]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hPublic 3
    · exact hPublic 4
    · exact hCoin 4
    · exact hPlain
    · exact hCoin 5
  refine ⟨fun w => tup [encrypt (args w), second w], (hEncrypt.comp hArgs).tup2 hSecond, ?_⟩
  intro C₀ d κ L bits i modes tape hPos hd hdK
  let r := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let w := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let h := rspReplayHeader C₀ modes.length d κ L bits tape
  let row := tup [h, unary i]
  let q := A.first.fixedCode (Question.frameWidth 9)
  let s := A.secondMessage
  have hRow : field 0 w = row := hF 0 ![row, rspModeWord modes]
  have hHeader : header w = h := by
    change field 0 (field 0 w) = _
    rw [hRow]
    exact hF 0 ![h, unary i]
  have hRead (j : Fin 7) : getPublic j w =
      (![unary C₀, unary modes.length, unary d, unary κ, unary L, unary bits, tape] : Fin 7 → Str) j := by
    dsimp only [getPublic, Function.comp_apply]
    rw [hHeader]
    exact hH j ![unary C₀, unary modes.length, unary d, unary κ, unary L, unary bits, tape]
  have hSeed (j : Fin 6) : getCoin j w = r.fields j := by
    dsimp only [getCoin, Function.comp_apply]
    rw [hRow, hc, RSPAttemptCoins.encode_fields]
    exact hC j r.fields
  have hQ : query w = tup [q, s] := hq C₀ d κ L bits i modes tape hPos hd hdK
  have hPlainSpec : plain w = q := by
    dsimp only [plain, Function.comp_apply]
    rw [hQ]
    exact hF 0 ![q,s]
  have hSecondSpec : second w = s := by
    dsimp only [second, Function.comp_apply]
    rw [hQ]
    exact hF 1 ![q,s]
  have hParams : args w = tup [unary κ, unary L, List.ofFn r.keygen, q, List.ofFn r.encrypt] := by
    simp only [args, hRead, hSeed, hPlainSpec]
    rfl
  change tup [encrypt (args w), second w] = _
  rw [hParams, hSecondSpec, he]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPAttemptReplies


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval

/-- For a complete source row, the two replies are precisely the two indexed
entries in the raw verifier-view reply list. -/
theorem rspCompletedReplies_getD (raw : List Str) (i : ℕ) (h : 2*i+1 < raw.length) :
    (rspCompletedReplies raw).getD i ([], []) = (raw.getD (2*i) [], raw.getD (2*i+1) []) := by
  induction i generalizing raw with
  | zero =>
    match raw with
    | [] => simp at h
    | [_] => simp at h
    | _ :: _ :: _ => rfl
  | succ i ih =>
    match raw with
    | [] => simp at h
    | [_] => simp at h
    | first :: second :: rest =>
      have hRest : 2*i+1 < rest.length := by simp only [List.length_cons] at h; omega
      have h₀ : 2*(i+1) = 2*i+1+1 := by omega
      rw [h₀]
      change (rspCompletedReplies rest).getD i ([], []) = _
      exact ih rest hRest

/-- The optional trailing single reply is never part of the attempt log. -/
theorem rspCompletedReplies_take_even (raw : List Str) :
    rspCompletedReplies (raw.take (2*(raw.length/2))) = rspCompletedReplies raw := by
  match raw with
  | [] => rfl
  | [_] => simp [rspCompletedReplies]
  | first :: second :: rest =>
    have h : 2*((first :: second :: rest).length/2) = 2*(rest.length/2)+1+1 := by
      simp only [List.length_cons]
      omega
    rw [h]
    change (first,second) :: rspCompletedReplies (rest.take (2*(rest.length/2))) = _
    rw [rspCompletedReplies_take_even rest]
    rfl

theorem rspVerifierPrefixLog_take_even (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) :
    rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (raw.take (2*(raw.length/2))) =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw := by
  simp only [rspVerifierPrefixLog, rspPrefixRows, rspCompletedReplies_take_even]

/-- Read both clipped replies from the actual `ClassicalVerifier.view`,
using the original two slots reserved for every source attempt. -/
theorem rspVerifierAttemptReplies_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input coins : Str) (tr : List (Str × Str)) (i : ℕ),
        2*i+1 < tr.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let reply := (rspCompletedReplies raw).getD i ([], [])
        f (tup [unary i, V.view input coins tr]) = tup [reply.1, reply.2] := by
  obtain ⟨read, hRead, hr⟩ := verifierReplyField_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let get (offset : ℕ) (w : Str) := read (tup [TicketWordAssembly.affineField 4 offset (field 0 w), field 1 w])
  have hGet (offset : ℕ) : PolyTimeComputable (get offset) :=
    hRead.comp (((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).tup2 (hField 1))
  refine ⟨fun w => tup [get 1 w, get 3 w], (hGet 1).tup2 (hGet 3), ?_⟩
  intro V input coins tr i hi
  let w := tup [unary i, V.view input coins tr]
  let raw := tr.map fun p => p.2.take (V.msgBound input)
  have h₀ : field 0 w = unary i := hF 0 ![unary i, V.view input coins tr]
  have h₁ : field 1 w = V.view input coins tr := hF 1 ![unary i, V.view input coins tr]
  have hAt (j offset : ℕ) (hj : j < tr.length) (ho : 4*i+offset = 2*j+1) :
      get offset w = raw.getD j [] := by
    let before := tr.take j
    let after := tr.drop (j+1)
    let pair := tr[j]
    have hCount : before.length = j := by simp [before, Nat.min_eq_left hj.le]
    have hSplit : before ++ pair :: after = tr := by
      dsimp only [before, pair, after]
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have h := hr V input coins before after pair.1 pair.2
    have hPairs : (pair.1, pair.2) = pair := Prod.eta _
    rw [hCount, hPairs, hSplit] at h
    dsimp only [get]
    rw [h₀, h₁, TicketWordAssembly.affineField_spec, ho, h]
    have hIndex : j < raw.length := by simpa [raw] using hj
    rw [List.getD_eq_getElem _ _ hIndex, List.getElem_map]
  have hFirst := hAt (2*i) 1 (by omega) (by omega)
  have hSecond := hAt (2*i+1) 3 hi (by omega)
  have hRaw : 2*i+1 < raw.length := by simpa [raw] using hi
  change tup [get 1 w, get 3 w] = _
  rw [hFirst, hSecond, rspCompletedReplies_getD raw i hRaw]

/-- The clipped reply at any existing verifier round, including the final
tag round after the pairs of source replies. -/
theorem rspVerifierIndexedReply_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input tape : Str) (tr : List (Str × Str)) (i : ℕ) (hi : i < tr.length),
        f (tup [unary i, V.view input tape tr]) = tr[i].2.take (V.msgBound input) := by
  obtain ⟨read, hRead, hr⟩ := verifierReplyField_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let code := TicketWordAssembly.affineField 2 1
  let ready (w : Str) := tup [code (field 0 w), field 1 w]
  have hReady : PolyTimeComputable ready :=
    ((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).tup2 (hField 1)
  refine ⟨read ∘ ready, hRead.comp hReady, ?_⟩
  intro V input tape tr i hi
  let before := tr.take i
  let after := tr.drop (i+1)
  let pair := tr[i]
  let w := tup [unary i, V.view input tape tr]
  have hLen : before.length = i := by simp [before, Nat.min_eq_left hi.le]
  have hSplit : before ++ pair :: after = tr := by
    dsimp only [before, pair, after]
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have h := hr V input tape before after pair.1 pair.2
  rw [hLen, show (pair.1, pair.2) = pair from Prod.eta _, hSplit] at h
  change read (ready w) = _
  simp only [ready, show field 0 w = unary i from hF 0 ![unary i,V.view input tape tr],
    show field 1 w = V.view input tape tr from hF 1 ![unary i,V.view input tape tr],
    code, TicketWordAssembly.affineField_spec]
  exact h

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPVoteRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- The evidence needed for one private test vote, including both original
raw transcript fields and the fixed evaluation circuit code. -/
def rspIndexedVoteInput (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode)
    (tape code : Str) (reply : Str × Str) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape, code, reply.1, reply.2]

/-- Reconstruct one indexed test vote using the original encrypted query,
first-reply decoder, and two raw transcript fields. Preparation returns no win. -/
private theorem cvqcPrivate15_rspIndexedDecodedAndWin_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let r := rspAttemptCoinsAt S κ L bits i tape
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) =
          tup [rspAttemptDecode (sourceFirstDecoder code) A r reply.1,
            [rspIndexedWin (sourceFirstDecoder code) C₀ d modes
              (fun j => rspAttemptCoinsAt S κ L bits j tape) (fun _ => reply) i]] := by
  obtain ⟨packet, hPacket, hp⟩ := rspIndexedRequestPacket_polytime hS
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨branch, hBranch, hb⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨decode, hDecode, hd⟩ := decodeFirstReply_polytime hS
  obtain ⟨vote, hVote, hv⟩ := rspTestAcceptsReport_polytime
  choose get hGet hG using (fun j : Fin 4 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨getTest, hGetTest, ht⟩ := tupField_polytime (1 : Fin 6)
  let row := field 0 ∘ get 0
  let privatePacket := field 0 ∘ packet ∘ get 0
  let key := field 0 ∘ privatePacket
  let message := field 1 ∘ privatePacket
  let test := getTest ∘ readCoins ∘ row
  have hRow : PolyTimeComputable row := (hField 0).comp (hGet 0)
  have hPrivate : PolyTimeComputable privatePacket := (hField 0).comp (hPacket.comp (hGet 0))
  have hKey : PolyTimeComputable key := (hField 0).comp hPrivate
  have hMessage : PolyTimeComputable message := (hField 1).comp hPrivate
  have hTest : PolyTimeComputable test := hGetTest.comp (hCoins.comp hRow)
  let decodeArgs (w : Str) := tup [key w, get 1 w, message w, get 2 w]
  have hDecodeArgs : PolyTimeComputable decodeArgs := by
    apply tuple_polytime [key, get 1, message, get 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hKey
    · exact hGet 1
    · exact hMessage
    · exact hGet 2
  let decoded := decode ∘ decodeArgs
  let voteArgs (w : Str) := tup [test w, decoded w, get 3 w]
  have hVoteArgs : PolyTimeComputable voteArgs := by
    apply tuple_polytime [test, decoded, get 3]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTest
    · exact hDecode.comp hDecodeArgs
    · exact hGet 3
  let checked := vote ∘ voteArgs
  let tally (w : Str) := [!w.getD 0 false && w.getD 1 false]
  obtain ⟨out, hOut, ho⟩ := FiniteStateReadout.bounded_polytime 2 tally
  refine ⟨fun w => tup [decoded w, out (branch (row w) ++ checked w)],
    (hDecode.comp hDecodeArgs).tup2 (hOut.comp ((hBranch.comp hRow).append (hVote.comp hVoteArgs))), ?_⟩
  intro C₀ d κ L bits i modes tape code reply hC hdPos hdK
  let r := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let v := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let w := rspIndexedVoteInput C₀ d κ L bits i modes tape code reply
  let input : Fin 4 → Str := ![v, code, reply.1, reply.2]
  let rk := (S.gen κ L (List.ofFn r.keygen)).1
  let msg := rspAttemptFirstPacket A r
  let first := rspAttemptDecode (sourceFirstDecoder code) A r reply.1
  let keep := rspChoosePreparation C₀ modes.length d r.keep
  let won := (sourceTrial (sampleSourceCoins (bits+120) r.test)).acceptsReport first reply.2
  have hInput (j : Fin 4) : get j w = input j := hG j input
  have hRecord : row w = tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i] := by
    change field 0 (get 0 w) = _
    rw [hInput]
    exact hF 0 ![tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i], rspModeWord modes]
  have hKeep : branch (row w) = [keep] := by rw [hRecord]; exact hb _ _ _ _ _ _ _ _ hC hdPos hdK
  have hTestSpec : test w = List.ofFn r.test := by
    dsimp only [test, Function.comp_apply]
    rw [hRecord, hc, RSPAttemptCoins.encode_fields]
    change getTest (tup (List.ofFn r.fields)) = r.fields 1
    exact ht r.fields
  have hPacketSpec : privatePacket w = tup [rk, msg] := by
    dsimp only [privatePacket, Function.comp_apply]
    rw [hInput]
    change field 0 (packet v) = _
    rw [hp _ _ _ _ _ _ _ _ hC hdPos hdK]
    exact hF 0 ![tup [rk, msg], A.secondMessage]
  have hKeySpec : key w = rk := by
    change field 0 (privatePacket w) = _
    rw [hPacketSpec]
    exact hF 0 ![rk,msg]
  have hMsgSpec : message w = msg := by
    change field 1 (privatePacket w) = _
    rw [hPacketSpec]
    exact hF 1 ![rk,msg]
  have hDecodeSpec : decoded w = first := by
    dsimp only [decoded, Function.comp_apply, decodeArgs]
    rw [hKeySpec, hMsgSpec, hInput, hInput]
    let ek := (S.gen κ L (List.ofFn r.keygen)).2
    let ct := S.enc κ rk (A.first.fixedCode (Question.frameWidth 9)) (List.ofFn r.encrypt)
    change decode (tup [rk, code, tup [ek, ct], reply.1]) = _
    exact hd rk code ek ct reply.1
  have hChecked : checked w = [won] := by
    dsimp only [checked, Function.comp_apply, voteArgs]
    rw [hTestSpec, hDecodeSpec, hInput]
    exact hv (bits+120) r.test first reply.2
  change tup [decoded w, out (branch (row w) ++ checked w)] = _
  rw [hDecodeSpec]
  apply congrArg (fun result => tup [first, result])
  rw [hKeep, hChecked, ho _ (by simp)]
  change [!keep && won] = _
  have hVoteChoice : rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits i tape).keep = keep := rfl
  cases hBranch : keep
  · simp only [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, hVoteChoice, hBranch,
      Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
    change [won] = _
    unfold won first A rspIndexedRequest rspAttemptRequestAtCount
    rw [hVoteChoice, hBranch]
    rfl
  · simp only [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, hVoteChoice, hBranch,
      if_true, Bool.not_true, Bool.false_and]

/-- The private decoded first reply on the same indexed row input. It is
also used to recover the retained tag labels. -/
theorem rspIndexedDecodedFirst_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let r := rspAttemptCoinsAt S κ L bits i tape
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) =
          rspAttemptDecode (sourceFirstDecoder code) A r reply.1 := by
  obtain ⟨both, hBoth, hSpec⟩ := cvqcPrivate15_rspIndexedDecodedAndWin_polytime hS
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (0 : Fin 2)
  refine ⟨get ∘ both, hGet.comp hBoth, ?_⟩
  intro C₀ d κ L bits i modes tape code reply hc hd hdK
  change get (both (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply)) = _
  rw [hSpec _ _ _ _ _ _ _ _ _ _ hc hd hdK]
  exact hg ![_,_]

theorem rspIndexedWin_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) =
          [rspIndexedWin (sourceFirstDecoder code) C₀ d modes
            (fun j => rspAttemptCoinsAt S κ L bits j tape) (fun _ => reply) i] := by
  obtain ⟨both, hBoth, hSpec⟩ := cvqcPrivate15_rspIndexedDecodedAndWin_polytime hS
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨get ∘ both, hGet.comp hBoth, ?_⟩
  intro C₀ d κ L bits i modes tape code reply hc hd hdK
  change get (both (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply)) = _
  rw [hSpec _ _ _ _ _ _ _ _ _ _ hc hd hdK]
  exact hg ![_,_]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCounterRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- A shared source context followed by the clipped, original verifier view. -/
def rspVerifierCounterInput (C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode)
    (tape code view : Str) : Str :=
  tup [tup [rspReplayHeader C₀ modes.length d κ L bits tape, rspModeWord modes, code, view], unary n]

/-- Count true outputs from a uniform indexed row program. -/
theorem countIndexedBits_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ count : Str → Str, PolyTimeComputable count ∧
      ∀ (header : Str) (n : ℕ) (p : ℕ → Bool),
        (∀ i < n, f (tup [header, unary i]) = [p i]) →
        count (tup [header, unary n]) = unary ((List.range n).filter p).length := by
  obtain ⟨run, hRun, hr⟩ := NativeTemplateStream.indexedRows_polytime hf
  let tally := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hTally : PolyTimeComputable tally := StringTransducers.rewriteBits_polytime ..
  have hCount (xs : List ℕ) (p : ℕ → Bool) :
      tally (xs.flatMap fun i => [p i]) = unary (xs.filter p).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : p x <;> simp_all [tally, StringTransducers.rewriteBits, unary, List.replicate_succ]
  refine ⟨tally ∘ run, hTally.comp hRun, ?_⟩
  intro header n p hp
  have hRows : run (tup [header, unary n]) = (List.range n).flatMap (fun i => [p i]) := by
    rw [hr]
    exact List.flatMap_congr (fun i hi => hp i (List.mem_range.mp hi))
  change tally (run (tup [header, unary n])) = _
  rw [hRows, hCount]

/-- All three counters read the original view. Every tested row reconstructs
its own encrypted request and then applies the exact reply predicate. -/
theorem rspVerifierCounters_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        n ≤ tr.length / 2 → 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspIndexedLog (sourceFirstDecoder code) C₀ d modes
          (fun i => rspAttemptCoinsAt S κ L bits i tape)
          (fun i => (rspCompletedReplies raw).getD i ([], [])) n
        f (rspVerifierCounterInput C₀ d κ L bits n modes tape code (V.view input tape tr)) =
          tup [unary log.retained.length, unary log.tests, unary log.wins] := by
  obtain ⟨keep, hKeep, hk⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨countKeep, hCountKeep, hkc⟩ := rspIndexedKeepCount_polytime hS
  obtain ⟨vote, hVote, hv⟩ := rspIndexedWin_polytime hS
  obtain ⟨readReply, hReply, hr⟩ := rspVerifierAttemptReplies_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose inner hInner hI using (fun j : Fin 4 => tupField_polytime j)
  let header := outer 0
  let index := outer 1
  let context (j : Fin 4) := inner j ∘ header
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hInner j).comp (hOuter 0)
  let row (w : Str) := tup [context 0 w, index w]
  have hRow : PolyTimeComputable row := (hContext 0).tup2 (hOuter 1)
  let neg := StringTransducers.rewriteBits [] [] (fun b => [!b])
  have hNeg : PolyTimeComputable neg := StringTransducers.rewriteBits_polytime ..
  let tested := neg ∘ keep ∘ row
  have hTested : PolyTimeComputable tested := hNeg.comp (hKeep.comp hRow)
  let request (w : Str) := tup [row w, context 1 w]
  let reply := readReply ∘ (fun w => tup [index w, context 3 w])
  have hRequest : PolyTimeComputable request := hRow.tup2 (hContext 1)
  have hRead : PolyTimeComputable reply := hReply.comp ((hOuter 1).tup2 (hContext 3))
  let response (j : Fin 2) := outer j ∘ reply
  have hResponse (j : Fin 2) : PolyTimeComputable (response j) := (hOuter j).comp hRead
  let voteInput (w : Str) := tup [request w, context 2 w, response 0 w, response 1 w]
  have hVoteInput : PolyTimeComputable voteInput := by
    apply tuple_polytime [request, context 2, response 0, response 1]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hRequest
    · exact hContext 2
    · exact hResponse 0
    · exact hResponse 1
  let won := vote ∘ voteInput
  obtain ⟨ct, hCT, hct⟩ := countIndexedBits_polytime hTested
  obtain ⟨cw, hCW, hcw⟩ := countIndexedBits_polytime (hVote.comp hVoteInput)
  let retained := countKeep ∘ row
  have hRetained : PolyTimeComputable retained := hCountKeep.comp hRow
  refine ⟨fun w => tup [retained w, ct w, cw w], tuple_polytime [retained, ct, cw] ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hRetained
    · exact hCT
    · exact hCW
  · intro V input tr C₀ d κ L bits n modes tape code hN hC hd hdK
    let K := modes.length
    let H := rspReplayHeader C₀ K d κ L bits tape
    let view := V.view input tape tr
    let headerInput : Fin 4 → Str := ![H, rspModeWord modes, code, view]
    let headerWord := tup (List.ofFn headerInput)
    let word (i : ℕ) := tup [headerWord, unary i]
    let raw := tr.map fun p => p.2.take (V.msgBound input)
    let responses (i : ℕ) := (rspCompletedReplies raw).getD i ([], [])
    let coins (i : ℕ) := rspAttemptCoinsAt S κ L bits i tape
    let isKeep := rspIndexedChoice C₀ K d coins
    let isWin := rspIndexedWin (sourceFirstDecoder code) C₀ d modes coins responses
    have hIndex (i : ℕ) : index (word i) = unary i := hO 1 ![headerWord, unary i]
    have hContextSpec (i : ℕ) (j : Fin 4) : context j (word i) = headerInput j := by
      change inner j (header (word i)) = _
      rw [show header (word i) = headerWord from hO 0 ![headerWord, unary i]]
      exact hI j headerInput
    have hRowSpec (i : ℕ) : row (word i) = tup [H, unary i] := by
      simp only [row, hContextSpec, hIndex]
      rfl
    have hKeepCount : retained (word n) = unary (rspKeptIndices isKeep K n).length := by
      change countKeep (row (word n)) = _
      rw [hRowSpec]
      exact hkc C₀ K d κ L bits n tape hC hd hdK
    have hTestRow (i : ℕ) : tested (word i) = [!(isKeep i)] := by
      change neg (keep (row (word i))) = _
      rw [hRowSpec, hk C₀ K d κ L bits i tape hC hd hdK]
      rfl
    have hReplySpec (i : ℕ) (hi : i < n) : reply (word i) = tup [(responses i).1, (responses i).2] := by
      change readReply (tup [index (word i), context 3 (word i)]) = _
      simp only [hIndex, hContextSpec]
      exact hr V input tape tr i (by omega)
    have hWinRow (i : ℕ) (hi : i < n) : won (word i) = [isWin i] := by
      have hResponseSpec (j : Fin 2) : response j (word i) = (![ (responses i).1, (responses i).2] : Fin 2 → Str) j := by
        change outer j (reply (word i)) = _
        rw [hReplySpec i hi]
        exact hO j ![(responses i).1, (responses i).2]
      have hInput : voteInput (word i) = rspIndexedVoteInput C₀ d κ L bits i modes tape code (responses i) := by
        simp only [voteInput, request, hRowSpec, hContextSpec, hResponseSpec]
        rfl
      change vote (voteInput (word i)) = _
      rw [hInput, hv C₀ d κ L bits i modes tape code (responses i) hC hd hdK]
      unfold isWin rspIndexedWin
      cases rspIndexedRequest C₀ d modes coins i <;> rfl
    have hTestCount := hct headerWord n (fun i => !(isKeep i)) (fun i _ => hTestRow i)
    have hWinCount := hcw headerWord n isWin hWinRow
    change tup [retained (word n), ct (word n), cw (word n)] = _
    rw [hKeepCount, hTestCount, hWinCount]
    simp only [rspIndexedLog, List.length_reverse, List.length_map]
    rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCounterDecision


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate17_rspCounterDecision_program : HasProgram (fun a : Fin 6 → ℕ =>
    (decide (a 1 ≤ a 3) && rspScoreAccepted (a 0) (a 1) (a 2) (a 4) (a 5)).toNat) := by
  obtain ⟨run, hRun, hr⟩ := rspScoreDecisionOfCounts_polytime
  have raw : HasProgram (fun a : Fin 5 → ℕ => (rspScoreDecisionOfCounts (a 0) (a 1) (a 2) (a 3) (a 4)).toNat) := by
    refine ⟨run, hRun, fun a => ?_⟩
    exact hr (a 0) (a 1) (a 2) (a 3) (a 4)
  let constants : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0, fun a => a 1, fun a => a 2]
  have hc (i : Fin 3) : HasProgram (constants i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  let args : Fin 5 → (Fin 6 → ℕ) → ℕ :=
    ![fun a => rspCalibrationNumerator (a 0) (a 1) (a 2),
      fun a => rspAttemptCount (a 0) (a 1) (a 2), fun a => a 2, fun a => a 4, fun a => a 5]
  have hArgs (j : Fin 5) : HasProgram (args j) := by
    fin_cases j
    · exact reindex rspCalibrationNumerator_program constants hc
    · exact reindex rspAttemptCount_program constants hc
    · exact argument 2
    · exact argument 4
    · exact argument 5
  have hScore : HasProgram (fun a : Fin 6 → ℕ => (rspScoreAccepted (a 0) (a 1) (a 2) (a 4) (a 5)).toNat) :=
    reindex raw args hArgs
  have h := ifLt (argument (3 : Fin 6)) (argument 1) (constant 0) hScore
  convert h using 1
  funext a
  by_cases ht : a 3 < a 1
  · simp [ht, Nat.not_le_of_gt ht]
  · simp [ht, Nat.le_of_not_gt ht]

/-- Evaluate the source score and kept-count predicates from the
trusted summary, after the original source replies have been decoded. -/
theorem rspLoggedAttemptChecks_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (C₀ d K : ℕ) (log : RSPAttemptLog),
      f (tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins]) =
        unary (rspAttemptChecks C₀ d K log).toNat := by
  obtain ⟨f,hTime,hf⟩ := cvqcPrivate17_rspCounterDecision_program
  refine ⟨f,hTime,?_⟩
  intro C₀ d K log
  exact hf ![C₀,K,d,log.retained.length,log.tests,log.wins]

/-- Apply the published score and kept-count checks using their exact
polynomial-time computation on the original verifier view. -/
theorem rspVerifierCounterChecks_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          unary (rspAttemptChecks C₀ d modes.length log).toNat := by
  obtain ⟨count, hCount, hc⟩ := rspVerifierCounters_polytime hS
  obtain ⟨compare, hCompare, hq⟩ := cvqcPrivate17_rspCounterDecision_program
  obtain ⟨outer, hOuter, hO⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨header, hHeader, hH⟩ := tupField_polytime (0 : Fin 4)
  choose getParameters hGetParameters hp using (fun j : Fin 7 => tupField_polytime j)
  choose getCounters hGetCounters hn using (fun j : Fin 3 => tupField_polytime j)
  let parameter (j : Fin 7) := getParameters j ∘ header ∘ outer
  let counter (j : Fin 3) := getCounters j ∘ count
  have hParameter (j : Fin 7) : PolyTimeComputable (parameter j) := (hGetParameters j).comp (hHeader.comp hOuter)
  have hCounter (j : Fin 3) : PolyTimeComputable (counter j) := (hGetCounters j).comp hCount
  let args (w : Str) := tup [parameter 0 w, parameter 1 w, parameter 2 w, counter 0 w, counter 1 w, counter 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [parameter 0, parameter 1, parameter 2, counter 0, counter 1, counter 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hParameter 0
    · exact hParameter 1
    · exact hParameter 2
    · exact hCounter 0
    · exact hCounter 1
    · exact hCounter 2
  refine ⟨compare ∘ args, hCompare.comp hArgs, ?_⟩
  intro V input tr C₀ d κ L bits modes tape code hC hd hdK
  let n := tr.length / 2
  let K := modes.length
  let view := V.view input tape tr
  let w := rspVerifierCounterInput C₀ d κ L bits n modes tape code view
  let p : Fin 7 → Str := ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  let headerWord := tup [rspReplayHeader C₀ K d κ L bits tape, rspModeWord modes, code, view]
  let raw := tr.map fun x => x.2.take (V.msgBound input)
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
  have hLength : raw.length / 2 = n := by simp [raw, n]
  have hLog : log = rspIndexedLog (sourceFirstDecoder code) C₀ d modes
      (fun i => rspAttemptCoinsAt S κ L bits i tape) (fun i => (rspCompletedReplies raw).getD i ([], [])) n := by
    unfold log
    rw [rspVerifierPrefixLog_eq_indexed, hLength]
  have hGet (j : Fin 7) : parameter j w = p j := by
    dsimp only [parameter, Function.comp_apply]
    rw [show outer w = headerWord from hO ![headerWord, unary n]]
    rw [show header headerWord = rspReplayHeader C₀ K d κ L bits tape from
      hH ![rspReplayHeader C₀ K d κ L bits tape, rspModeWord modes, code, view]]
    exact hp j p
  have hCounted : count w = tup [unary log.retained.length, unary log.tests, unary log.wins] := by
    rw [hc V input tr C₀ d κ L bits n modes tape code le_rfl hC hd hdK, ← hLog]
  let counts : Fin 3 → Str := ![unary log.retained.length, unary log.tests, unary log.wins]
  have hGetCount (j : Fin 3) : counter j w = counts j := by
    dsimp only [counter, Function.comp_apply]
    rw [hCounted]
    exact hn j counts
  change compare (args w) = _
  simp only [args, hGet, hGetCount]
  exact hq ![C₀,K,d,log.retained.length,log.tests,log.wins]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNextSelection


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic

/-- Indices of the first packet, second question, tag packet, and empty
message in the source verifier's fixed-round dispatcher. -/
def rspNextCase (attempts rounds score : ℕ) : Fin 4 :=
  if rounds < 2*attempts then
    if rounds % 2 = 0 then 0 else 1
  else if 2*attempts < rounds then 3
  else if score = 0 then 3 else 2

theorem rspNextCase_program : HasProgram (fun a : Fin 3 → ℕ => (rspNextCase (a 0) (a 1) (a 2)).val) := by
  let cutoff (a : Fin 3 → ℕ) := 2*a 0
  have hCut : HasProgram cutoff := mul (constant 2) (argument 0)
  have hRound : HasProgram (fun a : Fin 3 → ℕ => a 1) := argument 1
  let left (a : Fin 3 → ℕ) := a 1 - 2*(a 1 / 2)
  have hLeft : HasProgram left := sub hRound (mul (constant 2) (UnaryVariableDivision.div hRound (constant 2)))
  have hCases := ifLt hRound hCut
    (ifLt hLeft (constant 1) (constant 0) (constant 1))
    (ifLt hCut hRound (constant 3) (ifLt (argument 2) (constant 1) (constant 3) (constant 2)))
  convert hCases using 1
  funext a
  have hRem : left a = a 1 % 2 := by
    have he := Nat.mod_add_div (a 1) 2
    unfold left
    omega
  unfold rspNextCase
  rw [hRem]
  simp only [cutoff, Nat.lt_one_iff]
  split_ifs <;> rfl

/-- The four-way dispatch matches the original source verifier exactly. -/
theorem rspVerifierNext_select (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) :
    let K := modes.length
    let N := rspAttemptCount C₀ K d
    let current := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
    let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) (raw.length/2)
    let packet := rspAttemptFirstPacket A (rspAttemptCoinsAt S κ L bits (raw.length/2) tape)
    let choices : Fin 4 → Str := ![packet, A.secondMessage, rspVerifierTagMessage r current, []]
    rspVerifierNext S κ L bits C₀ d r modes decode tape raw =
      choices (rspNextCase N raw.length (rspAttemptChecks C₀ d K current).toNat) := by
  dsimp only
  let K := modes.length
  let N := rspAttemptCount C₀ K d
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
  have hCount : log.attempts = raw.length / 2 := rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) (raw.length/2)
  have hRequest : rspAttemptRequest C₀ d modes log (rspAttemptCoinsAt S κ L bits (raw.length/2) tape) = A := by
    rw [show log = rspIndexedLog decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape)
      (fun j => (rspCompletedReplies raw).getD j ([], [])) (raw.length/2) from
      rspVerifierPrefixLog_eq_indexed S κ L bits C₀ d modes decode tape raw]
    simp only [rspAttemptRequest, A, rspIndexedRequest, rspIndexedLog, List.length_reverse, List.length_map]
  have hBefore : log.attempts < N ↔ raw.length < 2*N := by rw [hCount]; omega
  let seed (i : ℕ) := rspAttemptCoinsAt S κ L bits i tape
  change (if log.attempts < N then
    let p := seed log.attempts
    let request := rspAttemptRequest C₀ d modes log p
    if raw.length % 2 = 0 then rspAttemptFirstPacket request p else request.secondMessage
  else if raw.length = 2*N ∧ rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else []) =
    (![rspAttemptFirstPacket A (seed (raw.length/2)), A.secondMessage, rspVerifierTagMessage r log, []] : Fin 4 → Str)
      (rspNextCase N raw.length (rspAttemptChecks C₀ d K log).toNat)
  unfold rspNextCase
  by_cases h : raw.length < 2*N
  · rw [if_pos (hBefore.mpr h), if_pos h, hCount]
    change (if raw.length % 2 = 0 then
      rspAttemptFirstPacket (rspAttemptRequest C₀ d modes log (seed (raw.length/2))) (seed (raw.length/2))
      else (rspAttemptRequest C₀ d modes log (seed (raw.length/2))).secondMessage) = _
    rw [show rspAttemptRequest C₀ d modes log (seed (raw.length/2)) = A from hRequest]
    split_ifs <;> rfl
  · rw [if_neg (fun hEarly => h (hBefore.mp hEarly)), if_neg h]
    by_cases hLate : 2*N < raw.length
    · have hNot : raw.length ≠ 2*N := Nat.ne_of_gt hLate
      simp only [hLate, if_true, hNot, false_and, if_false]
      rfl
    · have he : raw.length = 2*N := by omega
      simp only [he, true_and, lt_irrefl, if_false]
      cases rspAttemptChecks C₀ d K log <;> rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagMessageRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate19_rspKeptIndices_filter (choose : ℕ → Bool) (K n : ℕ) :
    rspKeptIndices choose K n = (List.range n).filter fun i =>
      choose i && decide ((rspKeptIndices choose K i).length < K) := by
  induction n with
  | zero => simp [rspKeptIndices]
  | succ n ih =>
    rw [rspKeptIndices_succ, List.range_succ, List.filter_append, ← ih]
    by_cases h : (choose n && decide ((rspKeptIndices choose K n).length < K)) = true
    · simp only [h, if_true, List.filter_cons, List.filter_nil]
    · simp only [h, Bool.false_eq_true, if_false, List.filter_cons, List.filter_nil, List.append_nil]

/-- Emit the original retained attempt IDs as a framed unary tuple in
chronological order, stopping at the requested number of preparations. -/
theorem rspVerifierKeptIndicesWord_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ K d κ L bits n : ℕ) (tape : Str), 1 ≤ C₀ → 0 < d → d ≤ K →
        let choose := rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)
        f (tup [rspReplayHeader C₀ K d κ L bits tape, unary n]) =
          tup ((rspKeptIndices choose K n).map unary) := by
  obtain ⟨keep, hKeep, hk⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨count, hCount, hn⟩ := rspIndexedKeepCount_polytime hS
  obtain ⟨emit, hEmit, he⟩ := RepeatEmitter.repeatPayload_polytime
  obtain ⟨gate, hGate, hg⟩ := ifLt (argument (1 : Fin 3)) (argument 2) (argument 0) (constant 0)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨getK, hGetK, hK⟩ := tupField_polytime (1 : Fin 7)
  let toUnary := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hUnary : PolyTimeComputable toUnary := StringTransducers.rewriteBits_polytime ..
  let packed (w : Str) := tup [toUnary (keep w), count w, getK (field 0 w)]
  have hPacked : PolyTimeComputable packed := by
    apply tuple_polytime [toUnary ∘ keep, count, getK ∘ field 0]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hUnary.comp hKeep
    · exact hCount
    · exact hGetK.comp (hField 0)
  let frame := TicketWordAssembly.affineField 1 0
  let body (w : Str) := emit (frame (gate (packed w)) ++ selfDelim (field 1 w))
  have hBody : PolyTimeComputable body := hEmit.comp
    (((TicketWordAssembly.affineField_polytime _ _).comp (hGate.comp hPacked)).append
      (StringTransducers.selfDelim_polytime.comp (hField 1)))
  obtain ⟨out, hOut, ho⟩ := NativeTemplateStream.indexedRows_polytime hBody
  refine ⟨out, hOut, ?_⟩
  intro C₀ K d κ L bits n tape hc hd hdK
  let header := rspReplayHeader C₀ K d κ L bits tape
  let word (i : ℕ) := tup [header, unary i]
  let choose := rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)
  let retained (i : ℕ) := (rspKeptIndices choose K i).length
  let keepIndex (i : ℕ) := choose i && decide (retained i < K)
  have hFrame (c : ℕ) : frame (unary c) = encNat c := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hOne (i : ℕ) : body (word i) = if keepIndex i then selfDelim (unary i) else [] := by
    have hChosen : toUnary (keep (word i)) = unary (choose i).toNat := by
      rw [hk C₀ K d κ L bits i tape hc hd hdK]
      change toUnary [choose i] = _
      cases choose i <;> rfl
    have hCountEq : count (word i) = unary (retained i) := hn C₀ K d κ L bits i tape hc hd hdK
    have hLimit : getK (field 0 (word i)) = unary K := by
      rw [show field 0 (word i) = header from hF 0 ![header, unary i]]
      exact hK ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
    have hFieldIndex : field 1 (word i) = unary i := hF 1 ![header, unary i]
    have hGateEq : gate (packed (word i)) = unary (if retained i < K then (choose i).toNat else 0) := by
      simp only [packed, hChosen, hCountEq, hLimit]
      exact hg ![(choose i).toNat, retained i, K]
    dsimp only [body]
    rw [hGateEq, hFrame, hFieldIndex, he]
    by_cases hl : retained i < K
    · cases hc' : choose i <;> simp [keepIndex, hl, hc', RepeatEmitter.repeatPayload]
    · simp [keepIndex, hl, RepeatEmitter.repeatPayload]
  rw [ho]
  change (List.range n).flatMap (fun i => body (word i)) = _
  simp_rw [hOne]
  rw [show rspKeptIndices choose K n = (List.range n).filter keepIndex from cvqcPrivate19_rspKeptIndices_filter choose K n]
  generalize List.range n = rows
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    cases h : keepIndex x <;> simp [h, ih, tup]

/-- Compute the literal tag packet from the original tape. The only data
sent are the grid size and chronological retained attempt IDs. -/
theorem rspVerifierTagMessage_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits r : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
        (tape : Str) (raw : List Str), 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (tup [unary r, tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary (raw.length/2)]]) =
          rspVerifierTagMessage r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw) := by
  obtain ⟨indices, hIndices, hi⟩ := rspVerifierKeptIndicesWord_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => tup [field 0 w, indices (field 1 w)], (hField 0).tup2 (hIndices.comp (hField 1)), ?_⟩
  intro C₀ d κ L bits r modes decode tape raw hc hd hdK
  let indexInput := tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary (raw.length/2)]
  let w := tup [unary r, indexInput]
  have hR : field 0 w = unary r := hF 0 ![unary r,indexInput]
  have hIndex : field 1 w = indexInput := hF 1 ![unary r,indexInput]
  change tup [field 0 w, indices (field 1 w)] = _
  rw [hR, hIndex, hi _ _ _ _ _ _ _ _ hc hd hdK, rspVerifierPrefixLog_eq_indexed]
  simp [rspVerifierTagMessage, rspIndexedLog, List.map_map, Function.comp_def, rspIndexedRetained]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNextRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Public source parameters and the ordinary verifier view. The inner tape
is copied from that view when this format is instantiated. -/
def rspVerifierRuntimeInput (C₀ d κ L bits r : ℕ) (modes : List RSPComputationMode) (tape code view : Str) : Str :=
  tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary r, rspModeWord modes, code, view]

/-- The entire source-stage next-message function, including the decision
to send a tag packet, is a uniform polynomial-time string program. -/
theorem rspVerifierNext_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits r : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        f (rspVerifierRuntimeInput C₀ d κ L bits r modes tape code (V.view input tape tr)) =
          rspVerifierNext S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw := by
  obtain ⟨round, hRound, hr⟩ := verifierTranscriptLength_polytime
  obtain ⟨div, hDiv, hdv⟩ := UnaryVariableDivision.quotient_polytime
  obtain ⟨quota, hQuota, hN⟩ := rspAttemptCount_program
  obtain ⟨packet, hPacket, hp⟩ := rspIndexedRequestPacket_polytime hS
  obtain ⟨tag, hTag, ht⟩ := rspVerifierTagMessage_polytime hS
  obtain ⟨score, hScore, hs⟩ := rspVerifierCounterChecks_polytime hS
  obtain ⟨dispatch, hDispatch, hD⟩ := rspNextCase_program
  obtain ⟨select, hSelect, hSel⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose headerField hHeaderField hH using (fun j : Fin 7 => tupField_polytime j)
  choose part hPart hP using (fun j : Fin 2 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  have hFrame : PolyTimeComputable frame := TicketWordAssembly.affineField_polytime ..
  let divis := StringTransducers.rewriteBits [] (unary 2) (fun b => [b])
  have hDivis : PolyTimeComputable divis := StringTransducers.rewriteBits_polytime ..
  let current := round ∘ field 4
  have hCurrent : PolyTimeComputable current := hRound.comp (hField 4)
  let half := div ∘ divis ∘ frame ∘ current
  have hHalf : PolyTimeComputable half := hDiv.comp (hDivis.comp (hFrame.comp hCurrent))
  let param (j : Fin 7) := headerField j ∘ field 0
  have hParam (j : Fin 7) : PolyTimeComputable (param j) := (hHeaderField j).comp (hField 0)
  let quotaInput (w : Str) := tup [param 0 w, param 1 w, param 2 w]
  have hQuotaInput : PolyTimeComputable quotaInput := by
    apply tuple_polytime [param 0, param 1, param 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals apply hParam
  let total := quota ∘ quotaInput
  let row (w : Str) := tup [field 0 w, half w]
  have hRow : PolyTimeComputable row := (hField 0).tup2 hHalf
  let request (w : Str) := tup [row w, field 2 w]
  let messages := packet ∘ request
  have hMessages : PolyTimeComputable messages := hPacket.comp (hRow.tup2 (hField 2))
  let first := part 1 ∘ part 0 ∘ messages
  let second := part 1 ∘ messages
  let askTag := tag ∘ (fun w => tup [field 1 w, row w])
  have hFirst : PolyTimeComputable first := (hPart 1).comp ((hPart 0).comp hMessages)
  have hSecond : PolyTimeComputable second := (hPart 1).comp hMessages
  have hAskTag : PolyTimeComputable askTag := hTag.comp ((hField 1).tup2 hRow)
  let scoreHeader (w : Str) := tup [field 0 w, field 2 w, field 3 w, field 4 w]
  have hScoreHeader : PolyTimeComputable scoreHeader := by
    apply tuple_polytime [field 0, field 2, field 3, field 4]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals apply hField
  let passed := score ∘ (fun w => tup [scoreHeader w, half w])
  have hPassed : PolyTimeComputable passed := hScore.comp (hScoreHeader.tup2 hHalf)
  let selection := dispatch ∘ (fun w => tup [total w, current w, passed w])
  have hSelection : PolyTimeComputable selection := by
    apply hDispatch.comp
    apply tuple_polytime [total, current, passed]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hQuota.comp hQuotaInput
    · exact hCurrent
    · exact hPassed
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let options (w : Str) := tup [first w, second w, askTag w, empty w]
  have hOptions : PolyTimeComputable options := by
    apply tuple_polytime [first, second, askTag, empty]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hFirst
    · exact hSecond
    · exact hAskTag
    · exact hEmpty
  refine ⟨fun w => select (frame (selection w) ++ options w), hSelect.comp ((hFrame.comp hSelection).append hOptions), ?_⟩
  intro V input tr C₀ d κ L bits r modes tape code hC hd hdK
  let K := modes.length
  let h := rspReplayHeader C₀ K d κ L bits tape
  let view := V.view input tape tr
  let w := rspVerifierRuntimeInput C₀ d κ L bits r modes tape code view
  let a : Fin 5 → Str := ![h, unary r, rspModeWord modes, code, view]
  let n := tr.length / 2
  let N := rspAttemptCount C₀ K d
  let raw := tr.map fun p => p.2.take (V.msgBound input)
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) n
  let coin := rspAttemptCoinsAt S κ L bits n tape
  let sk := (S.gen κ L (List.ofFn coin.keygen)).1
  let msg := rspAttemptFirstPacket A coin
  let prep := A.secondMessage
  let opt : Fin 4 → Str := ![msg, prep, rspVerifierTagMessage r log, []]
  let j := rspNextCase N tr.length (rspAttemptChecks C₀ d K log).toNat
  have hGet (k : Fin 5) : field k w = a k := hF k a
  have hRaw : raw.length = tr.length := by simp [raw]
  have hNatFrame (k : ℕ) : frame (unary k) = encNat k := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hCur : current w = unary tr.length := by
    change round (field 4 w) = _
    rw [hGet]
    exact hr V input tape tr
  have hHlf : half w = unary n := by
    dsimp only [half, Function.comp_apply]
    rw [hCur, hNatFrame]
    have hv : divis (encNat tr.length) = encNat tr.length ++ unary 2 := by simp [divis, StringTransducers.rewriteBits]
    rw [hv]
    exact hdv _ _
  have hRowEq : row w = tup [h, unary n] := by simp only [row, hGet, hHlf]; rfl
  have hParamEq (k : Fin 7) : param k w = (![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape] : Fin 7 → Str) k := by
    dsimp only [param, Function.comp_apply]
    rw [hGet]
    exact hH k ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  have hTotal : total w = unary N := by
    dsimp only [total, Function.comp_apply, quotaInput]
    rw [hParamEq, hParamEq, hParamEq]
    exact hN ![C₀,K,d]
  have hMessagesEq : messages w = tup [tup [sk,msg], prep] := by
    dsimp only [messages, Function.comp_apply, request]
    rw [hRowEq, hGet]
    exact hp C₀ d κ L bits n modes tape hC hd hdK
  have hFirstEq : first w = msg := by
    dsimp only [first, Function.comp_apply]
    rw [hMessagesEq, show part 0 (tup [tup [sk,msg],prep]) = tup [sk,msg] from hP 0 ![tup [sk,msg],prep]]
    exact hP 1 ![sk,msg]
  have hSecondEq : second w = prep := by
    dsimp only [second, Function.comp_apply]
    rw [hMessagesEq]
    exact hP 1 ![tup [sk,msg],prep]
  have hTagEq : askTag w = rspVerifierTagMessage r log := by
    dsimp only [askTag, Function.comp_apply]
    rw [hGet, hRowEq]
    have ht' := ht C₀ d κ L bits r modes (sourceFirstDecoder code) tape raw hC hd hdK
    rw [hRaw] at ht'
    exact ht'
  have hPassedEq : passed w = unary (rspAttemptChecks C₀ d K log).toNat := by
    dsimp only [passed, Function.comp_apply, scoreHeader]
    simp only [hGet, hHlf]
    exact hs V input tr C₀ d κ L bits modes tape code hC hd hdK
  have hChoice : selection w = unary j.val := by
    dsimp only [selection, Function.comp_apply]
    rw [hTotal, hCur, hPassedEq]
    exact hD ![N,tr.length,(rspAttemptChecks C₀ d K log).toNat]
  have hOptionEq : options w = tup (List.ofFn opt) := by
    have hz : List.flatMap (fun _ : Bool => ([] : Str)) w = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    have hEmptyValue : empty w = [] := by simp [empty, StringTransducers.rewriteBits, hz]
    simp only [options, hFirstEq, hSecondEq, hTagEq, hEmptyValue]
    rfl
  change select (frame (selection w) ++ options w) = _
  rw [hChoice, hNatFrame, hOptionEq]
  let replies := List.ofFn opt
  have hj : j.val < replies.length := by simp [replies]
  have hSplit : replies = replies.take j.val ++ replies[j.val] :: replies.drop (j.val+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hLen : (replies.take j.val).length = j.val := by simp [Nat.min_eq_left hj.le]
  have hOut : replies[j.val] = opt j := by
    change (List.ofFn opt)[j.val] = opt j
    rw [List.getElem_ofFn]
  have hf := hSel (replies.take j.val) (opt j) (tup (replies.drop (j.val+1)))
  rw [hLen] at hf
  have hSelectEq : select (encNat j.val ++ tup replies) = opt j := by
    conv_lhs => rw [hSplit]
    rw [hOut]
    simpa only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc] using hf
  rw [hSelectEq, rspVerifierNext_select S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw]
  simp only [hRaw]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPGrid


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Count the natural side lengths whose square is still too small. -/
def rspGridSide (demand : ℕ) : ℕ :=
  ((List.range demand).filter fun r => decide (r*r < demand)).length

private theorem cvqcPrivate21_range_filter_initial (n k : ℕ) :
    (List.range n).filter (fun j => decide (j < k)) = List.range (min n k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · rw [min_eq_left h.le, min_eq_left h, List.range_succ]
      simp [h]
    · have hb := Nat.le_of_not_gt h
      rw [min_eq_right hb, min_eq_right (hb.trans (Nat.le_succ _))]
      simp [h]

/-- This is the least natural side whose square can hold the required
vertices, including an empty demand. -/
theorem rspGridSide_least (demand : ℕ) :
    demand ≤ rspGridSide demand * rspGridSide demand ∧
      ∀ r < rspGridSide demand, r*r < demand := by
  have hSelf : demand ≤ demand*demand := by
    by_cases h : demand = 0
    · simp [h]
    · have h' : 1 ≤ demand := Nat.pos_of_ne_zero h
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right demand h'
  let existsSide : ∃ r : ℕ, demand ≤ r*r := ⟨demand,hSelf⟩
  let side := Nat.find existsSide
  have hBound : demand ≤ side*side := Nat.find_spec existsSide
  have hSide : side ≤ demand := Nat.find_min' existsSide hSelf
  have hInit (j : ℕ) : j*j < demand ↔ j < side := by
    constructor
    · intro hj
      by_contra h
      have hle : side ≤ j := Nat.le_of_not_gt h
      exact (not_lt_of_ge (hBound.trans (Nat.mul_le_mul hle hle))) hj
    · intro hj
      exact Nat.lt_of_not_ge (Nat.find_min existsSide hj)
  have he : rspGridSide demand = side := by
    unfold rspGridSide
    have hPred : (fun r : ℕ => decide (r*r < demand)) = fun r => decide (r < side) := by
      funext r
      simp only [hInit]
    rw [hPred, cvqcPrivate21_range_filter_initial, min_eq_right hSide, List.length_range]
  rw [he]
  exact ⟨hBound, fun j hj => (hInit j).2 hj⟩

theorem rspGridSide_program : HasProgram (fun a : Fin 1 → ℕ => rspGridSide (a 0)) := by
  have hRow : HasProgram (fun a : Fin 2 → ℕ => if a 1*a 1 < a 0 then 1 else 0) :=
    ifLt (mul (argument 1) (argument 1)) (argument 0) (constant 1) (constant 0)
  obtain ⟨row, hRowProgram, hr⟩ := hRow
  obtain ⟨f, hf, hs⟩ := NativeTemplateStream.indexedTupleRows_polytime hRowProgram (argument (0 : Fin 1))
  refine ⟨f,hf,fun a => ?_⟩
  rw [hs]
  simp only [hr]
  have hFirst (j : ℕ) : (Fin.snoc a j : Fin 2 → ℕ) 0 = a 0 := by simp
  have hLast (j : ℕ) : (Fin.snoc a j : Fin 2 → ℕ) 1 = j := by
    change (Fin.snoc a j : Fin 2 → ℕ) (Fin.last 1) = j
    exact @Fin.snoc_last 1 (fun _ => ℕ) j a
  simp only [hFirst, hLast]
  unfold rspGridSide
  generalize List.range (a 0) = rows
  induction rows with
  | nil => rfl
  | cons j rows ih =>
    rw [List.flatMap_cons, ih]
    by_cases h : j*j < a 0 <;> simp [h, unary, List.replicate_succ]

/-- Use the smallest square grid that supplies all graph vertices and meets
the source preparation-defect threshold. Extra computation cells request Z. -/
def rspPaddedModes (d : ℕ) (modes : List RSPComputationMode) : List RSPComputationMode :=
  let r := rspGridSide (max d modes.length)
  modes ++ List.replicate (r*r-modes.length) .computational

theorem rspPaddedModes_length (d : ℕ) (modes : List RSPComputationMode) :
    (rspPaddedModes d modes).length = rspGridSide (max d modes.length) * rspGridSide (max d modes.length) := by
  have hEnough := (rspGridSide_least (max d modes.length)).1
  have hMode := (le_max_right d modes.length).trans hEnough
  simp only [rspPaddedModes,List.length_append,List.length_replicate]
  omega

theorem rspPaddedModes_defect_le (d : ℕ) (modes : List RSPComputationMode) : d ≤ (rspPaddedModes d modes).length := by
  rw [rspPaddedModes_length]
  exact (le_max_left d modes.length).trans (rspGridSide_least _).1

theorem rspGridSide_pos (d : ℕ) (modes : List RSPComputationMode) (hd : 0 < d) :
    0 < rspGridSide (max d modes.length) := by
  have h := rspPaddedModes_defect_le d modes
  rw [rspPaddedModes_length] at h
  by_contra hp
  have he : rspGridSide (max d modes.length) = 0 := by omega
  simp [he] at h
  omega

/-- Compute the square-grid side and append the original computational-basis
padding from the unpadded public mode word and the defect threshold. -/
theorem rspPaddedModeWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (d : ℕ) (modes : List RSPComputationMode),
      f (tup [unary d,rspModeWord modes]) =
        tup [unary (rspGridSide (max d modes.length)),rspModeWord (rspPaddedModes d modes)] := by
  obtain ⟨demand,hDemand,hd⟩ := add (argument (0 : Fin 2)) (sub (argument 1) (argument 0))
  obtain ⟨grid,hGrid,hg⟩ := rspGridSide_program
  obtain ⟨padding,hPadding,hp⟩ := sub (mul (argument (0 : Fin 2)) (argument 0)) (argument 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let count := (fun w : Str => unary w.length) ∘ field 1
  have hCount : PolyTimeComputable count := unaryLength_polytime.comp (hField 1)
  let threshold := demand ∘ (fun w => tup [field 0 w,count w])
  have hThreshold : PolyTimeComputable threshold := hDemand.comp ((hField 0).tup2 hCount)
  let side := grid ∘ selfDelim ∘ threshold
  have hSide : PolyTimeComputable side := hGrid.comp (StringTransducers.selfDelim_polytime.comp hThreshold)
  let extra := padding ∘ (fun w => tup [side w,count w])
  have hExtra : PolyTimeComputable extra := hPadding.comp (hSide.tup2 hCount)
  let zeroes := StringTransducers.rewriteBits [] [] (fun _ => [false])
  have hZeroes : PolyTimeComputable zeroes := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [side w,field 1 w ++ zeroes (extra w)], hSide.tup2 ((hField 1).append (hZeroes.comp hExtra)), ?_⟩
  intro d modes
  let w := tup [unary d,rspModeWord modes]
  let r := rspGridSide (max d modes.length)
  have h₀ : field 0 w = unary d := hF 0 ![unary d,rspModeWord modes]
  have h₁ : field 1 w = rspModeWord modes := hF 1 ![unary d,rspModeWord modes]
  have hCEq : count w = unary modes.length := by simp [count,h₁,rspModeWord]
  have hThresholdEq : threshold w = unary (max d modes.length) := by
    dsimp only [threshold,Function.comp_apply]
    rw [h₀,hCEq]
    have he := hd ![d,modes.length]
    change demand (tup [unary d,unary modes.length]) = unary (d+(modes.length-d)) at he
    exact he.trans (congrArg unary (by omega))
  have hSideEq : side w = unary r := by
    dsimp only [side,Function.comp_apply]
    rw [hThresholdEq]
    simpa [input, List.ofFn_succ, tup, r] using hg ![max d modes.length]
  have hExtraEq : extra w = unary (r*r-modes.length) := by
    dsimp only [extra,Function.comp_apply]
    rw [hSideEq,hCEq]
    exact hp ![r,modes.length]
  change tup [side w,field 1 w ++ zeroes (extra w)] = _
  rw [hSideEq,h₁,hExtraEq]
  simp [rspPaddedModes,rspModeWord,RSPComputationMode.codeBit,zeroes,StringTransducers.rewriteBits,
    unary,List.flatMap_replicate,r]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPublicSetup


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Settings needed by the literal source and tag phase. The ordered modes
can include private trap choices. The outer verifier keeps those choices
in its view when constructing this internal encoding. -/
structure RSPPublicSetup where
  calibration : ℕ
  defect : ℕ
  security : ℕ
  depth : ℕ
  bits : ℕ
  side : ℕ
  modes : List RSPComputationMode
  evalCode : Str
  messageCap : ℕ

namespace RSPPublicSetup

def Valid (p : RSPPublicSetup) : Prop :=
  1 ≤ p.calibration ∧ 0 < p.defect ∧ p.defect ≤ p.modes.length ∧
    0 < p.side ∧ p.modes.length = p.side * p.side

def numerals (p : RSPPublicSetup) : Fin 6 → ℕ :=
  ![p.calibration,p.modes.length,p.defect,p.security,p.depth,p.bits]

def fields (p : RSPPublicSetup) : Fin 5 → Str :=
  ![input p.numerals,unary p.side,rspModeWord p.modes,p.evalCode,unary p.messageCap]

def encode (p : RSPPublicSetup) : Str := tup (List.ofFn p.fields)

private theorem cvqcPrivate22_numerals_with_tape (p : RSPPublicSetup) (tape : Str) :
    input p.numerals ++ selfDelim tape =
      rspReplayHeader p.calibration p.modes.length p.defect p.security p.depth p.bits tape := by
  simp [input, numerals, rspReplayHeader, List.ofFn_succ, tup, List.append_assoc]

/-- A certified setup generator can use the private verifier view. The
source message program receives the generated setup inside that same view. -/
theorem runtimeInputFromSetup_polytime {setup : Str → Str} (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) (common tape : Str) (tr : List (Str × Str)),
      setup (V.view common tape tr) = p.encode →
      f (V.view common tape tr) =
        rspVerifierRuntimeInput p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
          (V.view common tape tr) := by
  obtain ⟨coins,hCoins,hc⟩ := tupField_polytime (1 : Fin 3)
  choose setupField hPublic hp using (fun j : Fin 5 => tupField_polytime j)
  let field (j : Fin 5) := setupField j ∘ setup
  have hField (j : Fin 5) : PolyTimeComputable (field j) := (hPublic j).comp hSetup
  let header (w : Str) := field 0 w ++ selfDelim (coins w)
  have hHeader : PolyTimeComputable header := (hField 0).append (StringTransducers.selfDelim_polytime.comp hCoins)
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [header w,field 1 w,field 2 w,field 3 w,w],
    tuple_polytime [header,field 1,field 2,field 3,id] ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hHeader
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hId
  · intro V p common tape tr hEncoded
    let w := V.view common tape tr
    let W := tup (tr.flatMap fun p' => [p'.1.take (V.msgBound common), p'.2.take (V.msgBound common)])
    have h₁ : coins w = tape := hc ![common,tape,W]
    have hGetSpec (j : Fin 5) : field j w = p.fields j := by
      change setupField j (setup w) = _
      rw [hEncoded]
      exact hp j p.fields
    have hHeaderSpec : header w = rspReplayHeader p.calibration p.modes.length p.defect p.security p.depth p.bits tape := by
      rw [show header w = field 0 w ++ selfDelim (coins w) from rfl, hGetSpec,h₁]
      exact cvqcPrivate22_numerals_with_tape p tape
    change tup [header w,field 1 w,field 2 w,field 3 w,w] = _
    simp only [hHeaderSpec,hGetSpec]
    rfl

/-- Specialization to an already encoded source setup. -/
theorem runtimeInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) (tape : Str) (tr : List (Str × Str)),
      f (V.view p.encode tape tr) =
        rspVerifierRuntimeInput p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
          (V.view p.encode tape tr) := by
  obtain ⟨setup,hSetup,hs⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨f,hf,hSpec⟩ := runtimeInputFromSetup_polytime hSetup
  refine ⟨f,hf,?_⟩
  intro V p tape tr
  apply hSpec V p p.encode tape tr
  let W := tup (tr.flatMap fun p' => [p'.1.take (V.msgBound p.encode), p'.2.take (V.msgBound p.encode)])
  exact hs ![p.encode,tape,W]

end RSPPublicSetup

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceCompiledCompleteness


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeEvalProgram NativeProgramEncoding
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Public first-round sizes specialize the reusable compiler to the fixed
honest native source circuit. -/
def sourcePublic (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) : PublicSource :=
  ⟨sourceCircuit, packetSize, data, gates, reports, hFit⟩

/-- Both physical reports, for a fixed key and ciphertext, compute the
original Eval CQ test with the exact contextual first decoder. -/
theorem sourcePhysicalPacket_eq {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (M.tm.Γ k)]
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (S : QFHEScheme) (sk ek ct : Str) (t : Trial 9) (h : t.WithinFrame)
    (hPacket : (tup [ek, ct]).length ≤ packetSize)
    (hData : (S.eval ek sourceCircuit.code ct).N ≤ data)
    (hAux : 11 ≤ (S.eval ek sourceCircuit.code ct).N)
    (hGates : (S.eval ek sourceCircuit.code ct).circ.flatten.length ≤ gates)
    (hReports : (S.eval ek sourceCircuit.code ct).outW.length ≤ reports)
    (hRaw : f (compilerInput data gates reports sourceCircuit ek ct) =
      rawEvalProgram data gates reports (S.eval ek sourceCircuit.code ct) hData) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let hK : d.source.k = 11 := rfl
    let packet := tup [ek, ct]
    (∑ a : Qubits (attachedFirst A d questionCap).outW.length,
      ∑ b : Qubits (attachedSecond A d questionCap hK.ge).outW.length,
        if t.acceptsReport (sourceFirstDecoder sourceCircuit.code S sk
          (t.first.fixedCode (Question.frameWidth 9)) packet (List.ofFn a)) (List.ofFn b) then
          bornWeight (project (attachedSecond A d questionCap hK.ge).outW b
            (secondResponseState A d questionCap hK packet a t.second)) else 0) =
      evalTest S (S.eval ek sourceCircuit.code ct) 11 (sourceEPR 11) sk (sourceReferenceEffect t h) := by
  let A := M.toTM2ComputableAux
  let D := sourcePublic packetSize data gates reports hFit
  let d := D.bounds M
  let hK : d.source.k = 11 := rfl
  let packet := tup [ek, ct]
  let E := S.eval ek sourceCircuit.code ct
  let φ := liftRun E.circ (initEval E 11 (sourceEPR 11))
  let decode (a : Str) := S.dec sk (a.take E.outW.length)
  have hRuntime := D.compiler_fits M packet hPacket
  have hCompiled : f (d.headerCode ++ packet) = rawEvalProgram data gates reports E hData := hRaw
  obtain ⟨base, hFirst⟩ := firstStep_eval_factor M d packet hPacket hRuntime.1 hRuntime.2
    E hData hAux hGates hCompiled
  have hSecond := secondQuestion_fits t.second h.2
  let prob (a : Qubits (attachedFirst A d questionCap).outW.length) :=
    ∑ b : Qubits (attachedSecond A d questionCap hK.ge).outW.length,
      if t.acceptsReport (sourceFirstDecoder sourceCircuit.code S sk
        (t.first.fixedCode (Question.frameWidth 9)) packet (List.ofFn a)) (List.ofFn b) then
        bornWeight (project (attachedSecond A d questionCap hK.ge).outW b
          (secondResponseState A d questionCap hK packet a t.second)) else 0
  let test (a : Qubits reports) :=
    expR (paddedProject E hReports a φ) (sourceReferenceEffect t h (decode (List.ofFn a)))
  have hProb (a : Qubits (attachedFirst A d questionCap).outW.length) :
      prob a = test (firstReportEquiv A d questionCap a) := by
    have hCipher : sourceFirstDecoder sourceCircuit.code S sk (t.first.fixedCode (Question.frameWidth 9))
        packet (List.ofFn a) = decode (List.ofFn (firstReportEquiv A d questionCap a)) := by
      rw [sourceFirstDecoder, show packet = tup [ek, ct] from rfl, decodeFirstReply_tup, firstReportEquiv_list]
      rfl
    unfold prob test
    rw [hCipher]
    exact secondResponse_effect A d questionCap hK packet E hData hReports base φ hFirst a t.second
      hSecond.1 hSecond.2 (t.acceptsReport (decode (List.ofFn (firstReportEquiv A d questionCap a))))
  change ∑ a, prob a = _
  simp_rw [hProb]
  rw [(firstReportEquiv A d questionCap).sum_comp test]
  exact padded_evalTest S E hReports (sourceEPR 11) sk (sourceReferenceEffect t h)

theorem sourceEvalTest_undersized (S : QFHEScheme) (E : EvalCircuit) (sk : Str)
    (M : Str → Matrix (Qubits 11) (Qubits 11) ℂ) (h : E.N < 11) :
    evalTest S E 11 (sourceEPR 11) sk M = 0 := by
  have hz : initEval E 11 (sourceEPR 11) = 0 := by
    funext p
    exact dif_neg (Nat.not_le_of_lt h)
  unfold evalTest
  rw [hz]
  have hRun : liftRun E.circ (0 : JVec E.N 11) = 0 := by
    funext p
    exact congrFun (Steane.runLayered_zero E.circ) p.1
  simp [hRun, expR, jproject]


/-- The chosen register sizes cover every generated source packet and its
evaluation on the shared frame. -/
def SourcePacketsFit (S : QFHEScheme) (κ L packetSize data gates reports : ℕ) : Prop :=
  ∀ (x : Str), x.length = Question.frameWidth 9 →
    ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)),
      let key := S.gen κ L (List.ofFn g)
      let ct := S.enc κ key.1 x (List.ofFn e)
      let E := S.eval key.2 sourceCircuit.code ct
      (tup [key.2, ct]).length ≤ packetSize ∧ E.N ≤ data ∧
        E.circ.flatten.length ≤ gates ∧ E.outW.length ≤ reports

variable {S : QFHEScheme} {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The compiler may send the fixed empty program on an undersized evaluation.
The exact compilation specification is needed only on branches wide enough
to receive the source state. -/
def SourceCompilerCorrect (S : QFHEScheme) (f : Str → Str) : Prop :=
  ∀ (data gates reports : ℕ) (ek ct : Str),
    ((S.eval ek sourceCircuit.code ct).N ≥ 11) →
    (hData : (S.eval ek sourceCircuit.code ct).N ≤ data) →
    (S.eval ek sourceCircuit.code ct).circ.flatten.length ≤ gates →
    (S.eval ek sourceCircuit.code ct).outW.length ≤ reports →
    f (compilerInput data gates reports sourceCircuit ek ct) =
      rawEvalProgram data gates reports (S.eval ek sourceCircuit.code ct) hData

theorem sourceTrial_realTest_le (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (t : Trial 9) (h : t.WithinFrame) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let x := t.first.fixedCode (Question.frameWidth 9)
    S.realTest κ L sourceCircuit x (sourceEPR sourceCircuit.k) (sourceReferenceEffect t h) ≤
      (t.questionSet (Question.frameWidth 9) (sourceFirstDecoder sourceCircuit.code)).testScore S κ L
        (attachedFirst A d questionCap) (attachedSecond A d questionCap (by change 11 ≤ 11; exact le_rfl))
        (zeroState (scheduleWidth A d questionCap)) := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let hK : d.source.k = 11 := rfl
  let x := t.first.fixedCode (Question.frameWidth 9)
  let decode := sourceFirstDecoder sourceCircuit.code
  let first := attachedFirst A d questionCap
  let second := attachedSecond A d questionCap hK.ge
  change S.realTest κ L sourceCircuit x (sourceEPR sourceCircuit.k) (sourceReferenceEffect t h) ≤
    (t.questionSet (Question.frameWidth 9) decode).testScore S κ L first second (zeroState _)
  rw [fixedTrial_score_expand t S κ L _ first second _ decode]
  unfold QFHEScheme.realTest fixedTrialBranchScore
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro g _
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro e _
  let key := S.gen κ L (List.ofFn g)
  let ct := S.enc κ key.1 x (List.ofFn e)
  let E := S.eval key.2 sourceCircuit.code ct
  let msg := tup [key.2, ct]
  have hLen : x.length = Question.frameWidth 9 :=
    t.first.fixedCode_length _ (t.first.code_fits_of_jointSize h.1)
  obtain ⟨hP, hData, hG, hR⟩ := hPackets x hLen g e
  change evalTest S E 11 (sourceEPR 11) key.1 (sourceReferenceEffect t h) ≤
    ∑ a : Qubits first.outW.length, ∑ b : Qubits second.outW.length,
      if t.acceptsReport (decode S key.1 x msg (List.ofFn a)) (List.ofFn b) then
        bornWeight (project second.outW b (secondResponseState A d questionCap hK msg a t.second)) else 0
  by_cases hN : 11 ≤ E.N
  · have hRaw := hCompiler data gates reports key.2 ct hN hData hG hR
    exact (sourcePhysicalPacket_eq M packetSize data gates reports hFit S key.1 key.2 ct t h
      hP hData hN hG hR hRaw).symm.le
  · rw [sourceEvalTest_undersized S E key.1 (sourceReferenceEffect t h) (Nat.lt_of_not_ge hN)]
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl

/-- The actual bounded-bit Clifford test achieves the exact source
completeness value up to QFHE correctness and the fair-bit sampler error. -/
theorem honestSampledCliffordScore_ge (κ L bits packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
      sampledCliffordScore S κ L (bits + 120) (attachedFirst A d questionCap)
        (attachedSecond A d questionCap (by change 11 ≤ 11; exact le_rfl)) (zeroState (scheduleWidth A d questionCap))
        (sourceFirstDecoder sourceCircuit.code) := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let ψ := zeroState (scheduleWidth A d questionCap)
  let decode := sourceFirstDecoder sourceCircuit.code
  let first := attachedFirst A d questionCap
  let second := attachedSecond A d questionCap (by change 11 ≤ 11; exact le_rfl)
  have hReal := (abs_le.mp (realSourceScore_mean_close S κ L σ ε hCorrect hDepth hSize)).1
  have hBound :
      (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins,
        S.realTest κ L sourceCircuit ((sourceTrial c).first.fixedCode (Question.frameWidth 9))
          (sourceEPR sourceCircuit.k) (sourceReferenceEffect (sourceTrial c) (cliffordTrial_withinFrame c))) ≤
      idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode := by
    unfold idealCliffordScore
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Finset.sum_le_sum fun c _ => sourceTrial_realTest_le M κ L packetSize data gates reports hFit
      hPackets hCompiler (sourceTrial c) (cliffordTrial_withinFrame c)
  change (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins,
    S.realTest κ L sourceCircuit ((sourceTrial c).first.fixedCode (Question.frameWidth 9))
      (sourceEPR 11) (sourceReferenceEffect (sourceTrial c) (cliffordTrial_withinFrame c))) ≤ _ at hBound
  have hSampler := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first second ψ decode)).1
  rw [show bornWeight ψ = 1 from bornWeight_zeroState _, mul_one] at hSampler
  change (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
    sampledCliffordScore S κ L (bits + 120) first second ψ decode
  linarith

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPSetupCompiler


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Set up the source phase from the prescribed graph-vertex modes. The
extra square-grid vertices are the paper's unused computational preparations. -/
def rspSetupFromModes (C₀ d κ depth bits cap : ℕ) (modes : List RSPComputationMode) (evalCode : Str) : RSPPublicSetup where
  calibration := C₀
  defect := d
  security := κ
  depth := depth
  bits := bits
  side := rspGridSide (max d modes.length)
  modes := rspPaddedModes d modes
  evalCode := evalCode
  messageCap := cap

theorem rspSetupFromModes_valid (C₀ d κ depth bits cap : ℕ) (mode : List RSPComputationMode) (evalCode : Str)
    (hC : 1 ≤ C₀) (hd : 0 < d) : (rspSetupFromModes C₀ d κ depth bits cap mode evalCode).Valid :=
  ⟨hC, hd, rspPaddedModes_defect_le d mode, rspGridSide_pos d mode hd, rspPaddedModes_length d mode⟩

/-- Assemble the source verifier's internal setup encoding in polynomial
time, including the effective lattice side and padded mode list. -/
theorem rspSetupFromModes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (modes : List RSPComputationMode) (code : Str),
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,rspModeWord modes,code]) =
        (rspSetupFromModes C₀ d κ depth bits cap modes code).encode := by
  obtain ⟨grid,hGrid,hg⟩ := rspPaddedModeWord_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose read hRead hr using (fun j : Fin 2 => tupField_polytime j)
  let padding := grid ∘ (fun w => tup [field 1 w,field 6 w])
  have hPadding : PolyTimeComputable padding := hGrid.comp ((hField 1).tup2 (hField 6))
  let side := read 0 ∘ padding
  let modes := read 1 ∘ padding
  have hSide : PolyTimeComputable side := (hRead 0).comp hPadding
  have hModes : PolyTimeComputable modes := (hRead 1).comp hPadding
  let count := (fun w : Str => unary w.length) ∘ modes
  have hCount : PolyTimeComputable count := unaryLength_polytime.comp hModes
  let numerals (w : Str) := tup [field 0 w,count w,field 1 w,field 2 w,field 3 w,field 4 w]
  have hNums : PolyTimeComputable numerals := by
    apply tuple_polytime [field 0,count,field 1,field 2,field 3,field 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hCount
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
  refine ⟨fun w => tup [numerals w,side w,modes w,field 7 w,field 5 w],
    tuple_polytime [numerals,side,modes,field 7,field 5] ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hNums
    · exact hSide
    · exact hModes
    · exact hField 7
    · exact hField 5
  · intro C₀ d κ depth bits cap original code
    let p := rspSetupFromModes C₀ d κ depth bits cap original code
    let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,rspModeWord original,code]
    let w := tup (List.ofFn a)
    have hGet (j : Fin 8) : field j w = a j := hF j a
    have hPad : padding w = tup [unary p.side,rspModeWord p.modes] := by
      dsimp only [padding,Function.comp_apply]
      rw [hGet,hGet]
      exact hg d original
    have hSide' : side w = unary p.side := by
      change read 0 (padding w) = _
      rw [hPad]
      exact hr 0 ![unary p.side,rspModeWord p.modes]
    have hModes' : modes w = rspModeWord p.modes := by
      change read 1 (padding w) = _
      rw [hPad]
      exact hr 1 ![unary p.side,rspModeWord p.modes]
    have hCount' : count w = unary p.modes.length := by
      change unary (modes w).length = _
      rw [hModes']
      simp [rspModeWord]
    change tup [numerals w,side w,modes w,field 7 w,field 5 w] = _
    simp only [numerals,hGet,hSide',hModes',hCount']
    rfl

end QSampVerif.HNTest

end


