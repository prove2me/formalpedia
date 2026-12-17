-- Prove2me | Definitions.hex_4f.hex_54.Def_CVQC_StatePreparation_3ccdb01c50
-- name    : CVQC_StatePreparation_3ccdb01c50
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:35:42.563069+00:00
-- url     : https://prove2.me/theorems/4f54fc00-a491-52f1-a18d-2d43596bedd7
-- title:
--   RSP Honest Local Law
-- statement:
--   - **RSP Honest Local Law.** Win probability of one honest source test conditioned on the selected test seed and the exact key generation and encryption coins.
--   - **RSP Honest Counter Average.** With a uniformly random coin block, the physical three-way event uses the verifier's exact dyadic keep probability and the actual sampled score.
--   - **RSP Native Counter Template.** The private verifier view is generated directly from the original tape and the capped raw report wires. Outgoing transcript fields may be empty, since the counter program recomputes each public request from the tape.
--   - **RSP Native Counter Flag.** A physical output bit computes membership in any fixed literal source counter event, directly from the raw report wires and private tape.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPHonestLocalLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestLocalLaw.lean), [Lem_QSampVerif_RSPHonestCounterAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestCounterAverage.lean), [Lem_QSampVerif_RSPNativeCounterTemplate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeCounterTemplate.lean), [Lem_QSampVerif_RSPNativeCounterFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeCounterFlag.lean), [Lem_QSampVerif_RSPClassicalVerifier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPClassicalVerifier.lean), [Lem_QSampVerif_RSPNativeMarkedCounter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedCounter.lean), [Lem_QSampVerif_RSPFixedKeepWindows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFixedKeepWindows.lean), [Lem_QSampVerif_RSPHonestScheduleSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestScheduleSerialization.lean), [Lem_QSampVerif_RSPBasisSampling](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPBasisSampling.lean), [Lem_QSampVerif_RSPNativeMessageProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMessageProgram.lean), [Lem_QSampVerif_RSPFixedWindowTags](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFixedWindowTags.lean), [Lem_QSampVerif_RSPTagLiteralAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagLiteralAverage.lean), [Lem_QSampVerif_RSPPreparedLabelSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPreparedLabelSupport.lean), [Lem_QSampVerif_RSPAttemptCoinPacking](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAttemptCoinPacking.lean), [Lem_QSampVerif_RSPPreparedSourceAdvice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPreparedSourceAdvice.lean), [Lem_QSampVerif_RSPTagEdgeCount](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagEdgeCount.lean), [Lem_QSampVerif_RSPTagCheckedPorts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagCheckedPorts.lean), [Lem_QSampVerif_RSPCheckedTagAssignments](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCheckedTagAssignments.lean), [Lem_QSampVerif_RSPTagCheckedBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagCheckedBank.lean), [Lem_QSampVerif_RSPTagPhysicalHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagPhysicalHistory.lean), [Lem_QSampVerif_RSPLoggedTagChecks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPLoggedTagChecks.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestLocalLaw.lean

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

import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_71.hex_c8.Def_CVQC_StatePreparation_dc967fda0b
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_21.hex_b3.Def_CVQC_Compiler_1b9866a3f8
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_5f.hex_f7.Def_CVQC_ExistingTheory_d25d2fb5c8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestLocalLaw


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

variable {r : ℕ} (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

private def cvqcPrivate1_localWeight (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits) (a : d.AttemptOutcome) : ℝ :=
  bornWeight (response (some (d.localStep 1)) request.secondMessage
    (response (some (d.localStep 0)) (rspAttemptFirstPacket request coins)
      (zeroState d.attempt.n) a.1) a.2)

private theorem cvqcPrivate1_localWeight_normalized (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits) :
    (∑ a : d.AttemptOutcome, cvqcPrivate1_localWeight d request coins a) = 1 := by
  have hRun (c : Layered d.attempt.n) (ψ : QState d.attempt.n) :
      bornWeight (runLayered c ψ) = bornWeight ψ := runLayered_preserves_born_weight c ψ
  simp only [cvqcPrivate1_localWeight, Fintype.sum_prod_type, response, bornWeight_sum_project,
    hRun, bornWeight_loadX, bornWeight_zeroState]

private def cvqcPrivate1_testRequest (test : Qubits (bits + 120)) : RSPAttemptRequest :=
  .test (sourceTrial (sampleSourceCoins (bits + 120) test))

private def cvqcPrivate1_testWin (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits) (a : d.AttemptOutcome) : Bool :=
  let trial := sourceTrial (sampleSourceCoins (bits + 120) coins.test)
  trial.acceptsReport (rspAttemptDecode decode (.test trial) coins (List.ofFn a.1)) (List.ofFn a.2)

/-- Win probability of one honest source test conditioned on the selected
test seed and the exact key generation and encryption coins. -/
def rspLocalTestScore (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits) : ℝ :=
  ∑ a : d.AttemptOutcome, if cvqcPrivate1_testWin d decode coins a then cvqcPrivate1_localWeight d (cvqcPrivate1_testRequest coins.test) coins a else 0

theorem rspLocalTestScore_bounds (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits) :
    rspLocalTestScore d decode coins ∈ Set.Icc 0 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro a _
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rfl
  · rw [← cvqcPrivate1_localWeight_normalized d (cvqcPrivate1_testRequest coins.test) coins]
    apply Finset.sum_le_sum
    intro a _
    split
    · rfl
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rspLocalTestScore_depends (decode : RSPFirstDecoder) (coins other : RSPAttemptCoins S κ L bits)
    (hTest : coins.test = other.test) (hKey : coins.keygen = other.keygen) (hEnc : coins.encrypt = other.encrypt) :
    rspLocalTestScore d decode coins = rspLocalTestScore d decode other := by
  simp only [rspLocalTestScore, cvqcPrivate1_testWin, cvqcPrivate1_localWeight, cvqcPrivate1_testRequest, rspAttemptDecode, rspAttemptFirstPacket, hTest, hKey, hEnc]
  rfl

/-- The physical counter law conditioned on the exact coins of this attempt. -/
def localCounterMass (C₀ K depth : ℕ) (decode : RSPFirstDecoder)
    (coins : RSPAttemptCoins S κ L bits) (b : Fin 3) : ℝ :=
  rspIdealTrialMass (if rspChoosePreparation C₀ K depth coins.keep then 1 else 0) (rspLocalTestScore d decode coins) b

theorem observedLocalMass_eq (C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (tape : Str) (i : Fin d.attempts) (b : Fin 3) :
    let messages := rspIndexedMessage S κ L bits C₀ depth modes tape
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    (∑ a : d.AttemptOutcome, if observedClass d C₀ depth modes decode coins i a = b then
        bornWeight (d.attemptState messages (fun _ => a) i (zeroState d.attempt.n)) else 0) =
      localCounterMass d C₀ modes.length depth decode (coins i.val) b := by
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let request := rspIndexedRequest C₀ depth modes coins i.val
  let keep := rspChoosePreparation C₀ modes.length depth (coins i.val).keep
  have hEven : rspIndexedMessage S κ L bits C₀ depth modes tape (2 * i.val) =
      rspAttemptFirstPacket request (coins i.val) := by
    have hMod : (2 * i.val) % 2 = 0 := by omega
    have hDiv : (2 * i.val) / 2 = i.val := by omega
    simp only [rspIndexedMessage, hMod, hDiv, if_true, coins, request]
  have hOdd : rspIndexedMessage S κ L bits C₀ depth modes tape (2 * i.val + 1) = request.secondMessage := by
    have hMod : (2 * i.val + 1) % 2 = 1 := by omega
    have hDiv : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [rspIndexedMessage, hMod, hDiv, one_ne_zero, if_false, coins, request]
  change (∑ a : d.AttemptOutcome, if observedClass d C₀ depth modes decode coins i a = b then
    bornWeight (d.attemptState _ (fun _ => a) i (zeroState d.attempt.n)) else 0) =
      localCounterMass d C₀ modes.length depth decode (coins i.val) b
  have hWeight (a : d.AttemptOutcome) :
      bornWeight (d.attemptState (rspIndexedMessage S κ L bits C₀ depth modes tape)
        (fun _ => a) i (zeroState d.attempt.n)) = cvqcPrivate1_localWeight d request (coins i.val) a := by
    unfold HonestRSPSchedule.attemptState cvqcPrivate1_localWeight
    rw [hEven, hOdd]
  simp only [hWeight]
  cases h : keep
  · have hChoice : rspIndexedChoice C₀ modes.length depth coins i.val = false := h
    have hTest : request = cvqcPrivate1_testRequest (coins i.val).test := by
      simp only [request, rspIndexedRequest, rspAttemptRequestAtCount, show
        rspChoosePreparation C₀ modes.length depth (coins i.val).keep = false from h, Bool.false_eq_true, if_false, cvqcPrivate1_testRequest]
    have hClass (a : d.AttemptOutcome) : observedClass d C₀ depth modes decode coins i a =
        if cvqcPrivate1_testWin d decode (coins i.val) a then 2 else 1 := by
      unfold observedClass rspOutcomeClass rspIndexedWin
      rw [hChoice, show rspIndexedRequest C₀ depth modes coins i.val = cvqcPrivate1_testRequest (coins i.val).test from hTest]
      rfl
    simp only [hClass, hTest, localCounterMass, show
      rspChoosePreparation C₀ modes.length depth (coins i.val).keep = false from h, Bool.false_eq_true, if_false]
    fin_cases b
    · have h0 (a : d.AttemptOutcome) : (if cvqcPrivate1_testWin d decode (coins i.val) a then (2 : Fin 3) else 1) ≠ 0 := by
        split <;> decide
      simp [h0, rspIdealTrialMass]
    · have h1 (a : d.AttemptOutcome) :
          (if (if cvqcPrivate1_testWin d decode (coins i.val) a then (2 : Fin 3) else 1) = 1
            then cvqcPrivate1_localWeight d (cvqcPrivate1_testRequest (coins i.val).test) (coins i.val) a else 0) =
          cvqcPrivate1_localWeight d (cvqcPrivate1_testRequest (coins i.val).test) (coins i.val) a -
            (if cvqcPrivate1_testWin d decode (coins i.val) a then cvqcPrivate1_localWeight d (cvqcPrivate1_testRequest (coins i.val).test) (coins i.val) a else 0) := by
        cases cvqcPrivate1_testWin d decode (coins i.val) a <;> simp
      change (∑ a, if (if cvqcPrivate1_testWin d decode (coins i.val) a then (2 : Fin 3) else 1) = 1
        then cvqcPrivate1_localWeight d (cvqcPrivate1_testRequest (coins i.val).test) (coins i.val) a else 0) =
          (1 - 0) * (1 - rspLocalTestScore d decode (coins i.val))
      simp only [h1, Finset.sum_sub_distrib, cvqcPrivate1_localWeight_normalized, sub_zero, one_mul]
      rfl
    · have h2 (a : d.AttemptOutcome) :
          ((if cvqcPrivate1_testWin d decode (coins i.val) a then (2 : Fin 3) else 1) = 2) ↔
            cvqcPrivate1_testWin d decode (coins i.val) a = true := by
        cases cvqcPrivate1_testWin d decode (coins i.val) a <;> simp
      change (∑ a, if (if cvqcPrivate1_testWin d decode (coins i.val) a then (2 : Fin 3) else 1) = 2
        then cvqcPrivate1_localWeight d (cvqcPrivate1_testRequest (coins i.val).test) (coins i.val) a else 0) =
          (1 - 0) * rspLocalTestScore d decode (coins i.val)
      simp only [h2, sub_zero, one_mul]
      rfl
  · have hChoice : rspIndexedChoice C₀ modes.length depth coins i.val = true := h
    simp only [observedClass, rspOutcomeClass, hChoice, if_true, localCounterMass,
      show rspChoosePreparation C₀ modes.length depth (coins i.val).keep = true from h]
    fin_cases b <;> simp [rspIdealTrialMass, cvqcPrivate1_localWeight_normalized]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestCounterAverage


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} (d : HonestRSPSchedule r)

private def cvqcPrivate2_testCoins (S : QFHEScheme) (κ L bits : ℕ) (test : Qubits (bits + 120))
    (keygen : Qubits (S.genCoins κ L)) (encrypt : Qubits (S.encCoins κ (Question.frameWidth 9))) :
    RSPAttemptCoins S κ L bits :=
  ⟨fun _ => false, test, fun _ => false, fun _ => false, keygen, encrypt⟩

private theorem cvqcPrivate2_testScore_average (S : QFHEScheme) (κ L bits : ℕ) (decode : RSPFirstDecoder) :
    (rspFairAverage fun test => rspFairAverage fun keygen => rspFairAverage fun encrypt =>
      rspLocalTestScore d decode (cvqcPrivate2_testCoins S κ L bits test keygen encrypt)) =
      sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode := by
  unfold rspFairAverage sampledCliffordScore
  congr 1
  apply Finset.sum_congr rfl
  intro test _
  let seed := sampleSourceCoins (bits + 120) test
  let trial := sourceTrial seed
  have hWidth : (trial.first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
    trial.first.fixedCode_length _ (trial.first.code_fits_of_jointSize (cliffordTrial_withinFrame seed).1)
  change _ = (trial.questionSet (Question.frameWidth 9) decode).testScore S κ L
    (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n)
  rw [fixedTrial_score_expand trial S κ L _ _ _ _ decode, hWidth]
  simp only [rspLocalTestScore, Fintype.sum_prod_type, fixedTrialBranchScore]
  rfl

private def cvqcPrivate2_keepIndicator (C₀ K depth bits : ℕ) (seed : Qubits bits) : ℝ :=
  if rspChoosePreparation C₀ K depth seed then 1 else 0

private theorem cvqcPrivate2_keepIndicator_average (C₀ K depth bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ K) :
    rspFairAverage (cvqcPrivate2_keepIndicator C₀ K depth bits) = (rspKeepThreshold C₀ K depth bits : ℝ) / (2 : ℝ) ^ bits := by
  unfold rspFairAverage cvqcPrivate2_keepIndicator
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, rspChoosePreparation_count C₀ K depth bits hC₀ hd hdK]
  rw [div_eq_mul_inv, mul_comm]

private theorem cvqcPrivate2_rspFairAverage_mul_left {w : ℕ} (a : ℝ) (f : Qubits w → ℝ) :
    rspFairAverage (fun x => a * f x) = a * rspFairAverage f := by
  simpa only [mul_comm] using rspFairAverage_mul_right f a

/-- With a uniformly random coin block, the physical three-way event uses
the verifier's exact dyadic keep probability and the actual sampled score. -/
theorem localCounterMass_average (S : QFHEScheme) (κ L bits C₀ K depth : ℕ)
    (decode : RSPFirstDecoder) (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ K) (b : Fin 3) :
    rspFairAverage (fun tape : Qubits (rspAttemptCoinWidth S κ L bits) =>
      localCounterMass d C₀ K depth decode (rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape)) b) =
      rspIdealTrialMass ((rspKeepThreshold C₀ K depth bits : ℝ) / (2 : ℝ) ^ bits)
        (sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode) b := by
  let k := cvqcPrivate2_keepIndicator C₀ K depth bits
  let score test keygen encrypt := rspLocalTestScore d decode (cvqcPrivate2_testCoins S κ L bits test keygen encrypt)
  have hk := cvqcPrivate2_keepIndicator_average C₀ K depth bits hC₀ hd hdK
  have hs := cvqcPrivate2_testScore_average d S κ L bits decode
  have hMass (coins : RSPAttemptCoins S κ L bits) :
      localCounterMass d C₀ K depth decode coins b =
        rspIdealTrialMass (k coins.keep) (score coins.test coins.keygen coins.encrypt) b := by
    unfold localCounterMass
    rw [rspLocalTestScore_depends d decode coins (cvqcPrivate2_testCoins S κ L bits coins.test coins.keygen coins.encrypt) rfl rfl rfl]
    rfl
  rw [rspAttemptCoinBlock_average S κ L bits (fun coins => localCounterMass d C₀ K depth decode coins b)]
  simp only [hMass, rspFairAverage_const]
  rw [← hk, ← hs]
  change (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun gen =>
    rspFairAverage fun enc => rspIdealTrialMass (k keep) (score test gen enc) b) =
      rspIdealTrialMass (rspFairAverage k) (rspFairAverage fun test => rspFairAverage fun keygen =>
        rspFairAverage fun encrypt => score test keygen encrypt) b
  fin_cases b
  · simp [rspIdealTrialMass, rspFairAverage_const]
  · change (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun gen =>
      rspFairAverage fun enc => (1 - k keep) * (1 - score test gen enc)) =
        (1 - rspFairAverage k) * (1 - (rspFairAverage fun test => rspFairAverage fun gen =>
          rspFairAverage fun enc => score test gen enc))
    simp only [cvqcPrivate2_rspFairAverage_mul_left, rspFairAverage_mul_right, rspFairAverage_sub, rspFairAverage_const]
  · change (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun gen =>
      rspFairAverage fun enc => (1 - k keep) * score test gen enc) =
        (1 - rspFairAverage k) * (rspFairAverage fun test => rspFairAverage fun gen =>
          rspFairAverage fun enc => score test gen enc)
    simp only [cvqcPrivate2_rspFairAverage_mul_left, rspFairAverage_mul_right, rspFairAverage_sub, rspFairAverage_const]

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The honest source rejection of the actual verifier prefix, averaged over
its full private tape, is the implemented independent counter experiment. -/
theorem HonestRSPSchedule.fairTape_counter_rejection (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) :
    let N := d.attempts
    let delta := rspScoreTolerance C₀ modes.length depth
    let omega := (22 + Real.sqrt 2) / 24
    let u := (rspKeepThreshold C₀ modes.length depth bits : ℝ) / (2 : ℝ) ^ bits
    let score := sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode
    rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (fun log => !(rspAttemptChecks C₀ depth modes.length log))) (d.prover A) (2 * N) (some [true])) =
      ∑ b : Fin N → Fin 3, if delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
          (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ)
        then ∏ i, rspIdealTrialMass u score (b i) else 0 := by
  let N := d.attempts
  let W := rspAttemptCoinWidth S κ L bits
  let delta := rspScoreTolerance C₀ modes.length depth
  let omega := (22 + Real.sqrt 2) / 24
  let reject (b : Fin N → Fin 3) := delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
    (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ)
  let mass (b : Fin 3) (coin : Qubits W) :=
    localCounterMass d C₀ modes.length depth decode (rspAttemptCoinsAt S κ L bits 0 (List.ofFn coin)) b
  let branch (tape : Qubits (N * W)) (b : Fin N → Fin 3) := ∏ i, mass (b i) (rspCoinTapeBlocks N W tape i)
  have hBranch (tape : Qubits (N * W)) :
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (fun log => !(rspAttemptChecks C₀ depth modes.length log))) (d.prover A) (2 * N) (some [true]) =
        ∑ b : Fin N → Fin 3, if reject b then branch tape b else 0 := by
    have hCal := rspCalibrationNumerator_pos C₀ modes.length depth hC₀ hd hdK
    rw [d.fixedTape_counter_rejection A S κ L bits C₀ depth modes decode (List.ofFn tape) hAttempts hCal]
    dsimp only
    apply Finset.sum_congr rfl
    intro b _
    have hProd : (∏ i : Fin N, ∑ a : d.AttemptOutcome,
        if observedClass d C₀ depth modes decode (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn tape)) i a = b i then
          bornWeight (d.attemptState (rspIndexedMessage S κ L bits C₀ depth modes (List.ofFn tape)) (fun _ => a) i
            (zeroState d.attempt.n)) else 0) = branch tape b := by
      apply Finset.prod_congr rfl
      intro i _
      rw [observedLocalMass_eq d C₀ depth modes decode (List.ofFn tape) i (b i)]
      change localCounterMass d C₀ modes.length depth decode (rspAttemptCoinsAt S κ L bits i.val (List.ofFn tape)) (b i) = _
      rw [rspAttemptCoinsAt_block S κ L bits N tape i]
    exact if_congr (by rfl) hProd rfl
  have hSwap : (rspFairAverage fun tape => ∑ b, if reject b then branch tape b else 0) =
      ∑ b, if reject b then rspFairAverage (fun tape => branch tape b) else 0 := by
    unfold rspFairAverage
    calc
      _ = ((2 : ℝ) ^ (N * W))⁻¹ * ∑ b : Fin N → Fin 3,
          ∑ tape : Qubits (N * W), if reject b then branch tape b else 0 :=
        congrArg (fun t : ℝ => ((2 : ℝ) ^ (N * W))⁻¹ * t) Finset.sum_comm
      _ = _ := ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp_all
  dsimp only
  refine (congrArg rspFairAverage (funext hBranch)).trans ?_
  rw [hSwap]
  apply Finset.sum_congr rfl
  intro b _
  have hProd : rspFairAverage (fun tape => branch tape b) = ∏ i, rspFairAverage (mass (b i)) :=
    rspFairAverage_product (fun i => mass (b i))
  refine if_congr (by rfl) (hProd.trans ?_) rfl
  exact Finset.prod_congr rfl fun i _ =>
    localCounterMass_average d S κ L bits C₀ modes.length depth decode hC₀ hd hdK (b i)

/-- The actual honest prefix satisfies both source counter bounds with the
one-sided test-score error and the literal dyadic retention error. -/
theorem HonestRSPSchedule.fairTape_counter_rejection_le (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length)
    (error : ℝ) (hError : 0 ≤ error)
    (hScore : (22 + Real.sqrt 2) / 24 -
      sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode ≤ error) :
    let N := d.attempts
    rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (fun log => !(rspAttemptChecks C₀ depth modes.length log))) (d.prover A) (2 * N) (some [true])) ≤
      Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
        N * (((2 : ℝ) ^ bits)⁻¹ + error) := by
  let ω := (22 + Real.sqrt 2) / 24
  let score := sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode
  have hω : ω ∈ Set.Icc 0 1 := by
    constructor
    · unfold ω
      positivity
    · have hSqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hPositive := Real.sqrt_nonneg (2 : ℝ)
      unfold ω
      by_contra! hGt
      nlinarith
  have hActual : score ∈ Set.Icc 0 1 := by
    let f (coin : Qubits (bits + 120)) :=
      ((sourceTrial (sampleSourceCoins (bits + 120) coin)).questionSet (Question.frameWidth 9) decode).testScore S κ L
        (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n)
    have h (coin : Qubits (bits + 120)) : f coin ∈ Set.Icc 0 1 := by
      have hBounds := ((sourceTrial (sampleSourceCoins (bits + 120) coin)).questionSet (Question.frameWidth 9) decode).testScore_bounds
        S κ L (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n)
      exact ⟨hBounds.1, hBounds.2.trans (bornWeight_zeroState _).le⟩
    have hMoved : score = rspFairAverage f := rfl
    rw [hMoved]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (h _).1)
    · have hh : rspFairAverage f ≤ rspFairAverage (fun _ : Qubits (bits + 120) => 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => (h _).2) (by positivity)
      simpa only [rspFairAverage_const] using hh
  have hh := rspRoundedHonestRejection_le C₀ modes.length depth bits hC₀ hd hdK ω score error hω hActual hError hScore
  dsimp only
  rw [d.fairTape_counter_rejection A S κ L bits C₀ depth modes decode hAttempts hC₀ hd hdK]
  let B (N : ℕ) : Prop :=
    (∑ b : Fin N → Fin 3, if rspScoreTolerance C₀ modes.length depth * N <
        (∑ i, rspIdealDeficit ω (b i)) ∨ (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ)
      then ∏ i, rspIdealTrialMass ((rspKeepThreshold C₀ modes.length depth bits : ℝ) / (2 : ℝ) ^ bits) score (b i)
      else 0) ≤
      Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) + N * (((2 : ℝ) ^ bits)⁻¹ + error)
  change B d.attempts
  exact hAttempts.symm ▸ (show B (rspAttemptCount C₀ modes.length depth) from hh)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeCounterTemplate


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open NativeTapeTemplate HonestSourceEval

/-- The private verifier view is generated directly from the original tape
and the capped raw report wires. Outgoing transcript fields may be empty,
since the counter program recomputes each public request from the tape. -/
def rspCounterTemplate {width size : ℕ} (source : Fin size ↪ Fin width)
    (rows : List (List (Fin width))) (clip C₀ d κ L bits n : ℕ)
    (modes : List RSPComputationMode) (code input : Str) : Template width :=
  let tape : Template width := List.ofFn fun j => Sum.inr (source j)
  let header := tuple
    [literal (unary C₀), literal (unary modes.length), literal (unary d),
      literal (unary κ), literal (unary L), literal (unary bits), tape]
  let history := tuple (rows.flatMap fun row => [[], (row.take clip).map Sum.inr])
  let view := tuple [literal input, tape, history]
  tuple [tuple [header, literal (rspModeWord modes), literal code, view], literal (unary n)]

theorem rspCounterTemplate_instantiate {width size : ℕ} (source : Fin size ↪ Fin width)
    (rows : List (List (Fin width))) (clip C₀ d κ L bits n : ℕ)
    (modes : List RSPComputationMode) (code input : Str) (x : Qubits width)
    (V : ClassicalVerifier) (hClip : V.msgBound input = clip) :
    instantiate x (rspCounterTemplate source rows clip C₀ d κ L bits n modes code input) =
      rspVerifierCounterInput C₀ d κ L bits n modes (List.ofFn (x ∘ source)) code
        (V.view input (List.ofFn (x ∘ source)) (rows.map fun row => ([], row.map x))) := by
  have hTape : instantiate x (List.ofFn fun j => Sum.inr (source j)) = List.ofFn (x ∘ source) := by
    rw [instantiate, List.map_ofFn]
    rfl
  have hRow (row : List (Fin width)) :
      instantiate x ((row.take clip).map Sum.inr) = (row.map x).take clip := by
    rw [instantiate, List.map_map, List.map_take]
    rfl
  have hFlat : (rows.flatMap fun row => [[], (row.take clip).map Sum.inr]).map (instantiate x) =
      (rows.map fun row => (([] : Str), row.map x)).flatMap fun p => [p.1.take clip, p.2.take clip] := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append,
        List.nil_append, List.take_nil, hRow, ih, show instantiate x ([] : Template width) = [] from rfl]
  simp only [rspCounterTemplate, rspVerifierCounterInput, rspReplayHeader, ClassicalVerifier.view,
    instantiate_tuple, List.map_cons, List.map_nil, instantiate_literal, hTape, hClip, hFlat]

/-- The exact counter machine runs on physical prepared report bits, using
only bounded tape and report words. The counters match the original indexed
private verifier replay. -/
theorem rspCounterTemplate_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width size : ℕ} (source : Fin size ↪ Fin width) (rows : List (List (Fin width)))
        (clip C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode) (code input : Str) (x : Qubits width)
        (V : ClassicalVerifier) (_hClip : V.msgBound input = clip),
        2 * n = rows.length → 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (x ∘ source))
          (rows.map fun row => (row.map x).take clip)
        f (instantiate x (rspCounterTemplate source rows clip C₀ d κ L bits n modes code input)) =
          tup [unary log.retained.length, unary log.tests, unary log.wins] := by
  obtain ⟨f, hf, hCounts⟩ := rspVerifierCounters_polytime hS
  refine ⟨f, hf, ?_⟩
  intro width size source rows clip C₀ d κ L bits n modes code input x V hClip hRows hC hd hK
  let tape := List.ofFn (x ∘ source)
  let tr : List (Str × Str) := rows.map fun row => ([], row.map x)
  let raw : List Str := rows.map fun row => (row.map x).take clip
  have hRaw : tr.map (fun p => p.2.take (V.msgBound input)) = raw := by
    simp [tr, raw, hClip, List.map_map, Function.comp_def]
  have hN : raw.length / 2 = n := by
    simp only [raw, List.length_map, ← hRows]
    omega
  have hTr : n ≤ tr.length / 2 := by simp [tr, ← hRows]
  have he := hCounts V input tr C₀ d κ L bits n modes tape code hTr hC hd hK
  dsimp only at he ⊢
  rw [hRaw] at he
  rw [rspCounterTemplate_instantiate source rows clip C₀ d κ L bits n modes code input x V hClip]
  rw [rspVerifierPrefixLog_eq_indexed, hN]
  exact he


/-- The source counter program is insensitive to arbitrary changes of the
retained quantum payload when its template reads disjoint history wires. -/
theorem rspCounterTemplate_payload_free {width size payloadWidth : ℕ} (source : Fin size ↪ Fin width)
    (rows : List (List (Fin width))) (clip C₀ d κ L bits n : ℕ)
    (modes : List RSPComputationMode) (code input : Str) (V : ClassicalVerifier) (hClip : V.msgBound input = clip)
    (payload : Fin payloadWidth ↪ Fin width)
    (hTape : ∀ i j, source i ≠ payload j)
    (hReports : ∀ row ∈ rows, ∀ wire ∈ row, ∀ j, wire ≠ payload j)
    (x : Qubits width) (v : Qubits payloadWidth) :
    instantiate (Steane.replaceBits payload x v) (rspCounterTemplate source rows clip C₀ d κ L bits n modes code input) =
      instantiate x (rspCounterTemplate source rows clip C₀ d κ L bits n modes code input) := by
  let y := Steane.replaceBits payload x v
  have hRawTape : y ∘ source = x ∘ source := by
    funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => hTape i j h.symm)
  have hRows : (rows.map fun row => (([] : Str), row.map y)) =
      (rows.map fun row => (([] : Str), row.map x)) := by
    apply List.map_congr_left
    intro row hRow
    congr 1
    apply List.map_congr_left
    intro wire hWire
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => hReports row hRow wire hWire j h.symm)
  change instantiate y _ = _
  rw [rspCounterTemplate_instantiate source rows clip C₀ d κ L bits n modes code input y V hClip,
    rspCounterTemplate_instantiate source rows clip C₀ d κ L bits n modes code input x V hClip, hRawTape, hRows]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeCounterFlag


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate NativeFixedTranscript HonestSourceEval
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The literal pre-tag log's three verifier counters. -/
def rspCounterWord (kept tested won : ℕ) : Str := tup [unary kept, unary tested, unary won]

theorem rspCounterWord_eq_iff (k t w k' t' w' : ℕ) :
    rspCounterWord k t w = rspCounterWord k' t' w' ↔ k = k' ∧ t = t' ∧ w = w' := by
  constructor
  · intro h
    choose field _ hField using (fun i : Fin 3 => tupField_polytime i)
    let a : Fin 3 → Str := ![unary k, unary t, unary w]
    let b : Fin 3 → Str := ![unary k', unary t', unary w']
    have hTuple : tup (List.ofFn a) = tup (List.ofFn b) := h
    have hLen (i : Fin 3) : (a i).length = (b i).length := by
      have he := congrArg (field i) hTuple
      rw [hField i a, hField i b] at he
      exact congrArg List.length he
    refine ⟨?_, ?_, ?_⟩
    · simpa [a, b, unary] using hLen 0
    · simpa [a, b, unary] using hLen 1
    · simpa [a, b, unary] using hLen 2
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem cvqcPrivate4_paddedBank_eq_iff (cap : ℕ) (a b : Str) (ha : a.length ≤ cap) (hb : b.length ≤ cap) :
    paddedBank cap a = paddedBank cap b ↔ a = b := by
  constructor
  · intro h
    have he := congrArg unpadBank h
    simpa only [unpadBank_paddedBank, List.take_of_length_le ha, List.take_of_length_le hb] using he
  · rintro rfl
    rfl

variable {S : QFHEScheme} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- A physical output bit computes membership in any fixed literal source
counter event, directly from the raw report wires and private tape. -/
theorem rspCounterFlag_probability {m width size : ℕ}
    (cap t clip C₀ d κ L bits n kept tested won : ℕ) (modes : List RSPComputationMode)
    (code input : Str) (tapeWire : Fin size ↪ Fin width) (reports : List (List (Fin width)))
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m)
    (hPattern : F.pattern = List.ofFn fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap (rspCounterWord kept tested won) i))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input).length ≤ t)
    (hCap : (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input).length +
      t * pushMax M.tm.m ≤ cap)
    (hWidth : ∀ a : Qubits width,
      (f (instantiate a (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input))).length ≤ cap)
    (hGoalWidth : (rspCounterWord kept tested won).length ≤ cap)
    (hCounter : ∀ a : Qubits width,
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (a ∘ tapeWire))
        (reports.map fun row => (row.map a).take clip)
      f (instantiate a (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input)) =
        rspCounterWord log.retained.length log.tests log.wins)
    (ψ : QState width) :
    let w := rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input
    let out := runLayered (programFlagCircuit M cap t P F w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x F.target then ‖out x‖ ^ 2 else 0) =
      ∑ a : Qubits width,
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (a ∘ tapeWire))
          (reports.map fun row => (row.map a).take clip)
        if log.retained.length = kept ∧ log.tests = tested ∧ log.wins = won then ‖ψ a‖ ^ 2 else 0 := by
  let w := rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input
  dsimp only
  rw [programFlagCircuit_probability M cap t P F w _ hPattern hZeroOff hFlagsOff hTargetOff
    hZeroSource hFlagsSource hTargetSource hTime hCap ψ]
  apply Finset.sum_congr rfl
  intro a _
  have hPad := cvqcPrivate4_paddedBank_eq_iff cap (f (instantiate a w)) (rspCounterWord kept tested won) (hWidth a) hGoalWidth
  have hWords := hCounter a
  dsimp only at hWords
  apply if_congr (hPad.trans ?_) rfl rfl
  rw [hWords, rspCounterWord_eq_iff]

/-- Conditioning on the physical counter flag retains the exact unnormalized
state of the original quantum payload. No message or report is shown to
the payload as an additional quantum input. -/
theorem rspCounterFlag_effect {m width size payloadWidth : ℕ}
    (cap t clip C₀ d κ L bits n kept tested won : ℕ) (modes : List RSPComputationMode)
    (code input : Str) (tapeWire : Fin size ↪ Fin width) (reports : List (List (Fin width)))
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (payload : Fin payloadWidth ↪ Fin width)
    (V : ClassicalVerifier) (hClip : V.msgBound input = clip)
    (hTape : ∀ i j, tapeWire i ≠ payload j)
    (hReports : ∀ row ∈ reports, ∀ wire ∈ row, ∀ j, wire ≠ payload j)
    (hPattern : F.pattern = List.ofFn fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap (rspCounterWord kept tested won) i))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input).length ≤ t)
    (hCap : (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input).length +
      t * pushMax M.tm.m ≤ cap)
    (hWidth : ∀ a : Qubits width,
      (f (instantiate a (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input))).length ≤ cap)
    (hGoalWidth : (rspCounterWord kept tested won).length ≤ cap)
    (hCounter : ∀ a : Qubits width,
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (a ∘ tapeWire))
        (reports.map fun row => (row.map a).take clip)
      f (instantiate a (rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input)) =
        rspCounterWord log.retained.length log.tests log.wins)
    (ψ : QState width) (effect : Matrix (Qubits payloadWidth) (Qubits payloadWidth) ℂ) :
    let w := rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input
    let out := runLayered (programFlagCircuit M cap t P F w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x F.target then
      star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits width,
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (a ∘ tapeWire))
          (reports.map fun row => (row.map a).take clip)
        if log.retained.length = kept ∧ log.tests = tested ∧ log.wins = won then
          star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let w := rspCounterTemplate tapeWire reports clip C₀ d κ L bits n modes code input
  dsimp only
  have hPayload := rspCounterTemplate_payload_free tapeWire reports clip C₀ d κ L bits n modes code input
    V hClip payload hTape hReports
  rw [programFlagCircuit_effect M cap t P F w _ payload hPayload hPattern hZeroOff hFlagsOff hTargetOff
    hZeroSource hFlagsSource hTargetSource hTime hCap ψ effect]
  apply Finset.sum_congr rfl
  intro a _
  have hPad := cvqcPrivate4_paddedBank_eq_iff cap (f (instantiate a w)) (rspCounterWord kept tested won) (hWidth a) hGoalWidth
  have hWords := hCounter a
  dsimp only at hWords
  apply if_congr (hPad.trans ?_) rfl rfl
  rw [hWords, rspCounterWord_eq_iff]


/-- Reading the native prefix's original tape and ordered reports cannot
distinguish two assignments that differ only on the retained prover core. -/
theorem rspCounterTemplate_runtime_payload_free {tape size rounds : ℕ} (P : Prover)
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (source : Fin size ↪ Fin tape) (clip C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode)
    (code input : Str) (V : ClassicalVerifier) (hClip : V.msgBound input = clip) :
    let R := runtimeProver P tape bank
    let data := coherentDataWire R 0 rounds
    let tapeWire := (source.trans (NativePacket.packetWire P.n tape)).trans data
    let payload := (NativePacket.coreWire P.n tape).trans data
    let w := rspCounterTemplate tapeWire (coherentReportWires R 0 rounds) clip C₀ d κ L bits n modes code input
    ∀ x v, instantiate (Steane.replaceBits payload x v) w = instantiate x w := by
  let R := runtimeProver P tape bank
  let data := coherentDataWire R 0 rounds
  let tapeWire := (source.trans (NativePacket.packetWire P.n tape)).trans data
  let payload := (NativePacket.coreWire P.n tape).trans data
  have hTape (i : Fin size) (j : Fin P.n) : tapeWire i ≠ payload j := by
    intro h
    have hEq := congrArg Fin.val (data.injective h)
    change P.n + (source i).val = j.val at hEq
    have hj := j.isLt
    omega
  have hRows (row : List (Fin (coherentWidth R 0 rounds))) (hr : row ∈ coherentReportWires R 0 rounds)
      (wire : Fin (coherentWidth R 0 rounds)) (hw : wire ∈ row) (j : Fin P.n) : wire ≠ payload j :=
    coherentReportWires_offData R 0 rounds row hr wire hw (NativePacket.coreWire P.n tape j)
  exact rspCounterTemplate_payload_free tapeWire (coherentReportWires R 0 rounds) clip C₀ d κ L bits n modes code input
    V hClip payload hTape hRows

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPClassicalVerifier


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- The source and tag phase is a concrete classical PPT verifier on its
encoded setup. Its accepted output is the empty acknowledgment. -/
theorem uniformSourceVerifier {S : QFHEScheme} (hS : S.Efficient) :
    ∃ V : ClassicalVerifier, V.IsPPT ∧
      ∀ (p : RSPPublicSetup) [NeZero p.side], p.Valid →
      V.rounds p.encode = 2*rspAttemptCount p.calibration p.modes.length p.defect+1 ∧
      V.coinLen p.encode = rspAttemptCount p.calibration p.modes.length p.defect *
        rspAttemptCoinWidth S p.security p.depth p.bits ∧
      V.msgBound p.encode = p.messageCap ∧
      ∀ (tape : Str) (tr : List (Str × Str)),
        let raw := tr.map fun x => x.2.take p.messageCap
        V.next (V.view p.encode tape tr) =
          rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) tape raw ∧
        (V.output (V.view p.encode tape tr)).isSome =
          rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) tape raw := by
  obtain ⟨attach, hAttach, ha⟩ := RSPPublicSetup.runtimeInput_polytime
  obtain ⟨next, hNext, hn⟩ := rspVerifierNext_polytime hS
  obtain ⟨check, hCheck, hc⟩ := rspVerifierAccepted_polytime hS
  obtain ⟨getNumbers, hGetNumbers, hg⟩ := tupField_polytime (0 : Fin 5)
  obtain ⟨bound, hBound, hm⟩ := tupField_polytime (4 : Fin 5)
  obtain ⟨coins, hCoins, hCoin⟩ := rspSourceCoinLen_program hS
  let roundFields : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0, fun a => a 1, fun a => a 2]
  have hFields (i : Fin 3) : HasProgram (roundFields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  obtain ⟨round, hRound, hRoundEq⟩ := reindex rspAttemptRounds_program roundFields hFields
  let count := round ∘ getNumbers
  let seedLength := coins ∘ getNumbers
  have hCount : PolyTimeComputable count := hRound.comp hGetNumbers
  have hSeedLength : PolyTimeComputable seedLength := hCoins.comp hGetNumbers
  let approved (w : Str) : Bool := (check (attach w)).foldl (fun _ _ => true) false
  have hApproved : PolyTimeComputable (fun w => [approved w]) :=
    (FiniteStateReadout.polytime (fun (_ : Bool) _ => true) (fun b => [b]) false).comp
      (hCheck.comp hAttach)
  let V : ClassicalVerifier :=
    { rounds := fun x => (count x).length
      coinLen := fun x => (seedLength x).length
      msgBound := fun x => (bound x).length
      next := next ∘ attach
      output := fun v => if approved v then some [] else none }
  refine ⟨V, ?_, ?_⟩
  · have hOpt : (fun v => encOpt (V.output v)) = fun w => [approved w] := by
      funext w
      change encOpt (if approved w then some [] else none) = _
      cases approved w <;> rfl
    refine ⟨hNext.comp hAttach, hOpt ▸ hApproved, unaryLength_polytime.comp hCount,
      unaryLength_polytime.comp hSeedLength, unaryLength_polytime.comp hBound, ?_⟩
    obtain ⟨rp, hr⟩ := hCount.output_length_polynomial
    obtain ⟨cp, hp⟩ := hSeedLength.output_length_polynomial
    obtain ⟨mp, hmp⟩ := hBound.output_length_polynomial
    refine ⟨rp+cp+mp, fun w => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add (Nat.add_le_add (hr w) (hp w)) (hmp w)
  · intro p hSide hp
    obtain ⟨hC, hd, hdK, _, hGrid⟩ := hp
    have hGet : getNumbers p.encode = input p.numerals := hg p.fields
    have hRound' : V.rounds p.encode = 2*rspAttemptCount p.calibration p.modes.length p.defect+1 := by
      change (round (getNumbers p.encode)).length = _
      rw [hGet, hRoundEq]
      simp [unary, RSPPublicSetup.numerals, roundFields]
    have hCoin' : V.coinLen p.encode = rspAttemptCount p.calibration p.modes.length p.defect *
        rspAttemptCoinWidth S p.security p.depth p.bits := by
      change (coins (getNumbers p.encode)).length = _
      rw [hGet,hCoin]
      simp [unary, RSPPublicSetup.numerals]
    have hBound' : V.msgBound p.encode = p.messageCap := by
      change (bound p.encode).length = _
      rw [show bound p.encode = unary p.messageCap from hm p.fields]
      simp [unary]
    refine ⟨hRound',hCoin',hBound',?_⟩
    intro tape tr
    let w := V.view p.encode tape tr
    let raw := tr.map fun x => x.2.take p.messageCap
    have hRuntime := ha V p tape tr
    have hReplies : (tr.map fun x => x.2.take (V.msgBound p.encode)) = raw := by rw [hBound']
    have hNext' : V.next w = rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw := by
      change next (attach w) = _
      rw [hRuntime, hn V p.encode tr p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
        hC hd hdK, hReplies]
    refine ⟨hNext', ?_⟩
    let accepted := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw
    have hCheck' : check (attach w) = unary accepted.toNat := by
      rw [hRuntime, hc V p.encode tr p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
        hC hd hdK hGrid, hReplies]
    change (if approved w then some [] else none).isSome = accepted
    unfold approved
    rw [hCheck']
    cases accepted <;> rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedCounter


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate HonestSourceEval UnaryTupleArithmetic

/-- The marked counter compiler augments the original verifier's count
record with actual attempt marks, G/B failures, and the current abort bit. -/
def rspMarkedCounterWord (kept tested won marks failures : ℕ) (aborted : Bool) : Str :=
  tup [rspCounterWord kept tested won, unary marks, unary failures, [aborted]]

theorem rspMarkedCounterWord_length (kept tested won marks failures : ℕ) (aborted : Bool) :
    (rspMarkedCounterWord kept tested won marks failures aborted).length =
      4 * (kept + tested + won) + 2 * (marks + failures) + 12 := by
  simp [rspMarkedCounterWord,rspCounterWord,tup, selfDelim_length,unary]
  omega

private def cvqcPrivate6_countTrue (word : Str) : Str :=
  StringTransducers.rewriteBits [] [] (fun b => if b then [true] else []) word

private theorem cvqcPrivate6_countTrue_polytime : PolyTimeComputable cvqcPrivate6_countTrue :=
  StringTransducers.rewriteBits_polytime ..

private theorem cvqcPrivate6_countTrue_eq (word : Str) : cvqcPrivate6_countTrue word = unary (word.count true) := by
  induction word with
  | nil => rfl
  | cons b tail ih =>
    cases b <;> simp_all [cvqcPrivate6_countTrue, StringTransducers.rewriteBits, unary, List.replicate_succ]

/-- Mark and G/B outcome wires are consumed by a single uniform polynomial
time program together with the original encrypted prefix transcript. -/
theorem rspMarkedCounter_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ (unmarked marks failures : Str) (aborted : Bool),
      g (tup [unmarked, marks, failures, [aborted]]) =
        tup [f unmarked, unary (marks.count true), unary (failures.count true), [aborted]] := by
  choose field hField hRead using (fun j : Fin 4 => tupField_polytime j)
  let fields : List (Str → Str) := [f ∘ field 0, cvqcPrivate6_countTrue ∘ field 1, cvqcPrivate6_countTrue ∘ field 2, field 3]
  have hPpt : PolyTimeComputable (fun x => tup (fields.map (fun g => g x))) := by
    apply tuple_polytime
    intro g hg
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hf.comp (hField 0)
    · exact cvqcPrivate6_countTrue_polytime.comp (hField 1)
    · exact cvqcPrivate6_countTrue_polytime.comp (hField 2)
    · exact hField 3
  refine ⟨_, hPpt, ?_⟩
  intro unmarked marks fails aborted
  have hLookup (j : Fin 4) :
      field j (tup [unmarked, marks, fails, [aborted]]) =
        (![unmarked, marks, fails, [aborted]] : Fin 4 → Str) j :=
    hRead j ![unmarked, marks, fails, [aborted]]
  simp only [fields, List.map_cons, List.map_nil, Function.comp_apply, hLookup, cvqcPrivate6_countTrue_eq]
  rfl

def rspMarkedCounterTemplate {width : ℕ} (original : Template width)
    (marks failures : List (Fin width)) (aborted : Fin width) : Template width :=
  tuple [original, marks.map Sum.inr, failures.map Sum.inr, [Sum.inr aborted]]

theorem rspMarkedCounterTemplate_instantiate {width : ℕ} (original : Template width)
    (marks failures : List (Fin width)) (aborted : Fin width) (x : Qubits width) :
    instantiate x (rspMarkedCounterTemplate original marks failures aborted) =
      tup [instantiate x original, marks.map x, failures.map x, [x aborted]] := by
  simp only [rspMarkedCounterTemplate, instantiate_tuple, List.map_cons, List.map_nil]
  have hm (j : List (Fin width)) : instantiate x (j.map Sum.inr) = j.map x := by
    rw [instantiate, List.map_map]
    rfl
  rw [hm, hm]
  rfl

/-- The extended exact prefix counter remains independent of the retained
quantum payload when the newly recorded bits are on other wires. -/
theorem rspMarkedCounterTemplate_payload_free {width payloadWidth : ℕ} (original : Template width)
    (marks failures : List (Fin width)) (aborted : Fin width) (payload : Fin payloadWidth ↪ Fin width)
    (hOld : ∀ a v, instantiate (Steane.replaceBits payload a v) original = instantiate a original)
    (hMarks : ∀ k ∈ marks, ∀ j, k ≠ payload j)
    (hFailures : ∀ k ∈ failures, ∀ j, k ≠ payload j) (hAbort : ∀ j, aborted ≠ payload j)
    (x : Qubits width) (v : Qubits payloadWidth) :
    instantiate (Steane.replaceBits payload x v) (rspMarkedCounterTemplate original marks failures aborted) =
      instantiate x (rspMarkedCounterTemplate original marks failures aborted) := by
  rw [rspMarkedCounterTemplate_instantiate, rspMarkedCounterTemplate_instantiate, hOld]
  have hPres (j : Fin width) (h : ∀ k, j ≠ payload k) : Steane.replaceBits payload x v j = x j :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨k, he⟩ => h k he.symm)
  have hM : marks.map (Steane.replaceBits payload x v) = marks.map x :=
    List.map_congr_left fun j hj => hPres j (hMarks j hj)
  have hF : failures.map (Steane.replaceBits payload x v) = failures.map x :=
    List.map_congr_left fun j hj => hPres j (hFailures j hj)
  rw [hM, hF, hPres _ hAbort]

theorem rspMarkedCounterWord_eq_iff (k t w m f : ℕ) (a : Bool)
    (k' t' w' m' f' : ℕ) (a' : Bool) :
    rspMarkedCounterWord k t w m f a = rspMarkedCounterWord k' t' w' m' f' a' ↔
      k = k' ∧ t = t' ∧ w = w' ∧ m = m' ∧ f = f' ∧ a = a' := by
  constructor
  · intro h
    choose field _ hField using (fun i : Fin 4 => tupField_polytime i)
    let rows : Fin 4 → Str := ![rspCounterWord k t w, unary m, unary f, [a]]
    let rows' : Fin 4 → Str := ![rspCounterWord k' t' w', unary m', unary f', [a']]
    have hEq : tup (List.ofFn rows) = tup (List.ofFn rows') := h
    have hRow (i : Fin 4) : rows i = rows' i := by
      have hs := congrArg (field i) hEq
      rw [hField i rows, hField i rows'] at hs
      exact hs
    obtain ⟨hk, ht, hw⟩ := (rspCounterWord_eq_iff k t w k' t' w').mp (hRow 0)
    refine ⟨hk, ht, hw, ?_, ?_, ?_⟩
    · simpa [rows, rows', unary] using congrArg List.length (hRow 1)
    · simpa [rows, rows', unary] using congrArg List.length (hRow 2)
    · exact List.cons.inj (hRow 3) |>.1
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- The concrete marked counter program reads the original clipped private
history and the per-attempt native report fields. -/
theorem rspMarkedCounterTemplate_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width size : ℕ} (source : Fin size ↪ Fin width) (rows : List (List (Fin width)))
        (marks failures : List (Fin width)) (aborted : Fin width)
        (clip C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode) (code input : Str) (x : Qubits width)
        (V : ClassicalVerifier) (_hClip : V.msgBound input = clip),
        2 * n = rows.length → 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let original := rspCounterTemplate source rows clip C₀ d κ L bits n modes code input
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (x ∘ source))
          (rows.map fun row => (row.map x).take clip)
        f (instantiate x (rspMarkedCounterTemplate original marks failures aborted)) =
          rspMarkedCounterWord log.retained.length log.tests log.wins
            ((marks.map x).count true) ((failures.map x).count true) (x aborted) := by
  obtain ⟨f, hf, hOld⟩ := rspCounterTemplate_polytime hS
  obtain ⟨g, hg, hNew⟩ := rspMarkedCounter_polytime hf
  refine ⟨g, hg, ?_⟩
  intro width size source rows marks failures aborted clip C₀ d κ L bits n modes code input x V hClip hRows hC hd hK
  dsimp only
  rw [rspMarkedCounterTemplate_instantiate, hNew, hOld source rows clip C₀ d κ L bits n modes code input x V hClip
    hRows hC hd hK]
  rfl

/-- The next retained position reads its actual pre-sampled mark/family
slot. The prefix program supplies the number of previous retained calls. -/
theorem rspMarkedSlot_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧
      ∀ (input : Str) (slots : List Str) (i : ℕ), f input = unary i →
        ∀ (hi : i < slots.length), g (tup [input, tup slots]) = slots[i] := by
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let encode := TicketWordAssembly.affineField 1 0
  have hEncode : PolyTimeComputable encode := TicketWordAssembly.affineField_polytime ..
  let slot := encode ∘ f ∘ field 0
  have hSlot : PolyTimeComputable slot := hEncode.comp (hf.comp (hField 0))
  refine ⟨fun w => select (slot w ++ field 1 w), hSelect.comp (hSlot.append (hField 1)), ?_⟩
  intro input slots i hIndex hi
  let word := tup [input, tup slots]
  have hFirst : field 0 word = input := hRead 0 ![input, tup slots]
  have hSecond : field 1 word = tup slots := hRead 1 ![input, tup slots]
  have hSlotEq : slot word = encNat i := by
    change encode (f (field 0 word)) = _
    rw [hFirst, hIndex]
    simp [encode, TicketWordAssembly.affineField_spec]
  have hSplit : slots = slots.take i ++ slots[i] :: slots.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  change select (slot word ++ field 1 word) = slots[i]
  rw [hSlotEq, hSecond]
  conv_lhs => rw [hSplit]
  simpa only [List.length_take, Nat.min_eq_left hi.le, tup, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    using hs (slots.take i) slots[i] (tup (slots.drop (i + 1)))

/-- Compare the physically recorded previous marks with the defect
budget by a uniform classical program compatible with the native flag
compiler. The output is unary one precisely while substitutions are live. -/
theorem rspBeforeMarkBudget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (marks : Str) (d : ℕ),
      f (tup [marks, unary d]) = unary (if marks.count true < d then 1 else 0) := by
  obtain ⟨compare, hCompare, hc⟩ :=
    ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let pack (w : Str) := tup [cvqcPrivate6_countTrue (field 0 w), field 1 w]
  have hPack : PolyTimeComputable pack := (cvqcPrivate6_countTrue_polytime.comp (hField 0)).tup2 (hField 1)
  refine ⟨compare ∘ pack, hCompare.comp hPack, ?_⟩
  intro marks d
  have hFirst : field 0 (tup [marks, unary d]) = marks := hRead 0 ![marks, unary d]
  have hSecond : field 1 (tup [marks, unary d]) = unary d := hRead 1 ![marks, unary d]
  change compare (tup [cvqcPrivate6_countTrue _, _]) = _
  rw [hFirst, hSecond, cvqcPrivate6_countTrue_eq]
  exact hc ![marks.count true, d]

section MarkedCounterEffect

open Turing BoundedStackExecution E261Clock
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Conditioning on the physical six-field counter event preserves the
exact unnormalized retained payload effect. The only new wires read are
the actual per-attempt mark, failure, and absorbing-abort records. -/
theorem rspMarkedCounterFlag_effect {f : Str → Str} {m width payloadWidth : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t kept tested won marked failed : ℕ) (abort : Bool)
    (original : Template width) (marks failures : List (Fin width)) (aborted : Fin width)
    (baseCounters : Qubits width → ℕ × ℕ × ℕ)
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (payload : Fin payloadWidth ↪ Fin width)
    (hOriginal : ∀ a v, instantiate (Steane.replaceBits payload a v) original = instantiate a original)
    (hMarks : ∀ k ∈ marks, ∀ j, k ≠ payload j) (hFailures : ∀ k ∈ failures, ∀ j, k ≠ payload j)
    (hAbort : ∀ j, aborted ≠ payload j)
    (hPattern : F.pattern = List.ofFn fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i),
        paddedBank cap (rspMarkedCounterWord kept tested won marked failed abort) i))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval (rspMarkedCounterTemplate original marks failures aborted).length ≤ t)
    (hCap : (rspMarkedCounterTemplate original marks failures aborted).length + t * pushMax M.tm.m ≤ cap)
    (hWidth : ∀ a : Qubits width, (f (instantiate a (rspMarkedCounterTemplate original marks failures aborted))).length ≤ cap)
    (hGoal : (rspMarkedCounterWord kept tested won marked failed abort).length ≤ cap)
    (hOutput : ∀ a : Qubits width,
      f (instantiate a (rspMarkedCounterTemplate original marks failures aborted)) =
        rspMarkedCounterWord (baseCounters a).1 (baseCounters a).2.1 (baseCounters a).2.2
          ((marks.map a).count true) ((failures.map a).count true) (a aborted))
    (ψ : QState width) (effect : Matrix (Qubits payloadWidth) (Qubits payloadWidth) ℂ) :
    let w := rspMarkedCounterTemplate original marks failures aborted
    let out := runLayered (programFlagCircuit M cap t P F w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x F.target then
      star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits width, if (baseCounters a).1 = kept ∧ (baseCounters a).2.1 = tested ∧
        (baseCounters a).2.2 = won ∧ (marks.map a).count true = marked ∧
        (failures.map a).count true = failed ∧ a aborted = abort then
          star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let w := rspMarkedCounterTemplate original marks failures aborted
  let word := rspMarkedCounterWord kept tested won marked failed abort
  dsimp only
  rw [programFlagCircuit_effect M cap t P F w word payload
    (rspMarkedCounterTemplate_payload_free original marks failures aborted payload hOriginal hMarks hFailures hAbort)
    hPattern hZeroOff hFlagsOff hTargetOff hZeroSource hFlagsSource hTargetSource hTime hCap ψ effect]
  apply Finset.sum_congr rfl
  intro a _
  have hPack : paddedBank cap (f (instantiate a w)) = paddedBank cap word ↔ f (instantiate a w) = word := by
    constructor
    · intro h
      have he := congrArg unpadBank h
      have h₁ : (f (instantiate a w)).length ≤ cap := hWidth a
      have h₂ : word.length ≤ cap := hGoal
      rw [unpadBank_paddedBank, unpadBank_paddedBank, List.take_of_length_le h₁, List.take_of_length_le h₂] at he
      exact he
    · intro h
      rw [h]
  apply if_congr (hPack.trans ?_) rfl rfl
  change f (instantiate a (rspMarkedCounterTemplate original marks failures aborted)) =
    rspMarkedCounterWord kept tested won marked failed abort ↔ _
  rw [hOutput, rspMarkedCounterWord_eq_iff]

end MarkedCounterEffect

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFixedKeepWindows


set_option autoImplicit false

namespace QSampVerif.HNTest

/-- Each retained call is preceded by its original intervening attempts.
The final window contains every test or surplus preparation after the
last retained call, even when there is a shortage. -/
structure RSPKeepWindows where
  before : List (List ℕ × ℕ)
  after : List ℕ

def rspKeepWindows (endAttempt : ℕ) : ℕ → List ℕ → RSPKeepWindows
  | begin, [] => ⟨[], List.range' begin (endAttempt-begin)⟩
  | begin, i :: kept =>
    let next := rspKeepWindows endAttempt (i+1) kept
    ⟨(List.range' begin (i-begin),i) :: next.before, next.after⟩

def RSPKeepWindows.flatten (windows : RSPKeepWindows) : List ℕ :=
  (windows.before.flatMap (fun w => w.1 ++ [w.2])) ++ windows.after

theorem rspKeepWindows_retained (endAttempt begin : ℕ) (kept : List ℕ) :
    (rspKeepWindows endAttempt begin kept).before.map Prod.snd = kept := by
  induction kept generalizing begin with
  | nil => rfl
  | cons i kept ih => simp only [rspKeepWindows,List.map_cons,ih]

theorem rspKeepWindows_flatten (endAttempt begin : ℕ) (kept : List ℕ)
    (hBegin : begin ≤ endAttempt) (hBounds : ∀ i ∈ kept, begin ≤ i ∧ i < endAttempt)
    (hOrder : kept.Pairwise (· < ·)) :
    (rspKeepWindows endAttempt begin kept).flatten = List.range' begin (endAttempt-begin) := by
  induction kept generalizing begin with
  | nil => rfl
  | cons i kept ih =>
    obtain ⟨hip,hiN⟩ := hBounds i List.mem_cons_self
    obtain ⟨hEarlier,hKept⟩ := List.pairwise_cons.mp hOrder
    have hNext (j : ℕ) (hj : j ∈ kept) : i+1 ≤ j ∧ j < endAttempt :=
      ⟨hEarlier j hj, (hBounds j (List.mem_cons_of_mem _ hj)).2⟩
    have hRest := ih (i+1) (by omega) hNext hKept
    change ((List.range' begin (i-begin) ++ [i]) ++
      (rspKeepWindows endAttempt (i+1) kept).before.flatMap (fun w => w.1 ++ [w.2])) ++
      (rspKeepWindows endAttempt (i+1) kept).after = _
    rw [List.append_assoc]
    change (List.range' begin (i-begin) ++ [i]) ++ (rspKeepWindows endAttempt (i+1) kept).flatten = _
    rw [hRest, List.append_assoc]
    have hAt : begin + (i-begin) = i := by omega
    have hLen : (i-begin) + (1 + (endAttempt-(i+1))) = endAttempt-begin := by omega
    calc
      _ = List.range' begin (i-begin) ++ List.range' i (1 + (endAttempt-(i+1))) := by
        rw [show 1 + (endAttempt-(i+1)) = (endAttempt-(i+1)) + 1 by omega,List.range'_succ]
        rfl
      _ = List.range' begin (endAttempt-begin) := by
        simpa only [hAt,hLen] using
          (List.range'_append_1 (s := begin) (m := i-begin) (n := 1+(endAttempt-(i+1))))

/-- Partition the original fixed-length source experiment using its
private keep choices. The resulting replay covers every attempt in
chronological order, and it designates exactly the retained positions. -/
def rspSourceKeepWindows (choose : ℕ → Bool) (K attempts : ℕ) : RSPKeepWindows :=
  rspKeepWindows attempts 0 (rspKeptIndices choose K attempts)

theorem rspSourceKeepWindows_spec (choose : ℕ → Bool) (K attempts : ℕ) :
    let windows := rspSourceKeepWindows choose K attempts
    windows.before.map Prod.snd = rspKeptIndices choose K attempts ∧ windows.flatten = List.range attempts := by
  dsimp only [rspSourceKeepWindows]
  refine ⟨rspKeepWindows_retained _ _ _,?_⟩
  rw [rspKeepWindows_flatten _ _ _ (Nat.zero_le _) ?_ ?_]
  · exact List.range_eq_range'.symm
  · intro i hi
    exact ⟨Nat.zero_le _,List.mem_range.mp (List.mem_of_mem_filter (List.mem_of_mem_take hi))⟩
  · exact (List.pairwise_lt_range.filter _).take

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestScheduleSerialization


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeRoundSerializer
open BoundedStackExecution UnaryTupleArithmetic Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- Supply the source prover once, along with the public tag geometry and
unary attempt count. The serialization expands the two source rounds per bank. -/
def HonestRSPSchedule.serializationInput {r : ℕ} (d : HonestRSPSchedule r) : Str :=
  tup [d.tag.serializationInput, unary d.attempts, unary d.tag.stride, d.attempt.encode]

private def cvqcPrivate8_sourceHeader {r : ℕ} (d : HonestRSPSchedule r) : Str :=
  tup [unary (d.tag.pipeline.compilerWidth A), unary d.tag.stride, d.attempt.encode]

private theorem cvqcPrivate8_sourceRow_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ r (d : HonestRSPSchedule r) (i : Fin d.attempts),
      f (tup [cvqcPrivate8_sourceHeader A d, unary i.val]) = tup (d.attempt.steps.map fun s =>
        roundCode (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) s)) := by
  obtain ⟨head, hHead, hh⟩ := HonestSourceEval.tupField_polytime (0 : Fin 2)
  obtain ⟨index, hIndex, hi⟩ := HonestSourceEval.tupField_polytime (1 : Fin 2)
  choose field hField hf using (fun j : Fin 3 => HonestSourceEval.tupField_polytime j)
  have hNumber : HasProgram (fun x : Fin 3 → ℕ => x 0 + x 1 * x 2) := add (argument 0) (mul (argument 1) (argument 2))
  obtain ⟨number, hNumber, hn⟩ := hNumber
  obtain ⟨share, hShare, hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨offset, hOffset, ho⟩ := offsetRoundCode_polytime
  obtain ⟨compile, hCompile, hc⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hOffset)
  let digits := fun w => tup [field 0 (head w), field 1 (head w), index w]
  have hDigits : PolyTimeComputable digits := by
    apply tuple_polytime [field 0 ∘ head, field 1 ∘ head, index]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact (hField 0).comp hHead
    · exact (hField 1).comp hHead
    · exact hIndex
  let frames := fun w => selfDelim (number (digits w)) ++ index (field 2 (head w))
  have hFrames : PolyTimeComputable frames :=
    (StringTransducers.selfDelim_polytime.comp (hNumber.comp hDigits)).append (hIndex.comp ((hField 2).comp hHead))
  refine ⟨compile ∘ share ∘ frames, hCompile.comp (hShare.comp hFrames), ?_⟩
  intro r d i
  let w := tup [cvqcPrivate8_sourceHeader A d, unary i.val]
  let args : Fin 3 → ℕ := ![d.tag.pipeline.compilerWidth A, d.tag.stride, i.val]
  let context : Fin 2 → Str := ![cvqcPrivate8_sourceHeader A d, unary i.val]
  let header : Fin 3 → Str := ![unary (d.tag.pipeline.compilerWidth A), unary d.tag.stride, d.attempt.encode]
  let schedule : Fin 2 → Str := ![unary d.attempt.n, tup (d.attempt.steps.map roundCode)]
  have hHd : head w = cvqcPrivate8_sourceHeader A d := hh context
  have hI : index w = unary i.val := hi context
  have hFld (j : Fin 3) : field j (cvqcPrivate8_sourceHeader A d) = header j := hf j header
  have hSchedule : index d.attempt.encode = tup (d.attempt.steps.map roundCode) := hi schedule
  have hArg : digits w = input args := by
    unfold digits
    rw [hHd, hI, hFld, hFld]
    rfl
  have hRows : frames w = selfDelim (unary (d.attemptOffset A i.val)) ++ tup (d.attempt.steps.map roundCode) := by
    unfold frames
    rw [hArg, hn, hHd, hFld, show header 2 = d.attempt.encode from rfl, hSchedule]
    rfl
  change compile (share (frames w)) = _
  rw [hRows, hs, hc]
  simp only [List.flatMap_map, Function.comp_def, tup]
  apply congrArg (List.flatMap · d.attempt.steps)
  funext s
  exact congrArg selfDelim (ho d.attempt.n (d.tag.width A) _ (d.attemptAmbient A i) s)

private theorem cvqcPrivate8_sourceRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ r (d : HonestRSPSchedule r),
      f (tup [cvqcPrivate8_sourceHeader A d, unary d.attempts]) = tup ((d.sourceSteps A).map roundCode) := by
  obtain ⟨row, hRow, hr⟩ := cvqcPrivate8_sourceRow_polytime A
  obtain ⟨more, hMore, hm⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨more, hMore, fun r d => ?_⟩
  rw [hm, ← TicketRows.finRange_values, List.flatMap_map]
  unfold HonestRSPSchedule.sourceSteps
  simp only [List.map_flatMap, List.flatMap_map, tup, List.flatMap_assoc]
  apply congrArg (List.flatMap · (List.finRange d.attempts))
  funext i
  simpa only [tup, List.flatMap_map] using hr r d i

/-- Uniformly emit the published encoding of the entire scheduled prover,
including the fixed final interpreter and the relocated source attempts. -/
theorem honestRSPSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ r (d : HonestRSPSchedule r), f d.serializationInput = (d.prover A).encode := by
  choose field hField hf using (fun j : Fin 4 => HonestSourceEval.tupField_polytime j)
  obtain ⟨tagArg, hTagArg, hta⟩ := HonestSourceEval.tupField_polytime (0 : Fin 2)
  obtain ⟨tagRound, hTagRound, htr⟩ := tagRoundCode_polytime A
  obtain ⟨sources, hSources, hs⟩ := cvqcPrivate8_sourceRows_polytime A
  obtain ⟨localSize, hPrefix, hp⟩ := compilerWidth_hasProgram A (argument (k := 7) 0) (argument 1)
  obtain ⟨size, hSize, hz⟩ := add (compilerWidth_hasProgram A (argument (k := 7) 0) (argument 1))
    (width_hasProgram (argument 2) (argument 3) (argument 4))
  let bounds := tagArg ∘ field 0
  have hBounds : PolyTimeComputable bounds := hTagArg.comp (hField 0)
  let head := fun w => tup [localSize (bounds w), field 2 w, field 3 w]
  have hHead : PolyTimeComputable head := by
    apply tuple_polytime [localSize ∘ bounds, field 2, field 3]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hPrefix.comp hBounds
    · exact hField 2
    · exact hField 3
  let rows := fun w => sources (tup [head w, field 1 w])
  have hRows : PolyTimeComputable rows := hSources.comp (hHead.tup2 (hField 1))
  let finish := fun w => selfDelim (tagRound (field 0 w))
  have hFinish : PolyTimeComputable finish := StringTransducers.selfDelim_polytime.comp (hTagRound.comp (hField 0))
  let full := fun w => tup [size (bounds w), rows w ++ finish w]
  refine ⟨full, (hSize.comp hBounds).tup2 (hRows.append hFinish), fun r d => ?_⟩
  let w := d.serializationInput
  let args : Fin 4 → Str := ![d.tag.serializationInput, unary d.attempts, unary d.tag.stride, d.attempt.encode]
  let tArgs : Fin 2 → Str := ![input d.tag.args, d.tag.header]
  have hFld (j : Fin 4) : field j w = args j := hf j args
  have hArg : bounds w = input d.tag.args := by
    unfold bounds
    rw [Function.comp_apply, hFld]
    exact hta tArgs
  have hH : head w = cvqcPrivate8_sourceHeader A d := by
    unfold head
    rw [hArg, hp, hFld, hFld]
    rfl
  have hR : rows w = tup ((d.sourceSteps A).map roundCode) := by
    unfold rows
    rw [hH, hFld]
    exact hs r d
  have hF : finish w = selfDelim (roundCode (d.tag.step A)) := by
    unfold finish
    rw [hFld, show args 0 = d.tag.serializationInput from rfl, htr]
  change tup [size (bounds w), rows w ++ finish w] = _
  rw [hArg, hz, hR, hF]
  change tup [unary (d.tag.width A), tup ((d.sourceSteps A).map roundCode) ++ selfDelim (roundCode (d.tag.step A))] =
    tup [unary (d.tag.width A), tup ((d.sourceSteps A ++ [d.tag.step A]).map roundCode)]
  rw [List.map_append]
  simp only [tup, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The scheduled honest prover is QPT whenever its public header, attempt
count and source family have one uniform generator. -/
theorem honestRSPSchedule_qpt (r : ℕ → TargetCircuit → ℕ)
    (d : (lam : ℕ) → (C : TargetCircuit) → HonestRSPSchedule (r lam C))
    (hValid : ∀ lam C, (d lam C).attempt.Valid)
    (hPublic : ∃ gen : Str → Str, PolyTimeComputable gen ∧ ∀ lam C,
      gen (commonInput lam C) = (d lam C).serializationInput) :
    IsQPTProver (fun lam C => (d lam C).prover A) := by
  obtain ⟨gen, hGen, hg⟩ := hPublic
  obtain ⟨run, hRun, hr⟩ := honestRSPSchedule_polytime A
  exact ⟨fun lam C => (d lam C).prover_valid A (hValid lam C),
    ⟨run ∘ gen, hRun.comp hGen, fun lam C => by
      change run (gen (commonInput lam C)) = _
      rw [hg, hr]⟩⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPBasisSampling


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms

private theorem cvqcPrivate9_rspTagAxes_card : Fintype.card (Fin 8 → Axis) = 5 ^ 8 := by
  simp [Axis]

/-- The eight tag selectors have the same finite residue law as uniform
tickets, with a total variation error that decreases by one bit per bit. -/
theorem sampleRSPTagAxes_tv (bits : ℕ) :
    (1 / 2 : ℝ) * (∑ tags : Fin 8 → Axis,
      |(Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = tags} : ℝ) /
        (2 ^ tagSampleBits bits : ℕ) - 1 / Fintype.card (Fin 8 → Axis)|) ≤ ((2 : ℝ)^bits)⁻¹ := by
  letI : NeZero (5 ^ 8 : ℕ) := ⟨by decide⟩
  let e : (Fin 8 → Axis) ≃ Fin (5 ^ 8) := finFunctionFinEquiv
  let f := bitsEquivFin (tagSampleBits bits)
  have hf (tags : Fin 8 → Axis) :
      Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = tags} =
        Fintype.card {u : Fin (2 ^ tagSampleBits bits) // residueTicket u = e tags} := by
    apply Fintype.card_congr (f.subtypeEquiv ?_)
    intro u
    change e.symm (residueTicket (f u)) = tags ↔ residueTicket (f u) = e tags
    exact Equiv.symm_apply_eq e
  simp only [hf, cvqcPrivate9_rspTagAxes_card]
  let g (tag : Fin (5 ^ 8)) :=
    |(Fintype.card {u : Fin (2 ^ tagSampleBits bits) // residueTicket u = tag} : ℝ) /
        (2 ^ tagSampleBits bits : ℕ) - 1 / ((5 ^ 8 : ℕ) : ℝ)|
  change (1 / 2 : ℝ) * (∑ tags, g (e tags)) ≤ _
  rw [e.sum_comp g]
  refine (residueTicket_totalVariation_le (tagSampleBits bits) (5 ^ 8)).trans ?_
  change ((5 ^ 8 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (bits + 19)) ≤ _
  rw [pow_add, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  norm_num
  nlinarith [pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) bits]

/-- Uniform equatorial choice and uniform tag bases induce exactly the
basis request probability used in the paper's domination step. -/
theorem rspPreparationAxes_ideal_fiber (mode : RSPComputationMode) (w : Fin 9 → Axis) :
    Fintype.card {c : Fin 4 × (Fin 8 → Axis) // rspPreparationAxes mode c.1 c.2 = w} =
      Fintype.card {c : Fin 4 // mode.axis c = w 0} := by
  let h : {c : Fin 4 × (Fin 8 → Axis) // rspPreparationAxes mode c.1 c.2 = w} ≃
      {c : Fin 4 // mode.axis c = w 0} := {
    toFun := fun c => ⟨c.val.1, congrFun c.2 0⟩
    invFun := fun c => ⟨(c.val, Fin.tail w), by
      funext i
      refine Fin.cases c.2 (fun j => rfl) i⟩
    left_inv := by
      intro c
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · funext i
        exact (congrFun c.2 i.succ).symm
    right_inv := fun c => Subtype.ext rfl }
  exact Fintype.card_congr h

theorem rspPreparationAxes_ideal_domination (mode : RSPComputationMode) (w : Fin 9 → Axis) :
    (Fintype.card {c : Fin 4 × (Fin 8 → Axis) // rspPreparationAxes mode c.1 c.2 = w} : ℝ) /
      (4 * (5 : ℝ)^8) ≤ 5 / (5 : ℝ)^9 := by
  rw [rspPreparationAxes_ideal_fiber]
  have h : Fintype.card {c : Fin 4 // mode.axis c = w 0} ≤ 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun c : Fin 4 => mode.axis c = w 0)
  have hR : (Fintype.card {c : Fin 4 // mode.axis c = w 0} : ℝ) ≤ 4 := by exact_mod_cast h
  exact (div_le_div_of_nonneg_right hR (by positivity)).trans_eq (by norm_num)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMessageProgram


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Symbolic verifier machine input for one attempt. The same raw random
tape is read by each fixed-index machine invocation. -/
def rspIndexedRequestTemplate (size C₀ d κ L bits i : ℕ)
    (modes : List RSPComputationMode) : NativeTapeTemplate.Template size :=
  let header := NativeTapeTemplate.tuple
    [NativeTapeTemplate.literal (unary C₀), NativeTapeTemplate.literal (unary modes.length),
      NativeTapeTemplate.literal (unary d), NativeTapeTemplate.literal (unary κ),
      NativeTapeTemplate.literal (unary L), NativeTapeTemplate.literal (unary bits),
      NativeTapeTemplate.tapeBits size]
  NativeTapeTemplate.tuple
    [NativeTapeTemplate.tuple [header, NativeTapeTemplate.literal (unary i)],
      NativeTapeTemplate.literal (rspModeWord modes)]

theorem rspIndexedRequestTemplate_instantiate {size : ℕ} (C₀ d κ L bits i : ℕ)
    (modes : List RSPComputationMode) (tape : Qubits size) :
    NativeTapeTemplate.instantiate tape (rspIndexedRequestTemplate size C₀ d κ L bits i modes) =
      rspIndexedRequestInput C₀ d κ L bits i modes (List.ofFn tape) := by
  simp [rspIndexedRequestTemplate, rspIndexedRequestInput, rspReplayHeader]

/-- Project the two literal public messages out of the already-derived
encrypted-packet program. The secret key remains internal to the simulation. -/
theorem rspIndexedMessages_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ first second : Str → Str, PolyTimeComputable first ∧ PolyTimeComputable second ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        first (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          rspIndexedMessage S κ L bits C₀ d modes tape (2 * i) ∧
        second (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          rspIndexedMessage S κ L bits C₀ d modes tape (2 * i + 1) := by
  obtain ⟨pack, hPack, hPacked⟩ := rspIndexedRequestPacket_polytime hS
  obtain ⟨get0, hGet0, hZero⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨get1, hGet1, hOne⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨get1 ∘ get0 ∘ pack, get1 ∘ pack, hGet1.comp (hGet0.comp hPack), hGet1.comp hPack, ?_⟩
  intro C₀ d κ L bits i modes tape hC hd hK
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let r := rspAttemptCoinsAt S κ L bits i tape
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  let msg := rspAttemptFirstPacket A r
  have hRun := hPacked C₀ d κ L bits i modes tape hC hd hK
  change pack _ = tup [tup [sk, msg], A.secondMessage] at hRun
  simp only [Function.comp_apply, hRun]
  have hGetFirst : get0 (tup [tup [sk, msg], A.secondMessage]) = tup [sk, msg] :=
    hZero (![tup [sk, msg], A.secondMessage] : Fin 2 → Str)
  have hGetFirstMessage : get1 (tup [sk, msg]) = msg := hOne (![sk, msg] : Fin 2 → Str)
  have hGetSecond : get1 (tup [tup [sk, msg], A.secondMessage]) = A.secondMessage :=
    hOne (![tup [sk, msg], A.secondMessage] : Fin 2 → Str)
  rw [hGetFirst, hGetFirstMessage, hGetSecond]
  have hEven : (2 * i) % 2 = 0 := by omega
  have hDivEven : (2 * i) / 2 = i := by omega
  have hOdd : (2 * i + 1) % 2 ≠ 0 := by omega
  have hDivOdd : (2 * i + 1) / 2 = i := by omega
  constructor
  · simp only [rspIndexedMessage, hEven, hDivEven, if_true]
    rfl
  · simp only [rspIndexedMessage, hOdd, hDivOdd, if_false]
    rfl

/-- The tagged program input selects the first or second packet by the
physical round number, while both use the original attempt-local coins. -/
def rspIndexedMessageTemplate (size C₀ d κ L bits round : ℕ)
    (modes : List RSPComputationMode) : NativeTapeTemplate.Template size :=
  NativeTapeTemplate.tuple [NativeTapeTemplate.literal (unary (round % 2)),
    rspIndexedRequestTemplate size C₀ d κ L bits (round / 2) modes]

theorem rspIndexedMessageTemplate_instantiate {size : ℕ} (C₀ d κ L bits round : ℕ)
    (modes : List RSPComputationMode) (tape : Qubits size) :
    NativeTapeTemplate.instantiate tape (rspIndexedMessageTemplate size C₀ d κ L bits round modes) =
      tup [unary (round % 2), rspIndexedRequestInput C₀ d κ L bits (round / 2) modes (List.ofFn tape)] := by
  simp [rspIndexedMessageTemplate, rspIndexedRequestTemplate_instantiate]

/-- One polynomial-time machine computes the runtime template's exact
message for every literal pre-tag source round. -/
theorem rspIndexedMessage_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (tup [unary (round % 2),
          rspIndexedRequestInput C₀ d κ L bits (round / 2) modes tape]) =
          rspIndexedMessage S κ L bits C₀ d modes tape round := by
  obtain ⟨first, second, hFirst, hSecond, hMessages⟩ := rspIndexedMessages_polytime hS
  let choose : Fin 2 → Str → Str := ![first, second]
  have hChoose (i : Fin 2) : PolyTimeComputable (choose i) := by
    fin_cases i
    · exact hFirst
    · exact hSecond
  obtain ⟨f, hf, hOut⟩ := finiteProgramChoice_polytime choose hChoose
  refine ⟨f, hf, ?_⟩
  intro C₀ d κ L bits round modes tape hC hd hK
  let j : Fin 2 := ⟨round % 2, Nat.mod_lt _ (by decide)⟩
  have hv : j.val = round % 2 := rfl
  rw [← hv, hOut]
  obtain ⟨h₀, h₁⟩ := hMessages C₀ d κ L bits (round / 2) modes tape hC hd hK
  have hRound : 2 * (round / 2) + round % 2 = round := by omega
  by_cases hEven : round % 2 = 0
  · have he : j = 0 := Fin.ext hEven
    rw [he]
    change first _ = _
    exact h₀.trans (congrArg (rspIndexedMessage S κ L bits C₀ d modes tape) (by omega))
  · have hOdd : round % 2 = 1 := by omega
    have ho : j = 1 := Fin.ext hOdd
    rw [ho]
    change second _ = _
    exact h₁.trans (congrArg (rspIndexedMessage S κ L bits C₀ d modes tape) (by omega))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFixedWindowTags


set_option autoImplicit false
set_option maxHeartbeats 400000

namespace QSampVerif.HNTest

/-- Mark each original attempt by whether it consumes a retained slot.
Every intervening test and surplus attempt keeps its chronological place. -/
def RSPKeepWindows.tagged (windows : RSPKeepWindows) : List (ℕ × Bool) :=
  windows.before.flatMap (fun w => w.1.map (fun i => (i,false)) ++ [(w.2,true)]) ++
    windows.after.map (fun i => (i,false))

theorem RSPKeepWindows.tagged_indices (w : RSPKeepWindows) : w.tagged.map Prod.fst = w.flatten := by
  cases w with
  | mk before after =>
    unfold RSPKeepWindows.tagged RSPKeepWindows.flatten
    simp only [List.map_append,List.map_map]
    induction before with
    | nil => simp [Function.comp_def]
    | cons row rest ih =>
      simpa [List.flatMap_cons,List.map_map,Function.comp_def,List.append_assoc] using
        congrArg (fun l => row.1 ++ [row.2] ++ l) ih

theorem RSPKeepWindows.tagged_retained (w : RSPKeepWindows) :
    (w.tagged.filter Prod.snd).map Prod.fst = w.before.map Prod.snd := by
  cases w with
  | mk before after =>
    unfold RSPKeepWindows.tagged
    have hAfter : (after.map (fun i => (i,false))).filter Prod.snd = [] := by simp [List.filter_map,Function.comp_def]
    rw [List.filter_append,hAfter,List.append_nil]
    induction before with
    | nil => rfl
    | cons row rest ih =>
      simpa [List.flatMap_cons,List.filter_append,List.filter_map,Function.comp_def] using
        congrArg (fun l => row.2 :: l) ih

/-- The tagged window replay is precisely the original chronological
range, with a retained flag only at the true selected positions. -/
theorem rspSourceKeepWindows_tagged (choose : ℕ → Bool) (K attempts : ℕ) :
    (rspSourceKeepWindows choose K attempts).tagged =
      (List.range attempts).map (fun i => (i,decide (i ∈ rspKeptIndices choose K attempts))) := by
  let w := rspSourceKeepWindows choose K attempts
  let kept := rspKeptIndices choose K attempts
  have hSpec := rspSourceKeepWindows_spec choose K attempts
  have hIndex : w.tagged.map Prod.fst = List.range attempts := w.tagged_indices.trans hSpec.2
  have hKept : (w.tagged.filter Prod.snd).map Prod.fst = kept := w.tagged_retained.trans hSpec.1
  have hNodup : (w.tagged.map Prod.fst).Nodup := hIndex ▸ List.nodup_range
  have hFlag (p : ℕ × Bool) (hp : p ∈ w.tagged) : p.2 = decide (p.1 ∈ kept) := by
    rw [← hKept]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      exact decide_eq_true (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,h⟩,rfl⟩)
    · intro h
      obtain ⟨q,hq,hQ⟩ := List.mem_map.mp (of_decide_eq_true h)
      have hq' := List.mem_filter.mp hq
      have eq := List.inj_on_of_nodup_map hNodup hq'.1 hp hQ
      simpa only [eq] using hq'.2
  change w.tagged = (List.range attempts).map (fun i => (i,decide (i ∈ kept)))
  rw [← hIndex,List.map_map]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    let p := w.tagged[i]
    have hp : p ∈ w.tagged := List.getElem_mem hi
    rw [List.getElem_map]
    change p = (p.1,decide (p.1 ∈ kept))
    exact Prod.ext rfl (hFlag p hp)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagLiteralAverage


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker MatrixOrder ComplexOrder

/-- The two private labels of one original Bell check, before relabeling. -/
abbrev RSPTagPairLabel := (Axis × Bool) × (Axis × Bool)

/-- A successful original Bell reply passes each scheduled edge predicate, using
exactly the report bits and the tag ports consumed by the original verifier. -/
theorem rspTagReplyAccepted_edge {r : ℕ} [NeZero r] {log : RSPAttemptLog} {raw : Str}
    (h : rspTagReplyAccepted r log raw = true) (e : RSPTagEdge r) :
    let j := rspTagEdgeReportIndex r e
    rspTagEdgeAccepted (rspTagPrivateLabel r log (rspTagPort r (e, false)))
      (rspTagPrivateLabel r log (rspTagPort r (e, true)))
      (raw.getD j false) (raw.getD (j+1) false) = true := by
  dsimp only
  unfold rspTagReplyAccepted at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  let x : Fin r := ⟨e.1.1.val, ZMod.val_lt e.1.1⟩
  let y : Fin r := ⟨e.1.2.val, ZMod.val_lt e.1.2⟩
  have hAt := h.2 x y e.2
  rw [show (x.val : ZMod r) = e.1.1 from ZMod.natCast_zmod_val _,
    show (y.val : ZMod r) = e.1.2 from ZMod.natCast_zmod_val _, Prod.eta] at hAt
  exact hAt

private theorem cvqcPrivate12_rspTagEdgeAccepted_iff (l r : Axis × Bool) (x z : Bool) :
    rspTagEdgeAccepted l r x z = true ↔
      (l.1 = r.1 ∧ l.1.val < 3 → xor l.2 r.2 = tagReport x z l.1) := by
  obtain ⟨i,u⟩ := l
  obtain ⟨j,v⟩ := r
  by_cases h : i = j
  · subst j
    rw [rspTagEdgeAccepted_equal]
    fin_cases i <;> simp [X, Y, Z, tagReport, Fin.ext_iff]
  · rw [rspTagEdgeAccepted_mixed _ _ _ _ h]
    simp [h]

/-- The physical input for one pair with its uniform probability, keeping the
unrelabeled private verifier records and the two copied conjugation flags. -/
noncomputable def rspTagPairInput (b c : Bool) (l : RSPTagPairLabel) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 / 100 : ℂ) • (orientedSourceTagState b l.1 ⊗ₖ orientedSourceTagState c l.2)

theorem rspTagPairInput_nonneg (b c : Bool) (l : RSPTagPairLabel) : 0 ≤ rspTagPairInput b c l := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply Matrix.PosSemidef.smul
  · exact (Matrix.nonneg_iff_posSemidef.mp (orientedSourceTagState_nonneg b l.1)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (orientedSourceTagState_nonneg c l.2))
  · norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem rspTag_sum_kronecker {I A B : Type*} [Fintype I]
    (F : I → Matrix A A ℂ) (G : Matrix B B ℂ) :
    (∑ i, F i) ⊗ₖ G = ∑ i, F i ⊗ₖ G := by
  ext ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem cvqcPrivate12_kronecker_sum {I A B : Type*} [Fintype I]
    (F : Matrix A A ℂ) (G : I → Matrix B B ℂ) :
    F ⊗ₖ (∑ i, G i) = ∑ i, F ⊗ₖ G i := by
  ext ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem cvqcPrivate12_orientedSourceTagState_sum_labels (b : Bool) :
    (∑ l : Axis × Bool, orientedSourceTagState b l) = (5 : ℂ) • 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [orientedSourceTagState_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  rfl

theorem rspTagPairInput_sum (b c : Bool) :
    (∑ l : RSPTagPairLabel, rspTagPairInput b c l) = (1 / 4 : ℂ) • 1 := by
  rw [Fintype.sum_prod_type]
  simp only [rspTagPairInput, ← Finset.smul_sum, ← cvqcPrivate12_kronecker_sum, ← rspTag_sum_kronecker,
    cvqcPrivate12_orientedSourceTagState_sum_labels, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, smul_smul]
  norm_num

/-- The exact accepted input average of the original two-axis Bell predicate. -/
theorem rspTagPairInput_pass_sum (b c x z : Bool) :
    (∑ l : RSPTagPairLabel, if rspTagEdgeAccepted l.1 l.2 x z then rspTagPairInput b c l else 0) =
      tagEdgeAverage b c x z sourceAxisF sourceAxisG sourceAxisF sourceAxisG := by
  rw [← tagEdgeAverage_eq_orientedSourceTags, Fintype.sum_prod_type]
  simp only [rspTagPairInput]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  exact if_congr (cvqcPrivate12_rspTagEdgeAccepted_iff l r x z) rfl rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPreparedLabelSupport


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement
open scoped Matrix MatrixOrder ComplexOrder Classical

/-- Every ideal nine-bit preparation label has a realizable original
ciphertext report once correctness error is below its ideal marginal
mass. The witness uses honest generation and encryption coins and a
report within the original output cap. -/
theorem sourcePreparedLabel_realized {S : QFHEScheme} (κ L cap : ℕ) (σ ε : ℝ)
    (hCorrect : S.CorrectWithin κ L σ ε) (hε : ε < (1/512 : ℝ))
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (W : Fin 9 → Axis) (b : Qubits 9)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      let x := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc κ keys.1 x (List.ofFn e)
      (S.eval keys.2 sourceCircuit.code ct).outW.length ≤ cap) :
    ∃ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (raw : Str),
      let keys := S.gen κ L (List.ofFn g)
      let x := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc κ keys.1 x (List.ofFn e)
      raw.length ≤ cap ∧ sourceFirstDecoder sourceCircuit.code S keys.1 x (tup [keys.2,ct]) raw = List.ofFn b := by
  let q := preparationQuestion 9 W
  let x := q.fixedCode (Question.frameWidth 9)
  let lab := List.ofFn b
  let test (y : Str) : Matrix (Qubits 9) (Qubits 9) ℂ := if y = lab then 1 else 0
  have hFit : 2*q.code.length+1 ≤ Question.frameWidth 9 := q.code_fits_of_jointSize (by change 0 ≤ 3; decide)
  have hx : x.length = Question.frameWidth 9 := q.fixedCode_length _ hFit
  have hIn : x.length = sourceCircuit.inW.length := by
    rw [hx, show sourceCircuit.inW.length = Question.frameWidth 9 from aliceCircuit_input_length ..]
  have hTest (y : Str) : (test y).PosSemidef ∧ (1-test y).PosSemidef := by
    by_cases h : y = lab
    · simp only [test,if_pos h,sub_self]
      exact ⟨Matrix.PosSemidef.one,Matrix.PosSemidef.zero⟩
    · simp only [test,if_neg h,sub_zero]
      exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.one⟩
  have hC := hCorrect sourceCircuit sourceCircuit_valid hDepth hSize x hIn 11 (sourceEPR sourceCircuit.k)
    (sourceEPR_normalized sourceCircuit.k) (fun y => liftBankMatrix (test y)) (fun y => liftBankMatrix_effect _ (hTest y))
  have hIdeal : idealTest sourceCircuit x (sourceEPR sourceCircuit.k) (fun y => liftBankMatrix (test y)) = 1/512 := by
    rw [sourceIdealBankTest_eq W test]
    change (∑ v : Qubits 9, referenceScore (((2 : ℂ)⁻¹ ^ 9) • sourceBankState W v) (test (List.ofFn v))) = _
    rw [Finset.sum_eq_single b]
    · simp [test,lab,referenceScore,Matrix.trace_smul,sourceBankState_trace]
      norm_num
    · intro a _ ha
      have hneq : List.ofFn a ≠ lab := fun he => ha (List.ofFn_injective he)
      simp only [test,if_neg hneq,referenceScore,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
    · simp
  let val := S.realTest κ L sourceCircuit x (sourceEPR sourceCircuit.k) (fun y => liftBankMatrix (test y))
  have hLower : -ε ≤ val - idealTest sourceCircuit x (sourceEPR sourceCircuit.k)
    (fun y => liftBankMatrix (test y)) := (abs_le.mp hC).1
  have hBound : -ε ≤ val-1/512 := hLower.trans_eq (congrArg (fun u => val-u) hIdeal)
  have hPos : 0 < val := by linarith only [hBound,hε]
  by_contra hNone
  have hz : S.realTest κ L sourceCircuit x (sourceEPR sourceCircuit.k) (fun y => liftBankMatrix (test y)) = 0 := by
    unfold QFHEScheme.realTest
    rw [Finset.sum_eq_zero]
    · simp
    intro g _
    rw [Finset.sum_eq_zero]
    · simp
    intro e _
    let keys := S.gen κ L (List.ofFn g)
    let ct := S.enc κ keys.1 x (List.ofFn e)
    let E := S.eval keys.2 sourceCircuit.code ct
    change evalTest S E sourceCircuit.k (sourceEPR sourceCircuit.k) keys.1 _ = 0
    unfold evalTest
    apply Finset.sum_eq_zero
    intro a _
    let raw := List.ofFn a
    let e' : Qubits (S.encCoins κ (Question.frameWidth 9)) := fun i => e (Fin.cast (congrArg (S.encCoins κ) hx).symm i)
    have hEnc : List.ofFn e' = List.ofFn e := by
      apply List.ext_getElem
      · simp only [List.length_ofFn,hx]
      · intro i hi hj
        rw [List.getElem_ofFn,List.getElem_ofFn]
        rfl
    have hOut : E.outW.length ≤ cap := by
      have h := hCap g e'
      dsimp only at h
      rw [hEnc] at h
      exact h
    have hDecode : sourceFirstDecoder sourceCircuit.code S keys.1 x (tup [keys.2,ct]) raw = S.dec keys.1 raw := by
      unfold sourceFirstDecoder
      rw [decodeFirstReply_tup,decodeFirstReport,firstCiphertext_short]
      simp only [raw,List.length_ofFn]
      exact le_rfl
    have hNot : S.dec keys.1 raw ≠ lab := by
      intro he
      apply hNone
      refine ⟨g,e',raw,by simpa only [raw,List.length_ofFn] using hOut,?_⟩
      change sourceFirstDecoder sourceCircuit.code S keys.1 x
        (tup [keys.2,S.enc κ keys.1 x (List.ofFn e')]) raw = lab
      rw [hEnc]
      exact hDecode.trans he
    change expR _ (liftBankMatrix (test (S.dec keys.1 raw))) = 0
    have hZero : liftBankMatrix (test (S.dec keys.1 raw)) = 0 := by
      ext i j
      simp [liftBankMatrix,test,hNot]
    simp [hZero,expR]
  exact (lt_irrefl 0) (hPos.trans_eq hz)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPAttemptCoinPacking


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Unframed private coin cells in the original verifier order. -/
def RSPAttemptCoins.rawWord {S : QFHEScheme} {κ L bits : ℕ} (c : RSPAttemptCoins S κ L bits) : Str :=
  List.ofFn c.keep++List.ofFn c.test++List.ofFn c.tags++List.ofFn c.equatorial++
    List.ofFn c.keygen++List.ofFn c.encrypt

theorem RSPAttemptCoins.rawWord_length {S : QFHEScheme} {κ L bits : ℕ} (c : RSPAttemptCoins S κ L bits) :
    c.rawWord.length = rspAttemptCoinWidth S κ L bits := by
  simp only [RSPAttemptCoins.rawWord,List.length_append,List.length_ofFn,rspAttemptCoinWidth]

private theorem cvqcPrivate14_getD_block {n : ℕ} (before after : Str) (w : Qubits n) (j : Fin n) :
    (before++List.ofFn w++after).getD (before.length+j.val) false = w j := by
  have hBefore : before.length ≤ before.length+j.val := Nat.le_add_right ..
  have hBlock : j.val < (List.ofFn w).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right hBefore,Nat.add_sub_cancel_left,
    List.getElem?_append_left hBlock,List.getElem?_ofFn,dif_pos j.isLt]
  rfl

/-- The verifier reads a complete packed coin row at its original block
address, even with arbitrary earlier and later bytes. -/
theorem rspAttemptCoinsAt_rawWord {S : QFHEScheme} {κ L bits : ℕ} (i : ℕ)
    (c : RSPAttemptCoins S κ L bits) (before after : Str)
    (hBefore : before.length = i*rspAttemptCoinWidth S κ L bits) :
    rspAttemptCoinsAt S κ L bits i (before++c.rawWord++after) = c := by
  let k := List.ofFn c.keep
  let t := List.ofFn c.test
  let g := List.ofFn c.tags
  let θ := List.ofFn c.equatorial
  let f := List.ofFn c.keygen
  let e := List.ofFn c.encrypt
  have h1 : before++c.rawWord++after = before++k++(t++g++θ++f++e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h2 : before++c.rawWord++after = (before++k)++t++(g++θ++f++e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h3 : before++c.rawWord++after = (before++k++t)++g++(θ++f++e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h4 : before++c.rawWord++after = (before++k++t++g)++θ++(f++e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h5 : before++c.rawWord++after = (before++k++t++g++θ)++f++(e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h6 : before++c.rawWord++after = (before++k++t++g++θ++f)++e++after := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  apply RSPAttemptCoins.ext
  · funext j
    change (before++c.rawWord++after).getD (i*rspAttemptCoinWidth S κ L bits+j.val) false = _
    rw [h1,← hBefore]
    exact cvqcPrivate14_getD_block before _ c.keep j
  · funext j
    change (before++c.rawWord++after).getD (i*rspAttemptCoinWidth S κ L bits+bits+j.val) false = _
    rw [h2,← hBefore,← show (before++k).length = before.length+bits by simp only [List.length_append,List.length_ofFn,k]]
    exact cvqcPrivate14_getD_block (before++k) _ c.test j
  · funext j
    change (before++c.rawWord++after).getD (i*rspAttemptCoinWidth S κ L bits+bits+(bits+120)+j.val) false = _
    rw [h3,← hBefore,← show (before++k++t).length = before.length+bits+(bits+120) by simp only [List.length_append,List.length_ofFn,k,t]]
    exact cvqcPrivate14_getD_block (before++k++t) _ c.tags j
  · funext j
    change (before++c.rawWord++after).getD
      (i*rspAttemptCoinWidth S κ L bits+bits+(bits+120)+tagSampleBits bits+j.val) false = _
    rw [h4,← hBefore,← show (before++k++t++g).length = before.length+bits+(bits+120)+tagSampleBits bits by simp only [List.length_append,List.length_ofFn,k,t,g]]
    exact cvqcPrivate14_getD_block (before++k++t++g) _ c.equatorial j
  · funext j
    change (before++c.rawWord++after).getD
      (i*rspAttemptCoinWidth S κ L bits+bits+(bits+120)+tagSampleBits bits+2+j.val) false = _
    rw [h5,← hBefore,← show (before++k++t++g++θ).length = before.length+bits+(bits+120)+tagSampleBits bits+2 by simp only [List.length_append,List.length_ofFn,k,t,g,θ]]
    exact cvqcPrivate14_getD_block (before++k++t++g++θ) _ c.keygen j
  · funext j
    change (before++c.rawWord++after).getD
      (i*rspAttemptCoinWidth S κ L bits+bits+(bits+120)+tagSampleBits bits+2+S.genCoins κ L+j.val) false = _
    rw [h6,← hBefore,← show (before++k++t++g++θ++f).length =
      before.length+bits+(bits+120)+tagSampleBits bits+2+S.genCoins κ L by simp only [List.length_append,List.length_ofFn,k,t,g,θ,f]]
    exact cvqcPrivate14_getD_block (before++k++t++g++θ++f) _ c.encrypt j

/-- Concatenating the encoded attempt rows uses precisely the verifier
clock's private tape interval. -/
theorem rspAttemptCoins_rawWords_length {S : QFHEScheme} {κ L bits : ℕ} (rows : List (RSPAttemptCoins S κ L bits)) :
    (rows.flatMap RSPAttemptCoins.rawWord).length = rows.length*rspAttemptCoinWidth S κ L bits := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.flatMap_cons,List.length_append,RSPAttemptCoins.rawWord_length,ih,List.length_cons,Nat.succ_mul]
    ac_rfl

theorem rspAttemptCoinsAt_rawWords {S : QFHEScheme} {κ L bits : ℕ} (rows : List (RSPAttemptCoins S κ L bits))
    (later : Str) (i : Fin rows.length) :
    rspAttemptCoinsAt S κ L bits i.val (rows.flatMap RSPAttemptCoins.rawWord++later) = rows[i] := by
  let pre := rows.take i.val
  let post := rows.drop (i.val+1)
  have hSplit : rows = pre++rows[i]::post := by
    change rows = rows.take i.val ++ rows[i.val] :: rows.drop (i.val+1)
    rw [← List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  have hBefore : (pre.flatMap RSPAttemptCoins.rawWord).length = i.val*rspAttemptCoinWidth S κ L bits := by
    simp only [rspAttemptCoins_rawWords_length,pre,List.length_take,Nat.min_eq_left i.isLt.le]
  have hTape : rows.flatMap RSPAttemptCoins.rawWord++later =
      pre.flatMap RSPAttemptCoins.rawWord++rows[i].rawWord++(post.flatMap RSPAttemptCoins.rawWord++later) := by
    conv_lhs => rw [hSplit]
    simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rw [hTape]
  exact rspAttemptCoinsAt_rawWord i.val rows[i] _ _ hBefore

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPreparedSourceAdvice


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic

/-- For fixed protocol parameters, the finite advice table supplies an
independent, correctly decoded sample for each possible preparation
axis tuple and outcome. It contains no key from the tested interaction. -/
structure RSPPreparedSourceAdvice (S : QFHEScheme) (κ L cap : ℕ) where
  keygen : (Fin 9 → Axis) → Qubits 9 → Qubits (S.genCoins κ L)
  encrypt : (Fin 9 → Axis) → Qubits 9 → Qubits (S.encCoins κ (Question.frameWidth 9))
  report : (Fin 9 → Axis) → Qubits 9 → Str
  bounded : ∀ axes labels, (report axes labels).length ≤ cap
  decoded : ∀ axes labels,
    let keys := S.gen κ L (List.ofFn (keygen axes labels))
    let x := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ct := S.enc κ keys.1 x (List.ofFn (encrypt axes labels))
    sourceFirstDecoder sourceCircuit.code S keys.1 x (tup [keys.2,ct]) (report axes labels) = List.ofFn labels

/-- The literal correctness threshold supplies the finite advice table
simultaneously for all supported bank coordinates. -/
theorem exists_rspPreparedSourceAdvice {S : QFHEScheme} (κ L cap : ℕ) (σ ε : ℝ)
    (hCorrect : S.CorrectWithin κ L σ ε) (hε : ε < (1/512 : ℝ))
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (hCap : ∀ (W : Fin 9 → Axis) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      let x := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc κ keys.1 x (List.ofFn e)
      (S.eval keys.2 sourceCircuit.code ct).outW.length ≤ cap) :
    Nonempty (RSPPreparedSourceAdvice S κ L cap) := by
  choose g e raw h using (fun W b => sourcePreparedLabel_realized κ L cap σ ε hCorrect hε hDepth hSize W b (hCap W))
  exact ⟨⟨g,e,raw,fun W b => (h W b).1,fun W b => (h W b).2⟩⟩

namespace RSPPreparedSourceAdvice

variable {S : QFHEScheme} {κ L cap : ℕ} (A : RSPPreparedSourceAdvice S κ L cap)

/-- One framed table row can be selected by the bounded-stack callback. -/
def row (axes : Fin 9 → Axis) (labels : Qubits 9) : Str :=
  tup [List.ofFn (A.keygen axes labels),List.ofFn (A.encrypt axes labels),A.report axes labels]

/-- The number of advice entries depends only on the local bank width. -/
noncomputable def index : ((Fin 9 → Axis) × Qubits 9) ≃ Fin (5^9*2^9) :=
  (Equiv.prodCongr finFunctionFinEquiv (bitsEquivFin 9)).trans finProdFinEquiv

noncomputable def rows : List Str :=
  List.ofFn fun i => let p := index.symm i; A.row p.1 p.2

noncomputable def word : Str := tup A.rows

attribute [local irreducible] index

theorem rows_length : A.rows.length = 5^9*2^9 := List.length_ofFn

theorem word_length_le : A.word.length ≤
    (5^9*2^9)*(4*(S.genCoins κ L+S.encCoins κ (Question.frameWidth 9)+cap)+7) := by
  let budget := 4*(S.genCoins κ L+S.encCoins κ (Question.frameWidth 9)+cap)+7
  have hRow (axes : Fin 9 → Axis) (labels : Qubits 9) : (selfDelim (A.row axes labels)).length ≤ budget := by
    simp only [row,budget,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,List.length_ofFn]
    have h := A.bounded axes labels
    omega
  have hEvery : ∀ r ∈ A.rows, (selfDelim r).length ≤ budget := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hRow _ _
  have hConcat (rows : List Str) (h : ∀ r ∈ rows, (selfDelim r).length ≤ budget) :
      (tup rows).length ≤ rows.length*budget := by
    induction rows with
    | nil => simp [tup]
    | cons r rows ih =>
      have hr := h r List.mem_cons_self
      have hRest := ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
      change (selfDelim r ++ tup rows).length ≤ (rows.length+1)*budget
      rw [List.length_append,Nat.add_mul,one_mul]
      omega
  exact (hConcat A.rows hEvery).trans_eq (by rw [A.rows_length])

private theorem cvqcPrivate15_lookup_ofFn (lookup : Str → Str)
    (h : ∀ (items : List Str) (i : ℕ) (hi : i < items.length),
      lookup (tup [unary i,tup items]) = items[i])
    {n : ℕ} (f : Fin n → Str) (i : Fin n) :
    lookup (tup [unary i.val,tup (List.ofFn f)]) = f i := by
  rw [h (List.ofFn f) i.val (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

/-- One bounded-stack table lookup retrieves the original capped reply and
its independent preparation coins. -/
theorem lookup_polytime :
    ∃ lookup : Str → Str, PolyTimeComputable lookup ∧
      ∀ (B : RSPPreparedSourceAdvice S κ L cap) (axes : Fin 9 → Axis) (labels : Qubits 9),
        lookup (tup [unary (index (axes,labels)).val,B.word]) = B.row axes labels := by
  obtain ⟨lookup,hLookup,hSpec⟩ := unaryTupleLookup_polytime
  refine ⟨lookup,hLookup,?_⟩
  intro B axes labels
  exact (cvqcPrivate15_lookup_ofFn lookup hSpec (fun k => let p := index.symm k; B.row p.1 p.2) _).trans
    (congrArg (fun p => B.row p.1 p.2) (Equiv.symm_apply_apply index (axes,labels)))

end RSPPreparedSourceAdvice

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagEdgeCount


set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Classical

variable (r : ℕ) [NeZero r]

/-- The original scheduled edges which retain both ideal source inputs. -/
abbrev RSPCheckedTagEdge (S : Finset (RSPTagVertex r)) :=
  {e : RSPTagEdge r // e.1 ∉ S ∧ rspTagForward r e.2 e.1 ∉ S}

/-- Every retained edge has its own pair of physical tag ports. -/
noncomputable def rspCheckedTagEdgeOrder (S : Finset (RSPTagVertex r)) :
    Fin (Fintype.card (RSPCheckedTagEdge r S)) ≃ RSPCheckedTagEdge r S :=
  (Fintype.equivFin _).symm

private theorem cvqcPrivate16_rspTagSchedule_eq_map :
    (mggGraph r).edges = (Finset.univ : Finset (RSPTagEdge r)).val.map
      (fun e => s(e.1, rspTagForward r e.2 e.1)) := by
  rw [rspTagSchedule_eq_mggGraph, ← Finset.univ_product_univ, Finset.product_val]
  change _ = Multiset.map _ (Multiset.product _ _)
  simp only [Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  congr 1

/-- Counts checked orientation disagreements using actual scheduled edges, so
parallel graph edges retain their multiplicity. -/
theorem rspCheckedTagEdge_disagreements (S : Finset (RSPTagVertex r)) (b : RSPTagVertex r → Bool) :
    (Finset.univ.filter fun i =>
      let e := ((rspCheckedTagEdgeOrder r S) i).val
      b e.1 ≠ b (rspTagForward r e.2 e.1)).card = (mggGraph r).disagreements S b := by
  classical
  let p (e : RSPTagEdge r) := e.1 ∉ S ∧ rspTagForward r e.2 e.1 ∉ S ∧ b e.1 ≠ b (rspTagForward r e.2 e.1)
  have hCount : (mggGraph r).disagreements S b = (Finset.univ.filter p).card := by
    unfold Multigraph.disagreements
    rw [cvqcPrivate16_rspTagSchedule_eq_map, Multiset.filter_map, Multiset.card_map]
    change (Finset.filter _ (Finset.univ : Finset (RSPTagEdge r))).card = _
    congr 1
    ext e
    simp [p, and_assoc, bne_iff_ne]
  rw [hCount]
  let E := rspCheckedTagEdgeOrder r S
  apply Finset.card_bij (fun i _ => (E i).val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E i).property.1,
      (E i).property.2, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact E.injective (Subtype.ext h)
  · intro e he
    have hp := (Finset.mem_filter.mp he).2
    let a : RSPCheckedTagEdge r S := ⟨e, hp.1, hp.2.1⟩
    refine ⟨E.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change b (E (E.symm a)).val.1 ≠
        b (rspTagForward r (E (E.symm a)).val.2 (E (E.symm a)).val.1)
      rw [Equiv.apply_symm_apply]
      exact hp.2.2
    · exact congrArg Subtype.val (E.apply_symm_apply a)

/-- The actual graph used by the tag verifier has the paper's expansion bound. -/
theorem rspTagGraph_expands : (mggGraph r).HasEdgeExpansion ((8-5*Real.sqrt 2)/2) := by
  intro A hA
  apply VerifiedMilestones.lemma_3_15
  simpa [Fintype.card_prod, ZMod.card, pow_two] using hA

/-- Each of the four forward maps contributes one source and one destination
incidence at a vertex, including both incidences when a loop occurs. -/
theorem rspTagGraph_degree (v : RSPTagVertex r) : (mggGraph r).degree v = 8 := by
  classical
  unfold Multigraph.degree
  rw [cvqcPrivate16_rspTagSchedule_eq_map, Multiset.map_map]
  change (∑ e : RSPTagEdge r,
      if s(e.1, rspTagForward r e.2 e.1) = s(v,v) then 2
      else if v ∈ s(e.1, rspTagForward r e.2 e.1) then 1 else 0) = 8
  have hCount (u w : RSPTagVertex r) :
      (if s(u,w) = s(v,v) then 2 else if v ∈ s(u,w) then 1 else 0) =
        (if u = v then 1 else 0) + (if w = v then 1 else 0) := by
    by_cases h₁ : u = v <;> by_cases h₂ : w = v <;>
      simp [eq_comm (a := v), h₁, h₂, Sym2.mem_iff]
  simp only [hCount, Finset.sum_add_distrib]
  have hLeft : (∑ u : RSPTagVertex r, ∑ _ : Fin 4, if u = v then (1 : ℕ) else 0) = 4 := by
    rw [Finset.sum_comm]
    simp
  have hRight : (∑ u : RSPTagVertex r, ∑ i : Fin 4,
      if rspTagForward r i u = v then (1 : ℕ) else 0) = 4 := by
    rw [Finset.sum_comm]
    have hOne (i : Fin 4) : (∑ u : RSPTagVertex r, if rspTagForward r i u = v then (1 : ℕ) else 0) = 1 := by
      rw [Equiv.sum_comp (rspTagForward r i) (fun u => if u = v then (1 : ℕ) else 0)]
      simp
    simp [hOne]
  have hOutgoing : (∑ e : RSPTagEdge r, if e.1 = v then (1 : ℕ) else 0) = 4 :=
    (Fintype.sum_prod_type _).trans hLeft
  have hIncoming : (∑ e : RSPTagEdge r, if rspTagForward r e.2 e.1 = v then (1 : ℕ) else 0) = 4 :=
    (Fintype.sum_prod_type _).trans hRight
  rw [hOutgoing, hIncoming]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagCheckedPorts


set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Classical

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

/-- The checked subset uses the exact original physical incidence locations.
Its complement includes both the unchecked ideal tags and all defect tags. -/
noncomputable def rspCheckedTagPort :
    (Fin (Fintype.card (RSPCheckedTagEdge r S)) × Bool) ↪ (RSPTagVertex r × Fin 8) where
  toFun p := rspTagPort r (((rspCheckedTagEdgeOrder r S) p.1).val, p.2)
  inj' := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((rspTagPort r).injective h)
    exact Prod.ext ((rspCheckedTagEdgeOrder r S).injective (Subtype.ext h₁)) h₂

private def cvqcPrivate17_pairedTagBits {N : ℕ} : (Fin N × Bool → Bool) ≃ (Fin N → Bool × Bool) where
  toFun u k := (u (k,false), u (k,true))
  invFun u p := bif p.2 then (u p.1).2 else (u p.1).1
  left_inv u := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv u := by rfl

/-- The physical assignment on each original tag port, partitioned into the
checked pairs with their original endpoints and the untouched tag reference. -/
noncomputable def rspCheckedTagBasis : (RSPTagVertex r × Fin 8 → Bool) ≃
    TagPairs (Fintype.card (RSPCheckedTagEdge r S)) ×
      ({p : RSPTagVertex r × Fin 8 // p ∉ Set.range (rspCheckedTagPort r S)} → Bool) :=
  let port := rspCheckedTagPort r S
  let split := Equiv.piEquivPiSubtypeProd (fun p => p ∈ Set.range port) (fun _ => Bool)
  let range := Equiv.ofInjective port port.injective
  let checked := (Equiv.piCongrLeft (fun _ => Bool) range.symm).trans
    (cvqcPrivate17_pairedTagBits.trans (tagPairsCoordinates _).symm)
  split.trans (checked.prodCongr (Equiv.refl _))

/-- No physical port changes, including ports of parallel edges and loops. -/
theorem rspCheckedTagBasis_at (u : RSPTagVertex r × Fin 8 → Bool)
    (i : Fin (Fintype.card (RSPCheckedTagEdge r S))) :
    tagPairsCoordinates (Fintype.card (RSPCheckedTagEdge r S)) (rspCheckedTagBasis r S u).1 i =
      (u (rspCheckedTagPort r S (i,false)), u (rspCheckedTagPort r S (i,true))) := by
  simp only [rspCheckedTagBasis, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.piEquivPiSubtypeProd_apply, Prod.map_fst, Equiv.apply_symm_apply]
  simp [cvqcPrivate17_pairedTagBits, Equiv.piCongrLeft_apply_eq_cast]

theorem rspCheckedTagBasis_rest (u : RSPTagVertex r × Fin 8 → Bool)
    (p : {p : RSPTagVertex r × Fin 8 // p ∉ Set.range (rspCheckedTagPort r S)}) :
    (rspCheckedTagBasis r S u).2 p = u p.val := rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCheckedTagAssignments


set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Classical

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

private abbrev cvqcPrivate18_TagPort := RSPTagVertex r × Fin 8
private abbrev cvqcPrivate18_CheckedIndex := Fin (Fintype.card (RSPCheckedTagEdge r S))
private abbrev cvqcPrivate18_UncheckedPort := {p : cvqcPrivate18_TagPort r // p ∉ Set.range (rspCheckedTagPort r S)}

private def cvqcPrivate18_pairedCoordinates (I A : Type*) : (I × Bool → A) ≃ (I → A × A) where
  toFun x i := (x (i,false),x (i,true))
  invFun x ib := bif ib.2 then (x ib.1).2 else (x ib.1).1
  left_inv x := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv x := by rfl

/-- Partition the actual independent private tag-label table into the
checked pair records and the fixed unchecked records. The ordering is
the verifier's original incidence chart, including repeated edges. -/
noncomputable def rspCheckedTagAssignments :
    (cvqcPrivate18_TagPort r → Axis × Bool) ≃ ((cvqcPrivate18_CheckedIndex r S → RSPTagPairLabel) × (cvqcPrivate18_UncheckedPort r S → Axis × Bool)) :=
  let port := rspCheckedTagPort r S
  let split := Equiv.piEquivPiSubtypeProd (fun p => p ∈ Set.range port) (fun _ => Axis × Bool)
  let range := Equiv.ofInjective port port.injective
  let checked := (Equiv.piCongrLeft (fun _ => Axis × Bool) range.symm).trans (cvqcPrivate18_pairedCoordinates _ _)
  split.trans (checked.prodCongr (Equiv.refl _))

theorem rspCheckedTagAssignments_pair (a : cvqcPrivate18_TagPort r → Axis × Bool) (i : cvqcPrivate18_CheckedIndex r S) :
    (rspCheckedTagAssignments r S a).1 i =
      (a (rspCheckedTagPort r S (i,false)),a (rspCheckedTagPort r S (i,true))) := by
  simp only [rspCheckedTagAssignments,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.piEquivPiSubtypeProd_apply,Prod.map_fst,cvqcPrivate18_pairedCoordinates,Equiv.coe_fn_mk]
  simp [Equiv.piCongrLeft_apply_eq_cast]

theorem rspCheckedTagAssignments_unchecked (a : cvqcPrivate18_TagPort r → Axis × Bool) (p : cvqcPrivate18_UncheckedPort r S) :
    (rspCheckedTagAssignments r S a).2 p = a p.val := rfl

/-- Independently average the measured private labels while holding all
other fresh tag labels fixed at their original ports. -/
theorem rspCheckedTagAssignments_sum {Y : Type*} [AddCommMonoid Y] (f : (cvqcPrivate18_TagPort r → Axis × Bool) → Y) :
    (∑ a, f a) =
      ∑ b : cvqcPrivate18_UncheckedPort r S → Axis × Bool, ∑ a : cvqcPrivate18_CheckedIndex r S → RSPTagPairLabel,
        f ((rspCheckedTagAssignments r S).symm (a,b)) := by
  rw [← Equiv.sum_comp (rspCheckedTagAssignments r S).symm f, Fintype.sum_prod_type, Finset.sum_comm]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagCheckedBank


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest

open scoped Matrix Kronecker Classical MatrixOrder ComplexOrder

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

private abbrev cvqcPrivate19_Checked (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  Fin (Fintype.card (RSPCheckedTagEdge r S))
private abbrev cvqcPrivate19_Ports (r : ℕ) := RSPTagVertex r × Fin 8
private abbrev cvqcPrivate19_Unchecked (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  {p : cvqcPrivate19_Ports r // p ∉ Set.range (rspCheckedTagPort r S)}

@[instance_reducible] private noncomputable def cvqcPrivate19_uncheckedTagPortsFintype {I A : Type*} [Fintype A] (port : I ↪ A) :
    Fintype {p : A // p ∉ Set.range port} :=
  @Subtype.fintype _ (fun p => p ∉ Set.range port) (fun _ => Classical.propDecidable _) inferInstance

private theorem cvqcPrivate19_rspCheckedTag_product {I A : Type*} [Fintype I] [Fintype A]
    (port : I ↪ A) (f : A → ℂ) :
    letI := cvqcPrivate19_uncheckedTagPortsFintype port
    (∏ p, f p) = (∏ p : I, f (port p)) * ∏ p : {p : A // p ∉ Set.range port}, f p.val := by
  let C := {p : A // p ∉ Set.range port}
  let _ := cvqcPrivate19_uncheckedTagPortsFintype port
  let E : I ⊕ C ≃ A := ((Equiv.ofInjective port port.injective).sumCongr (Equiv.refl C)).trans
    (Equiv.sumCompl (fun p => p ∈ Set.range port))
  have h := (Equiv.prod_comp E f).symm
  rw [Fintype.prod_sum_type] at h
  exact h

/-- The checked input includes its independent uniform private label
probability. Each untouched port retains its fixed physical matrix. -/
noncomputable def checkedTagSite {I A : Type*} (port : I ↪ A)
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ)
    (p : A) : Matrix Bool Bool ℂ :=
  @dite _ (p ∈ Set.range port) (Classical.propDecidable _)
    (fun _ => (1/10 : ℂ) • orientedSourceTagState (b p) (a p)) (fun hp => U ⟨p,hp⟩)

noncomputable def checkedTagSiteProduct {I A : Type*} [Fintype A] (port : I ↪ A)
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) :
    Matrix (A → Bool) (A → Bool) ℂ :=
  Matrix.of fun x y => ∏ p, checkedTagSite port b a U p (x p) (y p)

noncomputable def uncheckedTagSiteProduct {I A : Type*} [Fintype A] (port : I ↪ A)
    (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) :
    Matrix ({p : A // p ∉ Set.range port} → Bool) ({p : A // p ∉ Set.range port} → Bool) ℂ :=
  letI := cvqcPrivate19_uncheckedTagPortsFintype port
  Matrix.of fun x y => ∏ p, U p (x p) (y p)

theorem tagSiteProduct_nonneg {I : Type*} [Fintype I]
    (U : I → Matrix Bool Bool ℂ) (hU : ∀ i, 0 ≤ U i) :
    0 ≤ (Matrix.of fun x y : I → Bool => ∏ i, U i (x i) (y i)) := by
  choose K hK using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hU i)
  let T : Matrix (I → Bool) (I → Bool) ℂ := Matrix.of fun x y => ∏ i, K i (x i) (y i)
  have hProduct : (Matrix.of fun x y : I → Bool => ∏ i, U i (x i) (y i)) = Tᴴ * T := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, T, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (z : Bool) => star (K i z (x i)) * K i z (y i))]
    apply Finset.prod_congr rfl
    intro i _
    exact congrFun (congrFun (hK i) (x i)) (y i)
  rw [hProduct]
  exact (Matrix.posSemidef_conjTranspose_mul_self T).nonneg

theorem uncheckedTagSiteProduct_nonneg {I A : Type*} [Fintype A] (port : I ↪ A)
    (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) (hU : ∀ i, 0 ≤ U i) :
    0 ≤ uncheckedTagSiteProduct port U :=
  @tagSiteProduct_nonneg _ (cvqcPrivate19_uncheckedTagPortsFintype port) U hU

noncomputable def checkedTagPairProduct {A : Type*} (n : ℕ) (port : Fin n × Bool ↪ A)
    (b : A → Bool) (a : A → Axis × Bool) : Matrix (TagPairs n) (TagPairs n) ℂ :=
  tagTensor n fun i => rspTagPairInput (b (port (i,false))) (b (port (i,true))) (a (port (i,false)),a (port (i,true)))

/-- Product of the physical tag states restricted to the chosen pair
coordinates, with every other supplied tag retained in its own chart. -/
def tagBankFactorization {A : Type*} [Fintype A] (n : ℕ) (port : Fin n × Bool ↪ A)
    (E : (A → Bool) ≃ TagPairs n × ({p : A // p ∉ Set.range port} → Bool))
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) : Prop :=
    (checkedTagSiteProduct port b a U).submatrix E.symm E.symm =
      checkedTagPairProduct n port b a ⊗ₖ uncheckedTagSiteProduct port U

private theorem cvqcPrivate19_tagBank_input_factor {A : Type*} [Fintype A] (n : ℕ) (port : Fin n × Bool ↪ A)
    (E : (A → Bool) ≃ TagPairs n × ({p : A // p ∉ Set.range port} → Bool))
    (hPair : ∀ u i, tagPairsCoordinates n (E u).1 i = (u (port (i,false)),u (port (i,true))))
    (hRest : ∀ u (p : {p : A // p ∉ Set.range port}), (E u).2 p = u p.val)
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) :
    tagBankFactorization n port E b a U := by
  unfold tagBankFactorization checkedTagSiteProduct checkedTagPairProduct uncheckedTagSiteProduct
  ext ⟨x,u⟩ ⟨y,w⟩
  let p := E.symm (x,u)
  let q := E.symm (y,w)
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.of_apply]
  rw [cvqcPrivate19_rspCheckedTag_product port, Fintype.prod_prod_type, tagTensor_apply]
  have hp : E p = (x,u) := E.apply_symm_apply _
  have hq : E q = (y,w) := E.apply_symm_apply _
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hx := hPair p i
    have hy := hPair q i
    rw [hp] at hx
    rw [hq] at hy
    rw [Fintype.prod_bool, hx, hy]
    have hSite (j : Bool) : checkedTagSite port b a U (port (i,j)) = (1 / 10 : ℂ) •
        orientedSourceTagState (b (port (i,j))) (a (port (i,j))) := dif_pos ⟨(i,j),rfl⟩
    rw [hSite true, hSite false]
    simp only [rspTagPairInput, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    ring
  · apply Finset.prod_congr rfl
    intro i _
    have hx := hRest p i
    have hy := hRest q i
    rw [hp] at hx
    rw [hq] at hy
    change checkedTagSite port b a U i.val (p i.val) (q i.val) = U i (u i) (w i)
    rw [← hx, ← hy]
    exact congrFun (congrFun (dif_neg i.property) (u i)) (w i)

/-- The independent uniform private labels of the measured ideal pairs
have exactly their original physical matrix entries, after reindexing
only their original ports away from the remaining tag reference. -/
theorem rspCheckedTagBasis_factor (b : RSPTagVertex r → Bool) (a : cvqcPrivate19_Ports r → Axis × Bool)
    (U : cvqcPrivate19_Unchecked r S → Matrix Bool Bool ℂ) :
    tagBankFactorization (Fintype.card (RSPCheckedTagEdge r S)) (rspCheckedTagPort r S)
      (rspCheckedTagBasis r S) (fun p => b p.1) a U :=
  cvqcPrivate19_tagBank_input_factor (Fintype.card (RSPCheckedTagEdge r S)) (rspCheckedTagPort r S)
    (rspCheckedTagBasis r S) (rspCheckedTagBasis_at r S) (rspCheckedTagBasis_rest r S) (fun p => b p.1) a U

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagPhysicalHistory


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

noncomputable section

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

/-- One fixed complete public history. The test can run the entire original
source and continuation with this history's raw responses fixed. It can act on
untested ideal ports and all other work registers through the reference. -/
structure RSPTagPhysicalHistory (R : Type*) [Fintype R] where
  orientation : RSPTagVertex r → Bool
  report : Str
  log : (Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel) → RSPAttemptLog
  labels_at : ∀ a i, let e := ((rspCheckedTagEdgeOrder r S) i).val
    rspTagPrivateLabel r (log a) (rspTagPort r (e, false)) = (a i).1 ∧
    rspTagPrivateLabel r (log a) (rspTagPort r (e, true)) = (a i).2
  reference : Matrix R R ℂ
  reference_nonneg : 0 ≤ reference
  test : Matrix (TagPairs (Fintype.card (RSPCheckedTagEdge r S)) × R)
    (TagPairs (Fintype.card (RSPCheckedTagEdge r S)) × R) ℂ →ₗ[ℝ] ℝ
  test_monotone : Monotone test

namespace RSPTagPhysicalHistory

variable {r S} {R : Type*} [Fintype R]

private abbrev cvqcPrivate20_pairCount (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  Fintype.card (RSPCheckedTagEdge r S)

private abbrev cvqcPrivate20_edge (i : Fin (cvqcPrivate20_pairCount r S)) := ((rspCheckedTagEdgeOrder r S) i).val
private abbrev cvqcPrivate20_left (h : RSPTagPhysicalHistory r S R) (i : Fin (cvqcPrivate20_pairCount r S)) :=
  h.orientation (cvqcPrivate20_edge i).1
private abbrev cvqcPrivate20_right (h : RSPTagPhysicalHistory r S R) (i : Fin (cvqcPrivate20_pairCount r S)) :=
  h.orientation (rspTagForward r (cvqcPrivate20_edge i).2 (cvqcPrivate20_edge i).1)
private abbrev cvqcPrivate20_bitX (h : RSPTagPhysicalHistory r S R) (i : Fin (cvqcPrivate20_pairCount r S)) :=
  h.report.getD (rspTagEdgeReportIndex r (cvqcPrivate20_edge i)) false
private abbrev cvqcPrivate20_bitZ (h : RSPTagPhysicalHistory r S R) (i : Fin (cvqcPrivate20_pairCount r S)) :=
  h.report.getD (rspTagEdgeReportIndex r (cvqcPrivate20_edge i)+1) false

/-- The unnormalized input tensor for the independent ideal tag labels on the
checked original incidences. Each pair includes its uniform probability. -/
noncomputable def input (h : RSPTagPhysicalHistory r S R)
    (a : Fin (cvqcPrivate20_pairCount r S) → RSPTagPairLabel) :
    Matrix (TagPairs (cvqcPrivate20_pairCount r S)) (TagPairs (cvqcPrivate20_pairCount r S)) ℂ :=
  tagTensor _ fun i => rspTagPairInput (cvqcPrivate20_left h i) (cvqcPrivate20_right h i) (a i)

private theorem cvqcPrivate20_mass_nonneg (h : RSPTagPhysicalHistory r S R)
    (a : Fin (cvqcPrivate20_pairCount r S) → RSPTagPairLabel) : 0 ≤ h.test (h.input a ⊗ₖ h.reference) := by
  have hInput : 0 ≤ h.input a := tagTensor_nonneg _ _ fun i =>
    rspTagPairInput_nonneg (cvqcPrivate20_left h i) (cvqcPrivate20_right h i) (a i)
  have hK := (Matrix.nonneg_iff_posSemidef.mp hInput).kronecker
    (Matrix.nonneg_iff_posSemidef.mp h.reference_nonneg)
  calc
    0 = h.test 0 := (map_zero h.test).symm
    _ ≤ h.test (h.input a ⊗ₖ h.reference) := h.test_monotone hK.nonneg

noncomputable def accepted (h : RSPTagPhysicalHistory r S R) : ℝ :=
  ∑ a, if rspTagReplyAccepted r (h.log a) h.report then h.test (h.input a ⊗ₖ h.reference) else 0

noncomputable def total (h : RSPTagPhysicalHistory r S R) : ℝ :=
  ∑ a, h.test (h.input a ⊗ₖ h.reference)

theorem total_nonneg (h : RSPTagPhysicalHistory r S R) : 0 ≤ h.total :=
  Finset.sum_nonneg fun a _ => h.cvqcPrivate20_mass_nonneg a

private def cvqcPrivate20_edgePass (h : RSPTagPhysicalHistory r S R) (i : Fin (cvqcPrivate20_pairCount r S))
    (a : RSPTagPairLabel) : Bool := rspTagEdgeAccepted a.1 a.2 (cvqcPrivate20_bitX h i) (cvqcPrivate20_bitZ h i)

private theorem cvqcPrivate20_passes (h : RSPTagPhysicalHistory r S R) (a : Fin (cvqcPrivate20_pairCount r S) → RSPTagPairLabel)
    (hp : rspTagReplyAccepted r (h.log a) h.report = true) (i : Fin (cvqcPrivate20_pairCount r S)) :
    h.cvqcPrivate20_edgePass i (a i) = true := by
  have he := rspTagReplyAccepted_edge hp (cvqcPrivate20_edge i)
  dsimp only at he
  rw [(h.labels_at a i).1, (h.labels_at a i).2] at he
  exact he

private theorem cvqcPrivate20_filtered_input (h : RSPTagPhysicalHistory r S R)
    (a : Fin (cvqcPrivate20_pairCount r S) → RSPTagPairLabel) :
    tagTensor _ (fun i => if h.cvqcPrivate20_edgePass i (a i) then rspTagPairInput (cvqcPrivate20_left h i) (cvqcPrivate20_right h i) (a i) else 0) =
      if ∀ i, h.cvqcPrivate20_edgePass i (a i) = true then h.input a else 0 := by
  classical
  by_cases hp : ∀ i, h.cvqcPrivate20_edgePass i (a i) = true
  · rw [if_pos hp]
    simp only [hp, if_true, input]
  · rw [if_neg hp]
    obtain ⟨i, hi⟩ := not_forall.mp hp
    ext x y
    rw [tagTensor_apply, Matrix.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [if_neg hi, Matrix.zero_apply]

/-- The relative tag acceptance bound on the literal full-width raw report.
The retained original ports form disjoint physical pairs, and checking
additional ports incident to a designated defect only decreases the mass. -/
theorem accepted_le (h : RSPTagPhysicalHistory r S R) :
    h.accepted ≤ (24 / 25 : ℝ) ^ (mggGraph r).disagreements S h.orientation * h.total := by
  classical
  let b := cvqcPrivate20_left h
  let c := cvqcPrivate20_right h
  have hDrop : h.accepted ≤ ∑ a : Fin (cvqcPrivate20_pairCount r S) → RSPTagPairLabel,
      if ∀ i, h.cvqcPrivate20_edgePass i (a i) = true then h.test (h.input a ⊗ₖ h.reference) else 0 := by
    apply Finset.sum_le_sum
    intro a _
    by_cases hp : rspTagReplyAccepted r (h.log a) h.report = true
    · rw [if_pos hp, if_pos (h.cvqcPrivate20_passes a hp)]
    · rw [if_neg hp]
      split <;> first | exact h.cvqcPrivate20_mass_nonneg a | exact le_rfl
  have hAvg : (∑ a, h.input a) = tagPairsReference (cvqcPrivate20_pairCount r S) := by
    unfold input tagPairsReference
    rw [tagTensor_sum_independent]
    simp only [rspTagPairInput_sum]
  have hPassAvg : (∑ a : Fin (cvqcPrivate20_pairCount r S) → RSPTagPairLabel,
      if ∀ i, h.cvqcPrivate20_edgePass i (a i) = true then h.input a else 0) =
      tagPairsAccepted (cvqcPrivate20_pairCount r S) b c (cvqcPrivate20_bitX h) (cvqcPrivate20_bitZ h) sourceAxisF sourceAxisG := by
    simp_rw [← h.cvqcPrivate20_filtered_input]
    rw [tagTensor_sum_independent (cvqcPrivate20_pairCount r S) (fun i a =>
      if h.cvqcPrivate20_edgePass i a then rspTagPairInput (cvqcPrivate20_left h i) (cvqcPrivate20_right h i) a else 0)]
    unfold tagPairsAccepted
    congr 1
    funext i
    exact rspTagPairInput_pass_sum (cvqcPrivate20_left h i) (cvqcPrivate20_right h i) (cvqcPrivate20_bitX h i) (cvqcPrivate20_bitZ h i)
  have hTestPass : (∑ a : Fin (cvqcPrivate20_pairCount r S) → RSPTagPairLabel,
      if ∀ i, h.cvqcPrivate20_edgePass i (a i) = true then h.test (h.input a ⊗ₖ h.reference) else 0) =
      h.test (tagPairsAccepted (cvqcPrivate20_pairCount r S) b c (cvqcPrivate20_bitX h) (cvqcPrivate20_bitZ h) sourceAxisF sourceAxisG ⊗ₖ h.reference) := by
    rw [← hPassAvg, rspTag_sum_kronecker, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  have hTestAll : h.test (tagPairsReference (cvqcPrivate20_pairCount r S) ⊗ₖ h.reference) = h.total := by
    rw [← hAvg, rspTag_sum_kronecker, map_sum, total]
  refine hDrop.trans ?_
  rw [hTestPass, ← hTestAll, ← rspCheckedTagEdge_disagreements, ← tagEdgeFactor_prod (cvqcPrivate20_pairCount r S) b c]
  exact tagPairs_history_bound _ b c (cvqcPrivate20_bitX h) (cvqcPrivate20_bitZ h) sourceAxisF sourceAxisG
    h.reference h.reference_nonneg h.test h.test_monotone

end RSPTagPhysicalHistory

variable {X R : Type*} [Fintype R]

/-- The complete-history relative bound for the original literal Bell check.
All other tests and weights may depend on the history and the copied flags. -/
theorem rspTagPhysicalHistory_weighted (H : X → RSPTagPhysicalHistory r S R)
    (α t : ℝ) (hα : 0 ≤ α) (hG : (mggGraph r).HasEdgeExpansion α)
    (hDegree : ∀ v, (mggGraph r).degree v ≤ 8)
    (histories : Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ histories.filter (fun x => t ≤ tagMinority S (H x).orientation), w x * (H x).accepted) ≤
      (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ x ∈ histories, w x * (H x).total :=
  weighted_tag_relative_bound (mggGraph r) S α t hα hG hDegree histories
    (fun x => (H x).orientation) w (fun x => (H x).accepted) (fun x => (H x).total) hw
    (fun x => (H x).total_nonneg) (fun x => (H x).accepted_le)

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPLoggedTagChecks


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The post-source test takes the final trusted counters, protected tag
table, and measured Bell word as input. -/
def rspLoggedTagInput (C₀ d K r : ℕ) [NeZero r] (log : RSPAttemptLog) (raw : Str) : Str :=
  tup [tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins],
    tup [unary r,rspTagPrivateTable r (rspTagPrivateLabel r log),raw]]

/-- The source score and tag replay require only the grouped records and
the actual Bell reply, so the program uses no challenge decryption. -/
theorem rspLoggedTagChecks_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d K r : ℕ) [NeZero r] (log : RSPAttemptLog) (raw : Str),
        f (rspLoggedTagInput C₀ d K r log raw) =
          unary (rspAttemptChecks C₀ d K log && rspTagReplyAccepted r log raw).toNat := by
  obtain ⟨score,hScore,hs⟩ := rspLoggedAttemptChecks_polytime
  obtain ⟨tags,hTags,ht⟩ := rspTagPrivateTableAccept_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨prod,hProd,hp⟩ := mul (argument (0 : Fin 2)) (argument 1)
  let args (w : Str) := tup [score (field 0 w),tags (field 1 w)]
  refine ⟨prod ∘ args,hProd.comp ((hScore.comp (hField 0)).tup2 (hTags.comp (hField 1))),?_⟩
  intro C₀ d K r hz log raw
  let w := rspLoggedTagInput C₀ d K r log raw
  let count := tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins]
  let table := tup [unary r,rspTagPrivateTable r (rspTagPrivateLabel r log),raw]
  have hCount : field 0 w = count := hF 0 ![count,table]
  have hTable : field 1 w = table := hF 1 ![count,table]
  have hTag := ht r (rspTagPrivateLabel r log) raw
  rw [← rspTagReplyAccepted_eq_tableDecision] at hTag
  change prod (args w) = _
  unfold args
  rw [hCount,hTable,show score count = _ from hs C₀ d K log,show tags table = _ from hTag]
  change prod (input (![(_ : ℕ),(_ : ℕ)] : Fin 2 → ℕ)) = _
  rw [hp]
  have hBool (a b : Bool) : a.toNat*b.toNat = (a && b).toNat := by cases a <;> cases b <;> rfl
  exact congrArg unary (hBool (rspAttemptChecks C₀ d K log) (rspTagReplyAccepted r log raw))

end QSampVerif.HNTest

end


