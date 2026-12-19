-- Prove2me | Definitions.hex_b9.hex_15.Def_CVQC_GraphState_86d3c3b5c8
-- name    : CVQC_GraphState_86d3c3b5c8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:47:24.470417+00:00
-- url     : https://prove2.me/theorems/b9152947-2fe2-5fba-8557-8afc8617d5d2
-- title:
--   Pristine Rank Comparison
-- statement:
--   - **Pristine Rank Comparison.** The original signed source payoff has one uniform range bound over every later private tape, before any rounding of the preparation ranks.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativePristineRankComparison](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankComparison.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankComparison.lean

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

import Definitions.hex_91.hex_b6.Def_CVQC_GraphState_62cbf6787a
import Definitions.hex_21.hex_39.Def_CVQC_GraphState_d7dbc0fe53



set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript RealCompilerLayout
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolRosterPlansFromTape protocolScale protocolPreparationGeometry
  protocolNativePristineLowValue protocolGroupedSourceEffect

private noncomputable def pristineRangeConstant : ℝ :=
  4*(1+2*canonicalPreparationConstant)+7

private theorem one_le_pristineRangeConstant : 1 ≤ pristineRangeConstant := by
  have hC : 0 ≤ canonicalPreparationConstant := by
    unfold canonicalPreparationConstant
    exact mul_nonneg (pow_nonneg (by norm_num) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  unfold pristineRangeConstant
  linarith only [hC]

private noncomputable def protocolPristineTailRange (lam : ℕ) (C : TargetCircuit) : ℝ :=
  let μ := protocolScale lam C.encode.length
  let p := protocolPreparationPublicSetup lam C
  pristineRangeConstant*(1+63*((p.side*p.side : ℕ) : ℝ))^(8*μ)

private theorem protocolPristineTailRange_pos (lam : ℕ) (C : TargetCircuit) : 0 < protocolPristineTailRange lam C := by
  unfold protocolPristineTailRange
  exact mul_pos (zero_lt_one.trans_le one_le_pristineRangeConstant) (pow_pos (by positivity) _)

/-- The original signed source payoff has one uniform range bound over
every later private tape, before any rounding of the preparation ranks. -/
theorem protocolNativePristineSourceTailValue_range_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (q : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C) →
      ∀ (width : ℕ) (later : Str) (weight : Qubits width → ℝ), (∀ o, 0 ≤ weight o ∧ weight o ≤ 1) →
        |protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width later weight| ≤
          protocolPristineTailRange lam C := by
  have hReference := reference.fixedCode_length _ (reference.code_fits_of_jointSize hRef)
  obtain ⟨bellThreshold,hBell⟩ := protocolNativePristineLowWindow_eventually
    hS hη hSecurity hFrontPPT hFront hProj hSuffix hPrior hCap hNext reference hReference q
  obtain ⟨correctThreshold,hCorrect⟩ := protocolPreparationError_eventually_with_finish (V := front)
    η (fun μ => (hη μ).le)
    (fun budget loss => by
      obtain ⟨threshold,hSecure⟩ := hSecurity budget loss
      exact ⟨threshold,fun μ hμ => (hSecure μ hμ).2⟩) hFrontPPT hFront
  refine ⟨max bellThreshold correctThreshold,?_⟩
  intro lam C hLam P hP hRounds width later weight hWeight
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let earlier := List.replicate (protocolNativeSourceCoinWidth S b lam C) false
  let tape := earlier++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let hValid : p.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let choose (s : Str) := nativeOutputWord width (some s)
  let payoff (tail : Str) := protocolNativePristineLowValue (S := S) P p N hValid.2.2.2.2 reference
    (fun _ => 0) (fun _ => default) (protocolGroupedSourceEffect S p V x P choose weight tail)
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hSizes := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hN : N = protocolPreparationPublicAttempts lam C := hSizes.2.symm
  have hSourceWidth : N*rspAttemptCoinWidth S p.security p.depth p.bits =
      protocolNativeSourceCoinWidth S b lam C := by
    rw [hN]
    rfl
  have hEarlier : earlier.length = protocolNativeSourceCoinWidth S b lam C := List.length_replicate
  have hDrop : tape.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later :=
    (congrArg (fun n => tape.drop n) (hSourceWidth.trans hEarlier.symm)).trans (List.drop_left ..)
  have hTime := hCorrect lam C ((le_max_right _ _).trans hLam)
  obtain ⟨advice⟩ := protocolNativeSourcePreparedAdvice hFront hCap lam C (η μ) hTime.2.1 hTime.1
  have hLiteral := hBell lam C tape ((le_max_left _ _).trans hLam) P hP p rfl advice choose weight hWeight hRounds
  have hBound : |payoff (tape.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits))| ≤
      pristineRangeConstant*(1+63*(p.modes.length : ℝ))^p.defect :=
    hLiteral.2.1.trans_eq (by unfold pristineRangeConstant; ring)
  have hK : p.modes.length = (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side :=
    hValid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSizes.1.symm)
  have hDefect : p.defect = 8*μ := rfl
  rw [hK,hDefect] at hBound
  exact (congrArg (fun tail => |payoff tail|) hDrop.symm).trans_le hBound

/-- The measured collision allowance on the rounded private priority
words remains exponentially small after applying the full signed range. -/
private theorem protocolPristineRankCollision_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam →
      let μ := protocolScale lam C.encode.length
      2*protocolPristineTailRange lam C*((protocolPreparationJobs lam C).length+1)*
        ((2 : ℝ)^protocolCoinPrecision μ)⁻¹ ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨B,hB,hCounts⟩ := protocolNativeCounts_le_exp hFront hV hFit hClock
  let R := ⌈pristineRangeConstant⌉₊
  let rate := B+3*(R : ℝ)
  have hR : pristineRangeConstant ≤ R := Nat.le_ceil _
  have hR1 : (1 : ℝ) ≤ R := one_le_pristineRangeConstant.trans hR
  obtain ⟨threshold,hDecay⟩ := nativeSourceLowRoundingBudget_eventually rate (add_nonneg hB (by positivity))
  refine ⟨threshold,?_⟩
  intro lam C hLam μ
  let p := protocolPreparationPublicSetup lam C
  let K := p.side*p.side
  let J := (protocolPreparationJobs lam C).length
  let N := R*(K+J+1)
  obtain ⟨_,hK,hCount⟩ := hCounts lam C
  have hμ : 1 ≤ μ := by unfold μ protocolScale; omega
  have hμLam : lam ≤ μ := by unfold μ protocolScale; omega
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hJ : (J : ℝ) ≤ Real.exp (B*μ) :=
    le_trans (by
      change (J : ℝ) ≤ 2*J+(protocolNativeCheckedBitCap lam C : ℝ)
      linarith only [Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) (protocolNativeCheckedBitCap lam C)]) hCount
  have hOne : (1 : ℝ) ≤ Real.exp (B*μ) := Real.one_le_exp_iff.mpr (mul_nonneg hB (Nat.cast_nonneg _))
  have hN : (N : ℝ) ≤ Real.exp (rate*μ) := by
    have hFactor : (3 : ℝ)*R ≤ Real.exp (3*(R : ℝ)*μ) := by
      nlinarith only [Real.add_one_le_exp (3*(R : ℝ)*μ),
        mul_nonneg (le_trans zero_le_one hR1) (sub_nonneg.mpr hμR)]
    rw [show rate*(μ : ℝ) = B*μ+3*(R : ℝ)*μ by unfold rate; ring,Real.exp_add, mul_comm]
    calc
      _ = (R : ℝ)*((K : ℝ)+J+1) := by simp only [N,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      _ ≤ (R : ℝ)*(3*Real.exp (B*μ)) := mul_le_mul_of_nonneg_left
        (by linarith only [hK,hJ,hOne]) (Nat.cast_nonneg _)
      _ = (3*(R : ℝ))*Real.exp (B*μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hFactor (Real.exp_nonneg _)
  have hRN : 1 ≤ R := by exact_mod_cast hR1
  have hKN : K ≤ N := by
    exact le_trans (by omega : K ≤ K+J+1) (Nat.le_mul_of_pos_left _ hRN)
  have hBudget := hDecay μ K N (hLam.trans hμLam) hμ hKN hN
  have hTail : pristineRangeConstant*((J : ℝ)+1) ≤ (N : ℝ) := by
    simp only [N,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right hR (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α := ℝ) K]) (Nat.cast_nonneg _))
  change 2*(pristineRangeConstant*(1+63*(K : ℝ))^(8*μ))*((J : ℝ)+1)*
    ((2 : ℝ)^protocolCoinPrecision μ)⁻¹ ≤ _
  rw [show 2*(pristineRangeConstant*(1+63*(K : ℝ))^(8*μ))*((J : ℝ)+1) =
    (2*(1+63*(K : ℝ))^(8*μ))*(pristineRangeConstant*((J : ℝ)+1)) by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTail (by positivity)) (by positivity)).trans ?_
  simpa only [div_eq_mul_inv,mul_right_comm (2 : ℝ)] using hBudget

/-- A centered estimate on the common exact-rank output supplies the
original signed-output bound. The rounded priorities are charged once
to the source comparison. -/
theorem protocolNativeSignedOutputBound_of_pristineRankCentered {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true)
    (hFrontPPT : front.IsPPT) (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hCap : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hClock : ∀ lam C, let x := commonInput lam C
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hWidth : ∀ lam C tape tr z, V.output (V.view (commonInput lam C) tape tr) = some z →
      z.length = (targetTerminalWires lam C).length)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η)
    (hCentered : ∀ q : Polynomial ℕ, ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let p := protocolPreparationPublicSetup lam C
      let K := p.side*p.side
      let J := (protocolPreparationJobs lam C).length
      let M := protocolNativeCheckedBitCap lam C
      let d := 8*μ
      let t := 256*d
      let compiled := compiledTargetCircuit lam C
      let Y := protocolNativePristineRankReadout S b V suffix offset family lam C P reference compiled.outW.length
      acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤
        4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
          nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)) :
    ProtocolNativeSignedOutputBound V (8*(1+2*canonicalPreparationConstant)+12) := by
  refine protocolNativeSignedOutputBound_of_commonResidual V (8*(1+2*canonicalPreparationConstant)+12) ?_
  intro q
  obtain ⟨sourceThreshold,hSource⟩ := protocolNativePristineSourceTest_eventually hS hFront hProj hSuffix hPost
    hFrontPPT hV hCap hCoin hPrior hNext reference hRef hη hSecurity q q
  obtain ⟨rangeThreshold,hRange⟩ := protocolNativePristineSourceTailValue_range_eventually
    hS hFront hProj hSuffix hFrontPPT hCap hPrior hNext reference hRef hη hSecurity q
  obtain ⟨coinThreshold,hCoins⟩ := protocolPristineRankCollision_eventually hFront hV hFit hClock
  obtain ⟨centerThreshold,hCenter⟩ := hCentered q
  refine ⟨max (max sourceThreshold rangeThreshold) (max coinThreshold centerThreshold),?_⟩
  intro lam C hLam hC P hP μ p K J M d t compiled actual εsrc
  let x := commonInput lam C
  let width := compiled.outW.length
  let original := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width
  let ranked := protocolNativePristineRankReadout S b V suffix offset family lam C P reference width
  let value (Y : Qubits width → ℂ) := finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)
  have hClockAt : V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C := hClock lam C
  have hRounds : front.rounds x ≤ V.rounds x :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_eq hClockAt.symm
  have hOut (tape : Str) (tr : Transcript) (_hLength : tr.length = V.rounds x) (z : Str)
      (hz : V.output (V.view x tape tr) = some z) : z.length = width :=
    protocolNativeAcceptedOutput_compiledWidth V hWidth lam C tape tr z hz
  have hSrc : sourceThreshold ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hLam)
  have hRng : rangeThreshold ≤ lam := (le_max_right _ _).trans ((le_max_left _ _).trans hLam)
  have hCoinTime : coinThreshold ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hLam)
  have hCenterTime : centerThreshold ≤ lam := (le_max_right _ _).trans ((le_max_right _ _).trans hLam)
  refine ⟨ranked,hCenter lam C hCenterTime hC P hP,?_⟩
  intro D hD hSize
  let real := fun s : Str => actual (some s)
  let testReal := acceptedExpectation D real
  let testOriginal := acceptedExpectation D (value original)
  let testRanked := acceptedExpectation D (value ranked)
  have hSumReal : Summable real := (outDist_hasSum V P lam C).summable.comp_injective (Option.some_injective Str)
  have hSumValue (Y : Qubits width → ℂ) : Summable (value Y) :=
    (finiteNativeOutput_hasSum (nativeOutputBits width) (fun o => (Y o).re)).summable
  have hActual : |testReal-testOriginal| ≤ (8*(1+2*canonicalPreparationConstant)+11)*Real.exp (-(μ : ℝ)) := by
    unfold testReal testOriginal
    rw [← acceptedExpectation_sub D hSumReal (hSumValue original)]
    exact hSource lam C P width hSrc hP hRounds hOut D hD.1 hSize
  have hPay (tape : Str) : |protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width tape
      (fun o => D.accept (some (nativeOutputBits width o)))| ≤ protocolPristineTailRange lam C :=
    hRange lam C hRng P hP hRounds width tape _ (fun o => D.accept_bounds (some (nativeOutputBits width o)))
  have hRounded : |testOriginal-testRanked| ≤ Real.exp (-(μ : ℝ)) :=
    (protocolNativePristineRankReadout_test_diff hFront hCoin lam C P reference width D _
      (protocolPristineTailRange_pos lam C) hPay).trans (hCoins lam C hCoinTime)
  rw [acceptedExpectation_sub D hSumReal (hSumValue ranked)]
  change |testReal-testRanked| ≤ εsrc
  rw [show testReal-testRanked = (testReal-testOriginal)+(testOriginal-testRanked) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hActual hRounded).trans_eq (by unfold εsrc; ring))

end QSampVerif.HNTest.NativeMeasurement


