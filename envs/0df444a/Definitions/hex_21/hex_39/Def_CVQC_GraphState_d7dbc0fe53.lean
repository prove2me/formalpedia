-- Prove2me | Definitions.hex_21.hex_39.Def_CVQC_GraphState_d7dbc0fe53
-- name    : CVQC_GraphState_d7dbc0fe53
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:15:19.333586+00:00
-- url     : https://prove2.me/theorems/213923d0-20f0-57ad-82fa-9a20ff831722
-- title:
--   Pristine Low Eventual
-- statement:
--   - **Pristine Low Eventual.** The actual original stopped low state, averaged over the original source tape, is exponentially close to the common consistent-orientation readout on each fixed original continuation tape.
--   - **Pristine Source Test.** The common canonical small-minority output approximates every bounded terminal test of the actual original verifier.
--   - **Pristine Ranked Source Advice.** At the original ranked source cut, the same prepared advice and actual front packet bounds apply to every private roster's mode book.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativePristineLowEventual](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLowEventual.lean), [Lem_QSampVerif_ProtocolNativePristineSourceTest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineSourceTest.lean), [Lem_QSampVerif_ProtocolNativePristineRankedSourceAdvice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedSourceAdvice.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLowEventual.lean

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

import Definitions.hex_7d.hex_b4.Def_CVQC_GraphStatePristineLowComparison
import Definitions.hex_ca.hex_ca.Def_CVQC_StatePreparation_388dd9d771
import Definitions.hex_73.hex_61.Def_CVQC_Protocol_e5b9b94fd9


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineLowEventual


set_option autoImplicit false
set_option maxRecDepth 13600
set_option maxHeartbeats 650000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] nativeSourceCanonicalLowPayoffs nativeSourceLowFamilyState protocolNativePristineLowValue
  protocolGroupedSourceEffect nativeSourceHistoryObservable protocolPreparationGeometry protocolRosterPlansFromTape protocolScale

/-- The actual original stopped low state, averaged over the original
source tape, is exponentially close to the common consistent-orientation
readout on each fixed original continuation tape. -/
theorem protocolNativePristineLowWindow_eventually
    {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η) (hFrontPPT : front.IsPPT)
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hReference : (reference.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9)
    (q : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C base, threshold ≤ lam →
    ∀ (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
    let μ := protocolScale lam C.encode.length
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    ∀ (p : RSPPublicSetup) (hp : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans),
    let hValid : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
    let K := p.modes.length
    let hK : K = p.side*p.side := hValid.2.2.2.2
    let N := rspAttemptCount p.calibration K p.defect
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ (_advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x))
      {O : Type*} [Fintype O] [DecidableEq O] (decode : Str → Option O) (weight : O → ℝ),
    (∀ o, 0 ≤ weight o ∧ weight o ≤ 1) → front.rounds x ≤ V.rounds x →
    let Setup := Fin N → RSPAttemptSetupCoins p.bits
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let ctx (θ : Setup) := rspSourceSectionCoins (S := S) (κ := p.security) (L := p.depth) θ (fun _ => default)
    let windows (θ : Setup) := rspSourceKeepWindows (rspIndexedChoice p.calibration K p.defect (ctx θ)) K N
    let request (θ : Setup) := rspIndexedRequest p.calibration p.defect p.modes (ctx θ)
    let sourceDecode := sourceFirstDecoder p.evalCode
    let choose (θ : Setup) := nativeWindowChoice reference sourceDecode (fun _ => 0)
      (nativeSourceWindowKeptAxes (windows θ) (request θ))
    let state (θ : Setup) := nativeSourceLowFamilyState P S p.security p.depth
      (Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n))) (windows θ) (fun _ => 0)
      sourceDecode (fun j _ => request θ j) (choose θ) p.defect
    let averaged := (Fintype.card Setup : ℝ)⁻¹ * (∑ θ : Setup,
      nativeSourceHistoryObservable P.n (windows θ).before.length
        (fun h => effect (nativeSourceGroupedLog K (request θ) h)) (state θ))
    let endpoint := protocolNativePristineLowValue (S := S) P p N hK reference (fun _ => 0) (fun _ => default) effect
    let constant := 4*(1+2*canonicalPreparationConstant)+6
    |averaged-endpoint| ≤ constant*Real.exp (-(μ : ℝ)) ∧
      |endpoint| ≤ (constant+1)*(1+63*(K : ℝ))^p.defect ∧
      ∀ (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily),
        T.card < p.defect → ∀ right,
          nativeSourceCanonicalPristineReferenceMass (S := S) P p N hK setupCoins (fun _ => default)
            reference (fun _ => 0) T f right ∈ Set.Icc 0 1 := by
  obtain ⟨νL,hLeft⟩ := protocolOriginalDiagnosticMoment_eventually hS hη hSecure hFrontPPT hFront reference false q
  obtain ⟨νR,hRight⟩ := protocolOriginalDiagnosticMoment_eventually hS hη hSecure hFrontPPT hFront reference true q
  obtain ⟨rate,hRate,hClock⟩ := protocolSourceClock_exp hFrontPPT hFront
  obtain ⟨νP,hPos⟩ := nativeSourceLowEndpointRoundingBudget_eventually rate hRate
  obtain ⟨νS,hSigned⟩ := nativeSourceLowRoundingBudget_eventually rate hRate
  refine ⟨max (max νL νR) (max νP νS),?_⟩
  intro lam C base hlam P hP μ x plans p hp hValid K hK N later advice O _ _ decode weight hWeight hRounds
    Setup effect ctx windows request sourceDecode choose state averaged endpoint constant
  let sideInstance : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  have hμLam : lam ≤ μ := by unfold μ protocolScale; omega
  have hμ : 1 ≤ μ := by unfold μ protocolScale; omega
  have hνP : νP ≤ μ := (le_max_left νP νS).trans ((le_max_right (max νL νR) _).trans (hlam.trans hμLam))
  have hνS : νS ≤ μ := (le_max_right νP νS).trans ((le_max_right (max νL νR) _).trans (hlam.trans hμLam))
  let pub := family lam C
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  obtain ⟨hSide',hAttempts'⟩ := protocolPreparationPublicSetup_sameSizes pub b lam C (suffix x).length plans hGeo
  have hSide : (protocolPreparationPublicSetup lam C).side = p.side :=
    hSide'.trans (congrArg RSPPublicSetup.side hp).symm
  have hAttempts : protocolPreparationPublicAttempts lam C = N :=
    hAttempts'.trans (congrArg (fun q : RSPPublicSetup => rspAttemptCount q.calibration q.modes.length q.defect) hp).symm
  have hCount : (protocolPreparationPublicSetup lam C).modes.length = K := by
    rw [(protocolPreparationPublicSetup_valid lam C).2.2.2.2,hSide]
    exact hK.symm
  have hScale := hClock lam C
  rw [hCount,hAttempts] at hScale
  let s := 2*Real.log (128*63/((p.defect : ℝ)/K))
  let δ := Real.exp (-(μ : ℝ))
  let error := (4*(1+2*canonicalPreparationConstant)+3)*δ
  have hDefect : p.defect = 8*μ := (congrArg RSPPublicSetup.defect hp).trans rfl
  have hBits : p.bits = protocolCoinPrecision μ := (congrArg RSPPublicSetup.bits hp).trans rfl
  have hSec : p.security = μ^b := (congrArg RSPPublicSetup.security hp).trans rfl
  have hDepth : p.depth = protocolSourceDepth := (congrArg RSPPublicSetup.depth hp).trans rfl
  have hC : 0 ≤ canonicalPreparationConstant := by
    unfold canonicalPreparationConstant
    exact mul_nonneg (pow_nonneg (by norm_num) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hError : 0 ≤ error := mul_nonneg (by linarith only [hC]) (Real.exp_nonneg _)
  have hd : 0 < p.defect := by rw [hDefect]; omega
  have hdK : p.defect ≤ K := hValid.2.2.1
  let baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth := fun _ => (default,fun _ => Z,fun _ => false)
  let anchor : Fin N → Fin 9 := fun _ => 0
  let pay (c : SourceCounters N K p.defect) := if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted
    then Real.exp (s*c.failures.val) else 0
  have hMoment (right : Bool) : sourceHistoryExactDiagnosticAverage (original := N*rspAttemptCoinWidth S p.security p.depth p.bits)
      p.defect (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
        p.modes p.evalCode (V.msgBound x) anchor pay) ≤ Real.exp ((101/100 : ℝ)*p.defect)+error := by
    subst p
    rw [hCap]
    cases right
    · exact hLeft lam C base ((le_max_left νL νR).trans ((le_max_left (max νL νR) _).trans hlam)) P hP anchor
    · exact hRight lam C base ((le_max_right νL νR).trans ((le_max_left (max νL νR) _).trans hlam)) P hP anchor
  have hPosErr : (2*Real.exp (s*p.defect))*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ δ := by
    unfold s
    rw [hDefect,hBits]
    exact hPos μ K N hνP hμ hScale.1 hScale.2.1 hScale.2.2
  have hSignedErr : 2*(1+63*(K : ℝ))^p.defect*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ δ := by
    have h := hSigned μ K N hνS hμ hScale.2.1 hScale.2.2
    rw [hDefect,hBits,← div_eq_mul_inv,mul_right_comm (2 : ℝ)]
    exact h
  obtain ⟨hCircuit,hPackets,_,_,_,_,hFrontClock,_,hMsgCap,_⟩ := hFront lam C base
  have hStop : 2*N+1 ≤ V.rounds x := by
    apply le_trans _ hRounds
    let original := protocolPreparationFrontSetup pub b lam C (suffix x).length plans
    let count (q : RSPPublicSetup) := rspAttemptCount q.calibration q.modes.length q.defect
    change front.rounds x = (2*count original+1)+_+_ at hFrontClock
    rw [← congrArg count hp] at hFrontClock
    change front.rounds x = (2*N+1)+_+_ at hFrontClock
    omega
  have hVCap := (congrFun hCap x).trans (hMsgCap.trans (protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo))
  have hReports : pub.reports ≤ V.msgBound x := by rw [hVCap]; unfold rspHonestMessageCap; omega
  have hNine : 9 ≤ V.msgBound x := by rw [hVCap]; unfold rspHonestMessageCap; omega
  have hCode : p.evalCode = sourceCircuit.code := (congrArg RSPPublicSetup.evalCode hp).trans (congrArg COCircuit.code hCircuit)
  have hPackets' : SourcePacketsFit S p.security p.depth pub.packetSize pub.data pub.gates pub.reports := by
    rw [hSec,hDepth]
    exact hPackets
  have hFit (θ : Setup) (tape : RSPMarkedTape K) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth) :
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ tape (fun _ => a)).message S reference
        p.calibration p.defect p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ V.msgBound x := by
    intro msg
    rw [hCode]
    exact nativeSourceMarkedMessage_report_fit hPackets' hReports reference hReference p.calibration p.defect p.modes _ i
  have hTrial : ∀ test : Qubits (p.bits+120),
      (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ V.msgBound x := by
    rw [hCap,hBits]
    exact (protocolScheduledSource_report_fit hFront lam C base).2.1
  have hRealizes (log : RSPAttemptLog) (w : Str × Transcript)
      (hw : ProtocolSourceLogRealized S p (V.msgBound x) later log w) :
      p = protocolPreparationFrontSetup pub b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1) := by
    have hb : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ (offset x).length := by
      subst p
      exact hFront.sourceCoins_le_preparationOffset lam C base
    have he := protocolRosterPlansFromTape_eq_of_drop lam C (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      (offset x).length base w.1 hb hw.2.1.symm
    exact hp.trans (congrArg (protocolPreparationFrontSetup pub b lam C (suffix x).length) he)
  have hReject (log : RSPAttemptLog) : rspAttemptChecks p.calibration p.defect K log = false → effect log = 0 :=
    protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later log
      hRounds (hPrior lam C) (hRealizes log)
  let canonical (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    nativeSourceCanonicalLowPayoffs S reference P p.calibration p.defect p.security p.depth p.modes p.evalCode anchor
      θ (fun _ => default) T f effect
  let observed (θ : Setup) := nativeSourceHistoryObservable P.n (windows θ).before.length
    (fun h => effect (nativeSourceGroupedLog K (request θ) h)) (state θ)
  let expected (θ : Setup) := ∑ j ∈ Finset.range p.defect, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) * (canonical θ T f).1
  have hRead (θ : Setup) : observed θ = expected θ :=
    @nativeSourceLowWindowObservable_zeroAnchor N p.bits P S p.security p.depth p.calibration p.defect p.modes hdK
      p.evalCode reference θ (fun _ => default) effect hReject
  have hReadAverage : (∑ θ : Setup, observed θ) = ∑ θ : Setup, expected θ :=
    Finset.sum_congr rfl fun θ _ => hRead θ
  let canonicalEndpoint := @protocolNativePristineLowValue S P p sideInstance N hK reference (fun _ => 0) (fun _ => default) effect
  let difference (x : ℝ) := |(Fintype.card Setup : ℝ)⁻¹*x-canonicalEndpoint|
  have hDifference : difference (∑ θ : Setup, observed θ) = difference (∑ θ : Setup, expected θ) :=
    congrArg difference hReadAverage
  have hBound := @protocolNativePristineLowComparison S b front V suffix setup offset config source family
    hFront hProj hSuffix hPrior hCap hNext O _ _ P decode weight hWeight
    lam C base p hp sideInstance advice pub.packetSize pub.data pub.gates pub.reports hPackets' hReports hNine hStop hRounds hK hd hdK
    reference anchor baseline hFit hTrial error δ δ hError (Real.exp_nonneg _) hMoment hPosErr hSignedErr
  have hErrorScale : Real.exp (-(315/100 : ℝ)*p.defect)+error+δ+δ ≤
      (4*(1+2*canonicalPreparationConstant)+6)*Real.exp (-(μ : ℝ)) := by
    have hdReal : (p.defect : ℝ) = 8*μ := by exact_mod_cast hDefect
    have hDecay : Real.exp (-(315/100 : ℝ)*p.defect) ≤ δ := by
      apply Real.exp_le_exp.mpr
      rw [hdReal]
      linarith only [show (0 : ℝ) ≤ μ from Nat.cast_nonneg _]
    unfold error
    have hf : (4*(1+2*canonicalPreparationConstant)+6)*Real.exp (-(μ : ℝ)) =
        (4*(1+2*canonicalPreparationConstant)+3)*δ+δ+δ+δ := by unfold δ; ring
    rw [hf]
    linarith only [hDecay]
  have hCompare : |averaged-endpoint| ≤ constant*Real.exp (-(μ : ℝ)) :=
    hDifference.trans_le (hBound.1.trans hErrorScale)
  refine ⟨hCompare,?_,hBound.2.2⟩
  have hAve : |averaged| ≤ (1+63*(K : ℝ))^p.defect :=
    (congrArg (fun x : ℝ => |(Fintype.card Setup : ℝ)⁻¹*x|) hReadAverage).trans_le hBound.2.1
  have hConstant : 0 ≤ constant := by
    dsimp only [constant]
    linarith only [hC]
  have hExp : Real.exp (-(μ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hBase : (1 : ℝ) ≤ (1+63*(K : ℝ))^p.defect :=
    one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  calc
    _ = |averaged+(endpoint-averaged)| := congrArg abs (by ring)
    _ ≤ |averaged|+|averaged-endpoint| := by
      simpa only [abs_sub_comm endpoint averaged] using abs_add_le averaged (endpoint-averaged)
    _ ≤ (1+63*(K : ℝ))^p.defect+constant := add_le_add hAve
      (hCompare.trans (mul_le_of_le_one_right hConstant hExp))
    _ ≤ (constant+1)*(1+63*(K : ℝ))^p.defect := by
      nlinarith only [mul_nonneg hConstant (sub_nonneg.mpr hBase)]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineSourceTest


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript RealCompilerLayout
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolRosterPlansFromTape protocolScale protocolPreparationGeometry protocolPreparationPublicAttempts
  protocolNativePristineLowValue nativeSourceLowFamilyState protocolGroupedSourceEffect nativeSourceHistoryObservable

private theorem cvqcPrivate2_nativeSourceTailAverage_abs_sub_le (n : ℕ) (f g : Qubits n → ℝ) (δ : ℝ)
    (h : ∀ t, |f t-g t| ≤ δ) :
    |((2 : ℝ)^n)⁻¹ * (∑ t, f t)-((2 : ℝ)^n)⁻¹ * (∑ t, g t)| ≤ δ := by
  let p := ((2 : ℝ)^n)⁻¹
  have hP : 0 ≤ p := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  change |p * (∑ t, f t)-p*(∑ t, g t)| ≤ δ
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hP]
  calc
    _ ≤ p*∑ _ : Qubits n, δ := mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)) hP
    _ = δ := by
      have hCount : (Fintype.card (Qubits n) : ℝ) = (2 : ℝ)^n := by
        simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCount,← mul_assoc]
      have hMass : p*(2 : ℝ)^n = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
      rw [hMass,one_mul]

set_option cleanup.letToHave false in
/-- The common canonical small-minority output approximates every
bounded terminal test of the actual original verifier. -/
theorem protocolNativePristineSourceTest_eventually {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true)
    (hFrontPPT : front.IsPPT) (hV : V.IsPPT) (hCap : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (qP qD : Polynomial ℕ) :
    ∃ lam₀ : ℕ, ∀ lam C (P : Prover) (width : ℕ), lam₀ ≤ lam → P.size ≤ qP.eval (lam+C.encode.length) →
      let x := commonInput lam C
      let μ := protocolScale lam C.encode.length
      front.rounds x ≤ V.rounds x →
      (∀ (tape : Str) (tr : Transcript), tr.length = V.rounds x → ∀ s : Str,
        V.output (V.view x tape tr) = some s → s.length = width) →
      let Y := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width
      let value := finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)
      ∀ D : QDistinguisher, D.inW.Nodup → D.size ≤ qD.eval (lam+C.encode.length) →
        |acceptedExpectation D (fun s => outDist V P lam C (some s)-value s)| ≤
          (8*(1+2*canonicalPreparationConstant)+11)*Real.exp (-(μ : ℝ)) := by
  have hReference := reference.fixedCode_length _ (reference.code_fits_of_jointSize hRef)
  have hSourceAvailable := protocolNativeSourceSetupAverage_eventually (S := S) (b := b) (front := front) (V := V) (family := family)
    hS hFront hSuffix hPost hFrontPPT hV hCap hPrior hNext reference hRef hη hSecurity qP qD
  let sourceThreshold := Classical.choose hSourceAvailable
  have hSource := Classical.choose_spec hSourceAvailable
  have hBellAvailable := protocolNativePristineLowWindow_eventually (S := S) (b := b) (front := front) (V := V) (family := family)
    hS hη hSecurity hFrontPPT hFront hProj hSuffix hPrior hCap hNext reference hReference qP
  let bellThreshold := Classical.choose hBellAvailable
  have hBell := Classical.choose_spec hBellAvailable
  have hCorrectAvailable := protocolPreparationError_eventually_with_finish (S := S) (b := b) (V := front) (family := family)
    η (fun μ => (hη μ).le)
    (fun budget loss => by
      obtain ⟨threshold,hSecure⟩ := hSecurity budget loss
      exact ⟨threshold,fun μ hμ => (hSecure μ hμ).2⟩) hFrontPPT hFront
  let correctThreshold := Classical.choose hCorrectAvailable
  have hCorrect := Classical.choose_spec hCorrectAvailable
  refine ⟨max sourceThreshold (max bellThreshold correctThreshold),?_⟩
  intro lam C P width hLam hP x μ hRounds hOutput Y value D hDistinct hD
  let sourceWidth := protocolNativeSourceCoinWidth S b lam C
  let tailWidth := V.coinLen x-sourceWidth
  let Tail := Qubits tailWidth
  let κ := μ^b
  let L := protocolSourceDepth
  let bits := protocolCoinPrecision μ
  let N := protocolPreparationPublicAttempts lam C
  let Setup := Fin N → RSPAttemptSetupCoins bits
  let tape (extra : Tail) := List.replicate sourceWidth false++List.ofFn extra
  let plans (extra : Tail) := protocolRosterPlansFromTape lam C (offset x).length (tape extra)
  let p (extra : Tail) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length (plans extra)
  let count (extra : Tail) := rspAttemptCount (p extra).calibration (p extra).modes.length (p extra).defect
  let after (extra : Tail) := (tape extra).drop (count extra*rspAttemptCoinWidth S (p extra).security (p extra).depth (p extra).bits)
  let setupWidth := bits+(bits+120)+tagSampleBits bits+2
  let postWeight := ((2 : ℝ)^tailWidth)⁻¹
  let setupWeight := ((2 : ℝ)^(N*setupWidth))⁻¹
  let decoder (s : Str) := nativeOutputWord width (some s)
  let tester (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  let ε := Real.exp (-(μ : ℝ))
  let bellError := (4*(1+2*canonicalPreparationConstant)+6)*ε
  let srcError := (2+(4*(1+2*canonicalPreparationConstant)+3))*ε
  have hTape : V.coinLen x = sourceWidth+tailWidth :=
    (Nat.add_sub_of_le (protocolNativeSourceCoinWidth_le hFront hCoin lam C)).symm
  have hCounts (extra : Tail) : count extra = N := by
    have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length (tape extra)
    exact (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length (plans extra) hGeo).2.symm
  have hDrop (extra : Tail) : after extra = List.ofFn extra := by
    unfold after
    rw [hCounts extra]
    let blank : Str := List.replicate sourceWidth false
    have hBlank : blank.length = sourceWidth := List.length_replicate
    exact (congrArg (fun j => (blank++List.ofFn extra).drop j) hBlank.symm).trans (List.drop_left ..)
  have hSourceTime : sourceThreshold ≤ lam := (le_max_left _ _).trans hLam
  have hBellTime : bellThreshold ≤ lam := (le_max_left _ _).trans ((le_max_right sourceThreshold _).trans hLam)
  have hCorrectTime : correctThreshold ≤ lam := (le_max_right _ _).trans ((le_max_right sourceThreshold _).trans hLam)
  have hCorrectAt := hCorrect lam C hCorrectTime
  obtain ⟨advice⟩ := protocolNativeSourcePreparedAdvice hFront hCap lam C (η μ) hCorrectAt.2.1 hCorrectAt.1
  let observed (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) (post : Str) :=
    let W := nativeSourceLowSetupWindows S (p extra) θ
    let log := nativeSourceGroupedLog (p extra).modes.length (nativeSourceLowSetupRequest S (p extra) θ)
    nativeSourceHistoryObservable P.n W.before.length
      (fun h => protocolGroupedSourceEffect S (p extra) V x P decoder tester post (log h))
      (nativeSourceLowSetupState S (p extra) P θ reference)
  let low (extra : Tail) {n : ℕ} (post : Str) := (Fintype.card (Fin n → RSPAttemptSetupCoins bits) : ℝ)⁻¹ *
    ∑ θ : Fin n → RSPAttemptSetupCoins bits, observed extra θ post
  let pristine (extra : Tail) := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width (List.ofFn extra) tester
  have hLocal (extra : Tail) (n : ℕ) (hCount : count extra = n) :
      |low extra (n := n) (List.ofFn extra)-pristine extra| ≤ bellError := by
    subst n
    let q := p extra
    let hValid : q.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length (plans extra)
    let _ : NeZero q.side := ⟨hValid.2.2.2.1.ne'⟩
    let canonical (post : Str) := protocolNativePristineLowValue (S := S) P q (count extra) hValid.2.2.2.2 reference
      (fun _ => 0) (fun _ => default) (protocolGroupedSourceEffect S q V x P decoder tester post)
    let difference (post : Str) := |low extra (n := count extra) post-canonical post|
    have hLiteral := hBell lam C (tape extra) hBellTime P hP q rfl advice (O := Qubits width) decoder tester
      (fun o => D.accept_bounds (some (nativeOutputBits width o))) hRounds
    have hLocal : difference (after extra) ≤ bellError := hLiteral.1
    exact (congrArg difference (hDrop extra).symm).trans_le hLocal
  let realTest := acceptedExpectation D (fun s => outDist V P lam C (some s))
  let lowTest := postWeight*setupWeight * ∑ extra : Tail, ∑ θ : Setup, observed extra θ (List.ofFn extra)
  let idealTest := acceptedExpectation D value
  have hFirst : |realTest-lowTest| ≤ srcError :=
    (hSource lam C P width tailWidth hSourceTime hP hTape hRounds hOutput).2 D hDistinct hD
  have hMass : (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ)⁻¹ = setupWeight := by
    unfold setupWeight
    have hCard : (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ) = (2 : ℝ)^(N*setupWidth) := by
      exact_mod_cast rspAttemptSetupCoins_card N bits
    rw [hCard]
  have hLow : postWeight * (∑ extra : Tail, low extra (n := N) (List.ofFn extra)) = lowTest := by
    simp only [low,lowTest,hMass,← Finset.mul_sum,mul_assoc]
    rfl
  have hPristine : postWeight * (∑ extra : Tail, pristine extra) = idealTest :=
    (acceptedExpectation_protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width D).symm
  have hSecond : |lowTest-idealTest| ≤ bellError := by
    have h := cvqcPrivate2_nativeSourceTailAverage_abs_sub_le tailWidth (fun extra => low extra (n := N) (List.ofFn extra)) pristine
      bellError (fun extra => hLocal extra N (hCounts extra))
    exact (congrArg₂ (fun a b : ℝ => |a-b|) hLow.symm hPristine.symm).trans_le h
  have hReal : Summable (fun s : Str => outDist V P lam C (some s)) :=
    (outDist_hasSum V P lam C).summable.comp_injective (Option.some_injective Str)
  have hIdeal : Summable value := (finiteNativeOutput_hasSum (nativeOutputBits width) (fun o => (Y o).re)).summable
  rw [acceptedExpectation_sub D hReal hIdeal]
  change |realTest-idealTest| ≤ _
  rw [show realTest-idealTest = (realTest-lowTest)+(lowTest-idealTest) by ring]
  have h := (abs_add_le _ _).trans (add_le_add hFirst hSecond)
  exact h.trans_eq (by dsimp only [srcError,bellError,ε]; ring)

set_option cleanup.letToHave false in
/-- The centered physical estimate for the common canonical readout
supplies the signed-output hypothesis of the original soundness theorem. -/
theorem protocolNativeSignedOutputBound_of_pristineCentered {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true)
    (hFrontPPT : front.IsPPT) (hV : V.IsPPT) (hCap : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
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
      let Y := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference compiled.outW.length
      acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤
        4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
          nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)) :
    ProtocolNativeSignedOutputBound V (8*(1+2*canonicalPreparationConstant)+11) := by
  refine protocolNativeSignedOutputBound_of_commonResidual V (8*(1+2*canonicalPreparationConstant)+11) ?_
  intro q
  have hSourceAvailable := protocolNativePristineSourceTest_eventually hS hFront hProj hSuffix hPost hFrontPPT hV hCap hCoin
    hPrior hNext reference hRef hη hSecurity q q
  let sourceThreshold := Classical.choose hSourceAvailable
  have hSource := Classical.choose_spec hSourceAvailable
  obtain ⟨centerThreshold,hCenter⟩ := hCentered q
  refine ⟨max sourceThreshold centerThreshold,?_⟩
  intro lam C hLam hC P hP μ p K J M d t compiled actual εsrc
  let x := commonInput lam C
  let Y := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference compiled.outW.length
  have hClockAt : V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C := hClock lam C
  have hRounds : front.rounds x ≤ V.rounds x :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_eq hClockAt.symm
  have hOut (tape : Str) (tr : Transcript) (_hLength : tr.length = V.rounds x) (z : Str)
      (hz : V.output (V.view x tape tr) = some z) : z.length = compiled.outW.length :=
    protocolNativeAcceptedOutput_compiledWidth V hWidth lam C tape tr z hz
  refine ⟨Y,hCenter lam C ((le_max_right _ _).trans hLam) hC P hP,?_⟩
  intro D hD hSize
  exact hSource lam C P compiled.outW.length ((le_max_left _ _).trans hLam) hP hRounds hOut D hD.1 hSize

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedSourceAdvice


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- At the original ranked source cut, the same prepared advice and
actual front packet bounds apply to every private roster's mode book. -/
theorem protocolNativePristineRankedSourceAdvice_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ tape : Str,
      let x := commonInput lam C
      let pub := family lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup pub b lam C (suffix x).length plans
      Nonempty (RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x)) ∧
        p.evalCode = sourceCircuit.code ∧
        SourcePacketsFit S p.security p.depth pub.packetSize pub.data pub.gates pub.reports ∧
        pub.reports ≤ V.msgBound x ∧ 9 ≤ V.msgBound x := by
  obtain ⟨threshold,correct⟩ := protocolPreparationError_eventually_with_finish (V := front) η
    (fun μ => (hη μ).le) (fun budget loss => by
      obtain ⟨t,secure⟩ := hSecurity budget loss
      exact ⟨t,fun μ hμ => (secure μ hμ).2⟩) hFrontPPT hFront
  refine ⟨threshold,?_⟩
  intro lam C hLam tape x pub plans p
  let μ := protocolScale lam C.encode.length
  have hCorrect := correct lam C hLam
  have hPrepared := protocolNativeSourcePreparedAdvice hFront hCap lam C (η μ) hCorrect.2.1 hCorrect.1
  obtain ⟨hCircuit,hPackets,_,_,_,_,_,_,hWidth,_⟩ := hFront lam C tape
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hMessage := (congrFun hCap x).trans
    (hWidth.trans (protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo))
  have hSecurityDepth : (p.security,p.depth) = (μ^b,protocolSourceDepth) := rfl
  have hSec : p.security = μ^b := congrArg Prod.fst hSecurityDepth
  have hDepth : p.depth = protocolSourceDepth := congrArg Prod.snd hSecurityDepth
  refine ⟨?_,congrArg COCircuit.code hCircuit,?_,?_,?_⟩
  · rw [hSec,hDepth]
    exact hPrepared
  · rw [hSec,hDepth]
    exact hPackets
  · rw [hMessage]
    unfold rspHonestMessageCap
    omega
  · rw [hMessage]
    unfold rspHonestMessageCap
    omega

end QSampVerif.HNTest.NativeMeasurement

end


