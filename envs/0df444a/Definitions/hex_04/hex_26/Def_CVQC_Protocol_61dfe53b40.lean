-- Prove2me | Definitions.hex_04.hex_26.Def_CVQC_Protocol_61dfe53b40
-- name    : CVQC_Protocol_61dfe53b40
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:39:48.751548+00:00
-- url     : https://prove2.me/theorems/042645bc-6e25-52a9-b7c0-5cc64e3f3d62
-- title:
--   Original Diagnostic Moment
-- statement:
--   - **Original Diagnostic Moment.** Use the exact mark, family and auxiliary-axis laws in the original source moment. The remaining classical inputs keep their actual law.
--   - **High Source Remainder.** Every fixed original post-source tape has the same bound on its private-setup average of the signed high source terms, using the literal accepted continuation as the terminal test.
--   - **Weighted Target Cuts.** Splice the weighted output effect at an admitted original resource cut. Each accepted branch retains its original transcript and Kraus map.
--   - **Retained Four Decoration.** At the clock following the original Four checks, no new reply can change their acceptance during the original terminal CNOT decoration.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalDiagnosticMoment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalDiagnosticMoment.lean), [Lem_QSampVerif_ProtocolNativeHighSourceRemainder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeHighSourceRemainder.lean), [Lem_QSampVerif_ProtocolNativeWeightedTargetCuts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeWeightedTargetCuts.lean), [Lem_QSampVerif_ProtocolRetainedFourDecoration](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRetainedFourDecoration.lean), [Lem_QSampVerif_ProtocolLiteralFourDecorationPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolLiteralFourDecorationPath.lean), [Lem_QSampVerif_ProtocolNativeGroupedConjugation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGroupedConjugation.lean), [Lem_QSampVerif_ProtocolNativeSoundnessDecay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSoundnessDecay.lean), [Lem_QSampVerif_ProtocolSelectedTerminalSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedTerminalSuffix.lean), [Lem_QSampVerif_ProtocolOriginalFourAuthenticatedRoster](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourAuthenticatedRoster.lean), [Lem_QSampVerif_ProtocolOriginalFourPriorGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourPriorGuard.lean), [Lem_QSampVerif_ProtocolNativeDecodedOrderFields](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeDecodedOrderFields.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalDiagnosticMoment.lean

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

import Definitions.hex_67.hex_80.Def_CVQC_Protocol_a13f9c49e3
import Definitions.hex_35.hex_dc.Def_CVQC_StatePreparation_7fbf1ecb05
import Definitions.hex_16.hex_89.Def_CVQC_StatePreparation_144f7f97ee
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_be.hex_63.Def_CVQC_TargetCircuit_3e7c6d6bbd
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_9d.hex_a6.Def_CVQC_FourState_7cca915d2a
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_87.hex_dc.Def_CVQC_Protocol_a3f3750ec1
import Definitions.hex_4c.hex_ac.Def_CVQC_Protocol_b36030d4de
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_88.hex_a9.Def_CVQC_Protocol_cea349c3b0
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalDiagnosticMoment


set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 5900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped BigOperators Classical

private theorem cvqcPrivate1_diagnosticMoment_errorCoefficient_le (μ K N : ℕ) (A : ℝ)
    (hμ : 1 ≤ μ) (hA : 0 ≤ A) (hK : 8*μ ≤ K) (hKN : K ≤ N) (hN : (N : ℝ) ≤ Real.exp (A*μ)) :
    let d := 8*μ
    let s := 2 * Real.log (128 * 63 / ((d : ℝ) / K))
    Real.exp (s*d) * (N : ℝ) ≤ Real.exp ((16*(8064+A)+7*(A+1)+125)*(μ : ℝ)^2) := by
  intro d s
  let coeff := 2*((N : ℝ)+1)^7+2*N+121*K
  have hCoef : Real.exp (s*d) * coeff ≤ _ := markedMoment_errorCoefficient_le μ K N A hμ hA hK hKN hN
  have hCount : (N : ℝ) ≤ coeff := by
    unfold coeff
    have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith only [hN₀,show 0 ≤ 2*((N : ℝ)+1)^7+121*K by positivity]
  exact (mul_le_mul_of_nonneg_left hCount (Real.exp_nonneg _)).trans hCoef

/-- Use the exact mark, family and auxiliary-axis laws in the original
source moment. The remaining classical inputs keep their actual law. -/
theorem protocolOriginalDiagnosticMoment_eventually {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η)
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    (reference : Question 9) (right : Bool) (q : Polynomial ℕ) :
    ∃ lam₀ : ℕ, ∀ lam C tape, lam₀ ≤ lam →
      ∀ (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let original := N*rspAttemptCoinWidth S p.security p.depth p.bits
      let s := 2*Real.log (128*63/((p.defect : ℝ)/K))
      ∀ (anchor : Fin N → Fin 9),
      sourceHistoryExactDiagnosticAverage (original := original) p.defect
        (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
          p.modes p.evalCode (V.msgBound x) anchor
          (fun c => if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted
            then Real.exp (s*c.failures.val) else 0)) ≤
        Real.exp ((101/100 : ℝ)*p.defect)+(4*(1+2*canonicalPreparationConstant)+3)*Real.exp (-(μ : ℝ)) := by
  obtain ⟨ν,hMoment⟩ := protocolOriginalMarkedMoment_eventually hS hη hSecure hV hFront reference right q
  obtain ⟨A,hA,hPublicClock⟩ := protocolSourceClock_exp hV hFront
  let E := 16*(8064+A)+7*(A+1)+125
  obtain ⟨τ,hTicket⟩ := protocolCoinPrecision_weighted_error E 1 zero_le_one
  let M := ⌈canonicalPreparationConstant⌉₊
  refine ⟨max ν (max τ M),?_⟩
  intro lam C tape hlam P hP μ x plans p K N original s anchor
  have hLamμ : lam ≤ μ := by unfold μ protocolScale; omega
  have hμ : 1 ≤ μ := by unfold μ protocolScale; omega
  have hν := (le_max_left ν _).trans hlam
  have hτ : τ ≤ μ := ((le_max_left τ M).trans (le_max_right ν _)).trans (hlam.trans hLamμ)
  have hM : M ≤ μ := ((le_max_right τ M).trans (le_max_right ν _)).trans (hlam.trans hLamμ)
  have hC₀ : 1 ≤ p.calibration := hμ
  have hDefect : 0 < p.defect := by change 0 < 8*μ; omega
  have hValid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  have hDK : p.defect ≤ K := hValid.2.2.1
  have hConstant : canonicalPreparationConstant ≤ p.calibration :=
    (Nat.le_ceil canonicalPreparationConstant).trans (by exact_mod_cast hM)
  have hPars := rspMarkedMomentParameters p.calibration K p.defect p.bits hC₀ hDefect hDK hConstant
  have hr : (p.defect : ℝ)/(2*K) ∈ Set.Icc 0 1 := hPars.2.2.2.2.1
  have hs : 0 ≤ s := hPars.2.2.2.2.2.1
  let pay (c : SourceCounters N K p.defect) :=
    if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted then Real.exp (s*c.failures.val) else 0
  let F := nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
    p.modes p.evalCode (V.msgBound x) anchor pay
  have hPay (c : SourceCounters N K p.defect) : pay c ∈ Set.Icc 0 (Real.exp (s*p.defect)) := by
    unfold pay
    split
    · have h := Nat.le_of_lt_succ c.failures.isLt
      exact ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs)⟩
    · exact ⟨le_rfl,(Real.exp_pos _).le⟩
  have hF (a : NativeSourceHistoryInputs N K p.bits) : F a ∈ Set.Icc 0 (Real.exp (s*p.defect)) :=
    nativeSourceHistoryCounterPayoff_mem_Icc S reference right P p.calibration p.defect p.security p.depth p.modes
      p.evalCode (V.msgBound x) anchor a pay _ hPay
  have hDiag := nativeSourceHistoryCounterPayoff_diagnostic_congr (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
    p.modes p.evalCode (V.msgBound x) anchor pay
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  obtain ⟨hSide,hClock⟩ := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hCounts : (protocolPreparationPublicSetup lam C).modes.length = K := by
    rw [(protocolPreparationPublicSetup_valid lam C).2.2.2.2,hSide]
    exact hValid.2.2.2.2.symm
  have hN := hPublicClock lam C
  rw [hCounts,hClock] at hN
  have hB : Real.exp (s*p.defect)*(N : ℝ) ≤ Real.exp (E*(μ : ℝ)^2) :=
    cvqcPrivate1_diagnosticMoment_errorCoefficient_le μ K N A hμ hA hN.1 hN.2.1 hN.2.2
  have hErr : Real.exp (s*p.defect)*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ Real.exp (-(μ : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans ?_
    have hPrecision : p.bits = protocolCoinPrecision μ := rfl
    rw [hPrecision]
    simpa only [one_mul,div_eq_mul_inv] using hTicket μ hτ
  let C₁ : ℝ := 4*(1+2*canonicalPreparationConstant)+2
  let signal := Real.exp ((101/100 : ℝ)*p.defect)
  let residual := Real.exp (-(μ : ℝ))
  have hOriginal : sourceHistoryExactAverage (original := original) p.defect F ≤ signal+C₁*residual :=
    hMoment lam C tape hν P hP anchor
  have hAxes : sourceHistoryExactDiagnosticAverage (original := original) p.defect F ≤
      sourceHistoryExactAverage (original := original) p.defect F + Real.exp (s*p.defect)*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ :=
    sourceHistoryExactDiagnosticAverage_le (original := original) p.defect _ hr F hF hDiag
  have hC : (4*(1+2*canonicalPreparationConstant)+3 : ℝ) = C₁+1 := by unfold C₁; ring
  change sourceHistoryExactDiagnosticAverage (original := original) p.defect F ≤
    signal+(4*(1+2*canonicalPreparationConstant)+3)*residual
  rw [hC]
  calc
    _ ≤ (signal+C₁*residual)+residual := hAxes.trans (add_le_add hOriginal hErr)
    _ = signal+(C₁*residual+1*residual) := by rw [one_mul,add_assoc]
    _ = _ := congrArg (signal + ·) (add_mul C₁ 1 residual).symm

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeHighSourceRemainder


set_option autoImplicit false
set_option maxRecDepth 13600
set_option maxHeartbeats 5700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass NativeFixedTranscript TriorthogonalCCZ
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- Every fixed original post-source tape has the same bound on its
private-setup average of the signed high source terms, using the
literal accepted continuation as the terminal test. -/
theorem protocolNativeHighSourceRemainder_eventually
    {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η) (hFrontPPT : front.IsPPT)
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (reference : Question 9) (hReference : (reference.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9)
    (q : Polynomial ℕ) :
    ∃ lam₀ : ℕ, ∀ lam C tape, lam₀ ≤ lam →
    ∀ (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length tape)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let later := tape.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let Setup := Fin N → RSPAttemptSetupCoins p.bits
    let coins (θ : Setup) := rspSourceSectionCoins (S := S) (κ := p.security) (L := p.depth) θ (fun _ => default)
    let windows (θ : Setup) := rspSourceKeepWindows (rspIndexedChoice p.calibration K p.defect (coins θ)) K N
    let request (θ : Setup) := rspIndexedRequest p.calibration p.defect p.modes (coins θ)
    ∀ (anchor : Fin N → Fin 9) {O : Type} [Fintype O] [DecidableEq O]
      (decode : Str → Option O) (weight : O → ℝ),
    (∀ o, 0 ≤ weight o ∧ weight o ≤ 1) →
    front.rounds x ≤ V.rounds x →
    (∀ seed tr, (V.output (V.view x seed tr)).isSome = true →
      (front.output (front.view x seed (tr.take (front.rounds x)))).isSome = true) →
    let keptAnchor (θ : Setup) := nativeSourceWindowKeptAnchor (windows θ) anchor
    let axes (θ : Setup) := nativeSourceWindowKeptAxes (windows θ) (request θ)
    let choose (θ : Setup) := nativeWindowChoice reference (sourceFirstDecoder p.evalCode) (keptAnchor θ) (axes θ)
    let effect (θ : Setup) (h : List NativeSourcePublicRecord) :=
      protocolGroupedSourceEffect S p V x P decode weight later (nativeSourceGroupedLog K (request θ) h)
    |∑ θ : Setup, (Fintype.card Setup : ℝ)⁻¹ *
      nativeSourceHighWindowValue P S p.security p.depth p.defect (windows θ) (keptAnchor θ) (sourceFirstDecoder p.evalCode)
        (fun i _ => request θ i) (choose θ) (effect θ)| ≤
      Real.exp (-(264/100 : ℝ)*p.defect)+(4*(1+2*canonicalPreparationConstant)+3)*Real.exp (-(μ : ℝ)) := by
  obtain ⟨νL,hLeft⟩ := protocolOriginalDiagnosticMoment_eventually hS hη hSecure hFrontPPT hFront reference false q
  obtain ⟨νR,hRight⟩ := protocolOriginalDiagnosticMoment_eventually hS hη hSecure hFrontPPT hFront reference true q
  refine ⟨max νL νR,?_⟩
  intro lam C tape hLam P hP x μ p K N later Setup coins windows request anchor O _ _ decode weight hWeight hRounds hAccept
    keptAnchor axes choose effect
  let err := (4*(1+2*canonicalPreparationConstant)+3)*Real.exp (-(μ : ℝ))
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let pub := family lam C
  let baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth := fun _ => (default,fun _ => Z,fun _ => false)
  have hCoins (θ : Setup) : nativeSourceSetupAttemptCoins S p.security p.depth θ baseline = coins θ :=
    nativeSourceSetupAttemptCoins_sections S p.security p.depth θ baseline
  have hNonnegative : 0 ≤ err := by unfold err canonicalPreparationConstant; positivity
  have hD : 0 < p.defect := by
    change 0 < 8*μ
    unfold μ protocolScale
    omega
  have hDK : p.defect ≤ K := (protocolPreparationFrontSetup_valid pub b lam C (suffix x).length plans).2.2.1
  have hRealizes (log : RSPAttemptLog) (w : Str × Transcript)
      (hw : ProtocolSourceLogRealized S p (V.msgBound x) later log w) :
      p = protocolPreparationFrontSetup pub b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1) := by
    have hb : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ (offset x).length :=
      hFront.sourceCoins_le_preparationOffset lam C tape
    have hPlans := protocolRosterPlansFromTape_eq_of_drop lam C (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      (offset x).length tape w.1 hb hw.2.1.symm
    change protocolPreparationFrontSetup pub b lam C (suffix x).length plans = _
    rw [show plans = protocolRosterPlansFromTape lam C (offset x).length w.1 from hPlans]
  have hEffect (θ : Setup) (h : List NativeSourcePublicRecord) :
      (effect θ h).PosSemidef ∧ (1-effect θ h).PosSemidef := by
    have he := protocolGroupedSourceEffect_isEffect S p V x P decode weight hWeight later (nativeSourceGroupedLog K (request θ) h)
    unfold IndependentEnsembleHybrid.IsEffect at he
    let one₀ : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
      (@Matrix.one (Qubits P.n) ℂ (fun a b => Classical.propDecidable (a = b)) _ _).one
    have hDec : (fun a b : Qubits P.n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Qubits P.n)) := by
      funext a b
      exact Subsingleton.elim _ _
    have hOne : one₀ = 1 :=
      congrArg (fun dec : DecidableEq (Qubits P.n) => (@Matrix.one (Qubits P.n) ℂ dec _ _).one) hDec
    have hRemain : (one₀-effect θ h).PosSemidef := he.2
    rw [hOne] at hRemain
    exact ⟨he.1,hRemain⟩
  have hReject (θ : Setup) (h : List NativeSourcePublicRecord) :
      rspAttemptChecks p.calibration p.defect K (nativeSourceGroupedLog K (request θ) h) = false → effect θ h = 0 :=
    protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later
      (nativeSourceGroupedLog K (request θ) h) hRounds hAccept (hRealizes _)
  obtain ⟨hCircuit,hPackets,_,_,_,_,_,_,hMsgCap,_⟩ := hFront lam C tape
  have hCode : p.evalCode = sourceCircuit.code := congrArg (fun c : COCircuit => c.code) hCircuit
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hReports : pub.reports ≤ V.msgBound x := by
    rw [hCap,hMsgCap,protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo]
    unfold rspHonestMessageCap
    omega
  have hFit (θ : Setup) (t : RSPMarkedTape K) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth) :
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ t (fun _ => a)).message S reference
        p.calibration p.defect p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ V.msgBound x := by
    intro msg
    rw [hCode]
    exact nativeSourceMarkedMessage_report_fit hPackets hReports reference hReference p.calibration p.defect p.modes _ i
  have hTrial : ∀ test : Qubits (p.bits+120),
      (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ V.msgBound x := by
    rw [hCap]
    exact (protocolScheduledSource_report_fit hFront lam C tape).2.1
  let s := 2*Real.log (128*63/((p.defect : ℝ)/K))
  let pay (r : SourceCounters N K p.defect) := if rspMarkedAccepted p.calibration K p.defect r.keeps.val r.tests.val r.wins.val r.aborted then
    Real.exp (s*r.failures.val) else 0
  have hMoment (right : Bool) :
      sourceHistoryExactDiagnosticAverage (original := N*rspAttemptCoinWidth S p.security p.depth p.bits) p.defect
        (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
          p.modes p.evalCode (V.msgBound x) anchor pay) ≤ Real.exp ((101/100 : ℝ)*p.defect)+err := by
    rw [hCap]
    cases right
    · exact hLeft lam C tape ((le_max_left _ _).trans hLam) P hP anchor
    · exact hRight lam C tape ((le_max_right _ _).trans hLam) P hP anchor
  have hMain := nativeSourceHighSetupCompensator_le (rounds := N) (bits := p.bits) S reference P p.calibration p.defect p.security p.depth p.modes
    p.evalCode (V.msgBound x) anchor baseline hD hDK err hNonnegative
  simp only [hCoins] at hMain
  exact hMain effect hEffect hReject hFit hTrial hMoment

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeWeightedTargetCuts


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Splice the weighted output effect at an admitted original resource
cut. Each accepted branch retains its original transcript and Kraus map. -/
theorem nativeAcceptedWeightedEffect_resourceCut {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (admit : Transcript → Bool)
    (start count remaining : ℕ) (history : Transcript)
    (hReject : ∀ a : Path P start count,
      let t := adaptiveResourceHistory P next start count a history
      admit t = false → ∀ τ, t <+: τ → output τ = none) (weight : O → ℝ) :
    nativeAcceptedWeightedEffect P next output start (count+remaining) history weight =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if admit t then Kᴴ * nativeAcceptedWeightedEffect P next output (start+count) remaining t weight * K else 0 := by
  unfold nativeAcceptedWeightedEffect
  simp only [adaptiveEffect_resourceCut,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let t := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  let E (o : O) := adaptiveEffect P next (fun τ => decide (output τ = some o)) (start+count) remaining t
  change (∑ o, (weight o : ℂ) • (Kᴴ * E o * K)) = if admit t then Kᴴ * (∑ o, (weight o : ℂ) • E o) * K else 0
  cases h : admit t with
  | false =>
    have hZero (o : O) : E o = 0 := adaptiveEffect_zero_of_no_extension P next _ (start+count) remaining t (by
      intro τ hPrefix
      rw [hReject a h τ hPrefix]
      rfl)
    simp only [Bool.false_eq_true,if_false,hZero,Matrix.mul_zero,Matrix.zero_mul,smul_zero,Finset.sum_const_zero]
  | true =>
    simp only [if_true,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ TrapCode
open scoped Classical Matrix

/-- The literal accepted-prefix implication removes rejected branches
from the original weighted effect at any verifier clock. -/
theorem protocolNativeAcceptedWeightedEffect_atCut {O : Type*} [Fintype O] [DecidableEq O]
    (V cut : ClassicalVerifier) (P : Prover) (x tape : Str) (decode : Str → Option O) (weight : O → ℝ)
    (start remaining : ℕ) (history : Transcript) (hHistory : history.length = start)
    (hTime : start ≤ cut.rounds x) (hRemaining : V.rounds x = cut.rounds x+remaining)
    (hAccept : ∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (cut.output (cut.view x tape (τ.take (cut.rounds x)))).isSome = true) :
    let next (τ : Transcript) := (V.next (V.view x tape τ)).take (V.msgBound x)
    let output (τ : Transcript) := (V.output (V.view x tape τ)).bind decode
    let count := cut.rounds x-start
    nativeAcceptedWeightedEffect P next output start (V.rounds x-start) history weight =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if (cut.output (cut.view x tape t)).isSome then
          Kᴴ * nativeAcceptedWeightedEffect P next output (cut.rounds x) remaining t weight * K
        else 0 := by
  intro next output count
  let admit (t : Transcript) := (cut.output (cut.view x tape t)).isSome
  have hClock : start+count = cut.rounds x := Nat.add_sub_of_le hTime
  have hRounds : V.rounds x-start = count+remaining := by omega
  have hGuard (a : Path P start count)
      (hBad : admit (adaptiveResourceHistory P next start count a history) = false) (τ : Transcript)
      (hPrefix : adaptiveResourceHistory P next start count a history <+: τ) : output τ = none := by
    let t := adaptiveResourceHistory P next start count a history
    have hLength : t.length = cut.rounds x := by
      rw [adaptiveResourceHistory_length,hHistory,hClock]
    have hTake : τ.take (cut.rounds x) = t :=
      (congrArg τ.take hLength.symm).trans (List.prefix_iff_eq_take.mp hPrefix).symm
    unfold output
    cases h : V.output (V.view x tape τ) with
    | none => rfl
    | some z =>
      have hValid := hAccept τ (by rw [h]; rfl)
      rw [hTake] at hValid
      exact Bool.noConfusion (hBad.symm.trans hValid)
  rw [hRounds]
  exact (nativeAcceptedWeightedEffect_resourceCut P next output admit start count remaining history hGuard weight).trans (by rw [hClock])

/-- The exact weighted target continuation, indexed first by physical
preparation histories and then by the original Four and CCZ histories. -/
noncomputable def protocolNativeWeightedTargetCuts {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) (decode : Str → Option O) (weight : O → ℝ) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let x := commonInput lam C
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
  let frontCount := front.rounds x-start
  let resourceCount := prior.rounds x-front.rounds x
  let targetCount := (targetReadRounds lam C).length
  ∑ a : Path P start frontCount,
    let first := adaptiveResourceHistory P next start frontCount a history
    let A := adaptivePathKraus P next start frontCount a history
    if (front.output (front.view x tape first)).isSome then
      Aᴴ * (∑ c : Path P (front.rounds x) resourceCount,
        let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
        let B := adaptivePathKraus P next (front.rounds x) resourceCount c first
        if (prior.output (prior.view x tape last)).isSome then
          Bᴴ * nativeAcceptedWeightedEffect P next output (prior.rounds x) targetCount last weight * B
        else 0) * A
    else 0

/-- Both accepted-prefix checks of the literal verifier can be imposed
before pairing the weighted output effect with a signed source state. -/
theorem protocolNativeWeightedTargetCuts_eq_literal {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) (decode : Str → Option O) (weight : O → ℝ) :
    let x := commonInput lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    history.length = start → start ≤ front.rounds x → front.rounds x ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    nativeAcceptedWeightedEffect P next output start (V.rounds x-start) history weight =
      protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight := by
  intro x next output hLen hStart hFront hTarget hAcceptFront hAcceptPrior
  let frontCount := front.rounds x-start
  let resourceCount := prior.rounds x-front.rounds x
  let targetCount := (targetReadRounds lam C).length
  have hVTime : V.rounds x = front.rounds x+(V.rounds x-front.rounds x) := by omega
  refine (protocolNativeAcceptedWeightedEffect_atCut V front P x tape decode weight start (V.rounds x-front.rounds x)
    history hLen hStart hVTime hAcceptFront).trans ?_
  unfold protocolNativeWeightedTargetCuts
  apply Finset.sum_congr rfl
  intro a _
  let first := adaptiveResourceHistory P next start frontCount a history
  let A := adaptivePathKraus P next start frontCount a history
  let E := nativeAcceptedWeightedEffect P next output (front.rounds x) (V.rounds x-front.rounds x) first weight
  let R := ∑ c : Path P (front.rounds x) resourceCount,
    let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
    let B := adaptivePathKraus P next (front.rounds x) resourceCount c first
    if (prior.output (prior.view x tape last)).isSome then
      Bᴴ * nativeAcceptedWeightedEffect P next output (prior.rounds x) targetCount last weight * B
    else 0
  have hFirst : first.length = front.rounds x := by
    rw [adaptiveResourceHistory_length,hLen]
    exact Nat.add_sub_of_le hStart
  have hCut : E = R := protocolNativeAcceptedWeightedEffect_atCut V prior P x tape decode weight (front.rounds x)
    targetCount first hFirst hFront hTarget hAcceptPrior
  exact congrArg (fun W => if (front.output (front.view x tape first)).isSome then Aᴴ * W * A else 0) hCut

private theorem cvqcPrivate3_weightedCut_trace_pullback {I : Type*} [Fintype I] [DecidableEq I]
    (K E ρ : Matrix I I ℂ) : ((Kᴴ * E * K) * ρ).trace = (E * (K * ρ * Kᴴ)).trace := by
  calc
    _ = (Kᴴ * (E * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
    _ = ((E * (K * ρ)) * Kᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Following the admitted original branches transports an arbitrary
incoming matrix by their unnormalized forward Kraus maps. This also
applies to one cross term of a signed source expansion. -/
theorem protocolNativeWeightedTargetCuts_trace {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) (decode : Str → Option O) (weight : O → ℝ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    let frontCount := front.rounds x-start
    let resourceCount := prior.rounds x-front.rounds x
    let targetCount := (targetReadRounds lam C).length
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace =
      ∑ a : Path P start frontCount,
        let first := adaptiveResourceHistory P next start frontCount a history
        let A := adaptivePathKraus P next start frontCount a history
        if (front.output (front.view x tape first)).isSome then
          ∑ c : Path P (front.rounds x) resourceCount,
            let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
            let B := adaptivePathKraus P next (front.rounds x) resourceCount c first
            if (prior.output (prior.view x tape last)).isSome then
              (nativeAcceptedWeightedEffect P next output (prior.rounds x) targetCount last weight *
                (B * (A * ρ * Aᴴ) * Bᴴ)).trace
            else 0
        else 0 := by
  intro x next output frontCount resourceCount targetCount
  rw [protocolNativeWeightedTargetCuts,Matrix.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  split
  · rw [cvqcPrivate3_weightedCut_trace_pullback,Matrix.sum_mul,Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split
    · exact cvqcPrivate3_weightedCut_trace_pullback _ _ _
    · rw [Matrix.zero_mul,Matrix.trace_zero]
  · rw [Matrix.zero_mul,Matrix.trace_zero]

/-- A retained branch of the exact weighted cut supplies the same
typed CCZ state and public bank on all its original target extensions. -/
theorem protocolNativeWeightedTargetCuts_acceptedState
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let frontCount := front.rounds x-start
    let resourceCount := prior.rounds x-front.rounds x
    history.length = start → start ≤ front.rounds x →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    ∀ (a : Path P start frontCount) (c : Path P (front.rounds x) resourceCount),
    let first := adaptiveResourceHistory P next start frontCount a history
    let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
    (prior.output (prior.view x tape last)).isSome = true →
    (front.output (front.view x tape first)).isSome = true ∧
      ∃ (R : NativeCCZRun v depth (Pprep lam C).n) (s : NativeCCZKeyState v),
        R.jobs = protocolPreparationJobs lam C ∧
        R.orders = protocolDistillationOrderTable lam C (front.coinLen x-(protocolPreparationCoinWidths lam C).sum) tape ∧
        ∀ tr : Transcript, last <+: tr →
          let view := V.view x tape tr
          (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true ∧
          R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr = some s ∧
          retained view = encOpt (some s.verifierState.code) ∧
          bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
  intro x μ v depth next frontCount resourceCount hHistory hStart hPrior a c first last hAccept
  have hFront : front.rounds x ≤ prior.rounds x :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_eq hPrior.symm
  have hFirst : first.length = front.rounds x := by
    rw [adaptiveResourceHistory_length,hHistory]
    exact Nat.add_sub_of_le hStart
  have hLast : last.length = prior.rounds x := by
    rw [adaptiveResourceHistory_length,hFirst]
    exact Nat.add_sub_of_le hFront
  have hFirstTake : last.take (front.rounds x) = first := by
    rw [← hFirst]
    exact List.take_left
  obtain ⟨hAccepted,R,s,hJobs,hOrder,hFrozen⟩ := targetAcceptedPrior_extension hRun hMsg lam C tape last hPrior hLast hAccept
  have hPassed : (front.output (front.view x tape first)).isSome = true :=
    (congrArg (fun tr => (front.output (front.view x tape tr)).isSome) hFirstTake).symm.trans hAccepted
  exact ⟨hPassed,R,s,hJobs,hOrder,hFrozen⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRetainedFourDecoration


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
variable {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
variable (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- At the clock following the original Four checks, no new reply can
change their acceptance during the original terminal CNOT decoration. -/
theorem literalPrefix_afterFour {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (k : ℕ) :
    let x := commonInput lam C
    let cut := front.rounds x
    let total := protocolFourAndGadgetRounds lam C
    tr.length = cut+1+k → k ≤ total → rounds jobs depth = protocolFourDistillationRounds lam C →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys →
    (∀ i : Fin (rounds jobs depth), R.literalVerdicts (front := front) (V := V) x tr i.val = true) →
    V.output (V.view x tape tr) = some [] ∧
      (k < total → V.next (V.view x tape tr) = send (tup [V.view x tape tr,unary k])) := by
  intro x cut total hLen hTotal hClock hFront hContext hPass
  have hChecks (i : Fin k) : R.literalVerdicts (front := front) (V := V) x tr i.val = true := by
    by_cases hIn : i.val < rounds jobs depth
    · exact hPass ⟨i.val,hIn⟩
    · unfold literalVerdicts
      rw [dif_neg (fun h => hIn h.1)]
  obtain ⟨hOutput,hSend⟩ := R.literalPrefix_original hCB hState hRoute lam C tape tr k hLen hTotal hClock hFront hContext
  exact ⟨hOutput.mpr hChecks,fun hi => hSend.trans (if_pos ⟨hi,hChecks⟩)⟩

/-- The literal CNOT decoration command on a passing Four prefix is
the program on the selected surviving wires of that job. -/
theorem literalDecorationNext {front V : ClassicalVerifier}
    {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute V send terminalSend)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (j : Fin (gadgetTerminalJobIndices jobs).length) :
    let x := commonInput lam C
    let cut := front.rounds x
    let four := protocolFourDistillationRounds lam C
    let k := four+j.val
    tr.length = cut+1+k → k < protocolFourAndGadgetRounds lam C → rounds jobs depth = four →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys →
    bounds x = tup [unary ambient,unary gates,unary reports] → 2*(3*7^v) ≤ gates →
    (∀ i : Fin (rounds jobs depth), R.literalVerdicts (front := front) (V := V) x tr i.val = true) →
    V.next (V.view x tape tr) = gadgetTerminalProgram v (R.gadgetPlace j) gates reports := by
  intro x cut four k hLen hTotal hClock hFront hContext hBounds hGates hPass
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let reveals := preparationRosterRevealRows v depth bits π jobs tapes
  let roster := preparationSelectedRosterBank v base jobs reveals copies keys
  let perm := wireList (List.ofFn π)
  let order := tup ((secrets tapes).map fun bit => [bit])
  let job := (gadgetTerminalJobIndices jobs)[j]
  let leaf := preparationRosterGadgetPlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount j
  obtain ⟨hLeaves,hRecord⟩ := preparationRosterGadgetPlacement_record v depth bits base ambient sourceRounds π jobs tapes keys
    R.rows R.fits R.keyCount j
  have hJob : job < roster.length := by
    change job < (preparationSelectedRosterBank v base jobs reveals copies keys).length
    simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
    exact (gadgetTerminalJobIndices_valid jobs job (List.getElem_mem j.isLt)).1
  have hRow : roster[job]'hJob =
      tup (preparationSelectedRunBank .cnotPair v base leaf.first copies keys leaf.selected) :=
    Option.some.inj ((List.getElem?_eq_getElem hJob).symm.trans hRecord)
  have hNonempty : 0 < leaf.selected.length := by
    rw [show leaf.selected.length = 4^depth from hLeaves]
    positivity
  have hSend := (R.literalPrefix_afterFour hCB hState hRoute lam C tape tr k
    hLen hTotal.le hClock hFront hContext hPass).2 hTotal
  refine hSend.trans ((hTerminalRoute lam C tape tr j.val).trans ?_)
  rw [hTerminal.1 V x tape tr depth v ambient gates reports jobs roster perm order j hJob hContext hBounds,hRow]
  exact hTerminal.2 leaf keys hNonempty gates reports hGates

/-- Only the selected surviving wire embedding is needed to compare
the original terminal decoration programs. -/
theorem gadgetTerminalProgram_eq_of_survivorWires
    {bits' base' sourceRounds' : ℕ} {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (S : FourRosterReplay v depth bits' base' ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hPlace : R.originalWirePlacement = S.originalWirePlacement)
    (j : Fin (gadgetTerminalJobIndices jobs).length) :
    gadgetTerminalProgram v (R.gadgetPlace j) gates reports = gadgetTerminalProgram v (S.gadgetPlace j) gates reports := by
  rw [R.gadgetPlace_eq_forestLeaf j,S.gadgetPlace_eq_forestLeaf j,hPlace]

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolLiteralFourDecorationPath


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
variable {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}

/-- Binary Four verdicts depend on their original report before the
decoration suffix. All later raw replies leave each such verdict fixed. -/
theorem literalVerdicts_append_of_complete {front V : ClassicalVerifier} {jobs : List PreparationTreeKind}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)
    (x : Str) (past tail : Transcript)
    (hLength : front.rounds x+1+rounds jobs depth ≤ past.length)
    (i : Fin (rounds jobs depth)) :
    R.literalVerdicts (front := front) (V := V) x (past++tail) i.val =
      R.literalVerdicts (front := front) (V := V) x past i.val := by
  have hAt : front.rounds x+1+i.val < past.length :=
    (Nat.add_lt_add_left i.isLt _).trans_le hLength
  have hFull : front.rounds x+1+i.val < (past++tail).length :=
    hAt.trans_le (List.prefix_append past tail).length_le
  rw [literalVerdicts,dif_pos ⟨i.isLt,hFull⟩,literalVerdicts,dif_pos ⟨i.isLt,hAt⟩,List.getElem_append_left hAt]

/-- Complete the public decoration suffix after the original passing
Four check. Every decoration reply is accepted at its final clock. -/
theorem literalAcceptDecoration {front V : ClassicalVerifier}
    {context bounds reveal send check fourSend fourCheck : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys) :
    let x := commonInput lam C
    let cut := front.rounds x
    let four := protocolFourDistillationRounds lam C
    let decorate := protocolGadgetTerminalRounds lam C
    past.length = cut+1+four → rounds (protocolPreparationJobs lam C) depth = four →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ tr, past <+: tr → context (V.view x tape tr) = contextWord v depth bits base sourceRounds π
      (protocolPreparationJobs lam C) tapes keys) →
    (∀ i : Fin (rounds (protocolPreparationJobs lam C) depth),
      R.literalVerdicts (front := front) (V := V) x past i.val = true) →
    ∀ tail : Transcript, tail.length = decorate → V.output (V.view x tape (past++tail)) = some [] := by
  intro x cut four decorate hLength hClock hFront hContext hPass tail ht
  have hPrior : cut ≤ past.length := by rw [hLength]; omega
  have hFront' : (front.output (front.view x tape ((past++tail).take cut))).isSome = true := by
    rw [List.take_append_of_le_length hPrior]
    exact hFront
  have hLen : (past++tail).length = cut+1+(four+decorate) :=
    List.length_append.trans ((congrArg₂ Nat.add hLength ht).trans (Nat.add_assoc _ _ _))
  have hComplete : cut+1+rounds (protocolPreparationJobs lam C) depth ≤ past.length := by rw [hLength,hClock]
  have hPass' (i : Fin (rounds (protocolPreparationJobs lam C) depth)) :
      R.literalVerdicts (front := front) (V := V) x (past++tail) i.val = true :=
    (R.literalVerdicts_append_of_complete x past tail hComplete i).trans (hPass i)
  exact (R.literalPrefix_afterFour hCB hState hRoute lam C tape (past++tail) (four+decorate)
    hLen le_rfl hClock hFront' (hContext _ (List.prefix_append _ _)) hPass').1

/-- The same accepted original Four replies govern all following
decoration paths. At every decoration clock the verifier sends the
terminal program on the corresponding retained Four root. -/
theorem literalDecorationPath {front V : ClassicalVerifier}
    {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute V send terminalSend)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys) :
    let x := commonInput lam C
    let cut := front.rounds x
    let four := protocolFourDistillationRounds lam C
    let decorate := protocolGadgetTerminalRounds lam C
    past.length = cut+1+four → rounds (protocolPreparationJobs lam C) depth = four →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ tr, past <+: tr → context (V.view x tape tr) = contextWord v depth bits base sourceRounds π
      (protocolPreparationJobs lam C) tapes keys) →
    bounds x = tup [unary ambient,unary gates,unary reports] → 2*(3*7^v) ≤ gates →
    (∀ i : Fin (rounds (protocolPreparationJobs lam C) depth),
      R.literalVerdicts (front := front) (V := V) x past i.val = true) →
    (∀ tail : Transcript, tail.length = decorate → V.output (V.view x tape (past++tail)) = some []) ∧
    ∀ (tail : Transcript) (ht : tail.length < decorate), V.next (V.view x tape (past++tail)) =
      gadgetTerminalProgram v (R.gadgetPlace ⟨tail.length,ht⟩) gates reports := by
  intro x cut four decorate hLength hClock hFront hContext hBounds hGates hPass
  have hFront' (tail : Transcript) : (front.output (front.view x tape ((past++tail).take cut))).isSome = true := by
    rw [List.take_append_of_le_length (show cut ≤ past.length by omega)]
    exact hFront
  have hLength' : cut+1+rounds (protocolPreparationJobs lam C) depth ≤ past.length := by rw [hLength,hClock]
  have hPass' (tail : Transcript) (i : Fin (rounds (protocolPreparationJobs lam C) depth)) :
      R.literalVerdicts (front := front) (V := V) x (past++tail) i.val = true :=
    (R.literalVerdicts_append_of_complete x past tail hLength' i).trans (hPass i)
  constructor
  · exact R.literalAcceptDecoration hCB hState hRoute lam C tape past hLength hClock hFront hContext hPass
  · intro tail ht
    let j : Fin (gadgetTerminalJobIndices (protocolPreparationJobs lam C)).length := ⟨tail.length,ht⟩
    have hLen : (past++tail).length = cut+1+(four+j.val) := by
      rw [List.length_append,hLength,Nat.add_assoc]
    have hShort : four+j.val < protocolFourAndGadgetRounds lam C := Nat.add_lt_add_left ht _
    exact R.literalDecorationNext hCB hState hRoute hTerminal hTerminalRoute lam C tape (past++tail) j
      hLen hShort hClock (hFront' tail) (hContext _ (List.prefix_append _ _)) hBounds hGates (hPass' tail)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGroupedConjugation


set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel
open scoped Matrix Classical

noncomputable section

/-- The original accepted-output test has the same real weight on
both the original and conjugated native verifier-prover continuations. -/
theorem nativeAcceptedWeightedEffect_conjugated {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) :
    nativeAcceptedWeightedEffect P.conjugated next output start rounds history weight =
      (nativeAcceptedWeightedEffect P next output start rounds history weight).map star := by
  simp only [nativeAcceptedWeightedEffect,nativeMatrix_mapStar_sum,adaptiveEffect_conjugated]
  apply Finset.sum_congr rfl
  intro o _
  ext x y
  let z := adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history x y
  change (weight o : ℂ) * (starRingEnd ℂ) z = (starRingEnd ℂ) ((weight o : ℂ)*z)
  rw [map_mul]
  have hReal : (starRingEnd ℂ) (weight o : ℂ) = (weight o : ℂ) := Complex.conj_ofReal _
  rw [hReal]

/-- The source cut's actual grouped effect conjugates on the same
original transcript and private verifier tape. Both cases of the
original realizability guard are kept. -/
theorem protocolGroupedSourceEffect_conjugated {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (decode : Str → Option O) (weight : O → ℝ) (later : Str) (log : RSPAttemptLog) :
    protocolGroupedSourceEffect S p V x P.conjugated decode weight later log =
      (protocolGroupedSourceEffect S p V x P decode weight later log).map star := by
  by_cases h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w
  · simp only [protocolGroupedSourceEffect,dif_pos h,nativeAcceptedWeightedEffect_conjugated]
  · simp only [protocolGroupedSourceEffect,dif_neg h]
    ext i j
    simp only [Matrix.map_apply,Matrix.zero_apply,star_zero]

/-- A conjugated-majority source term can be evaluated against the same
original test by applying the conjugated strategy to its conjugated
incoming signed physical source density. -/
theorem protocolGroupedSourceEffect_conjugated_payoff {O : Type*} [Fintype O] [DecidableEq O]
    (S : QFHEScheme) (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (decode : Str → Option O) (weight : O → ℝ) (later : Str) (log : RSPAttemptLog)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (protocolGroupedSourceEffect S p V x P.conjugated decode weight later log * ρ.map star).trace.re =
      (protocolGroupedSourceEffect S p V x P decode weight later log * ρ).trace.re := by
  rw [protocolGroupedSourceEffect_conjugated]
  exact nativeMatrix_mapStar_payoff _ _

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSoundnessDecay


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript

attribute [local irreducible] protocolScale

noncomputable section

/-- The padded compiled suffix has at most this many checked physical
bits, including distillation, authentication and terminal readout. -/
def protocolNativeCheckedBitCap (lam : ℕ) (C : TargetCircuit) : ℕ :=
  protocolThroughTargetRounds lam C * protocolFourReportSlots lam C

private theorem cvqcPrivate7_preparationJobs_le_code_length (jobs : List PreparationTreeKind) :
    jobs.length ≤ (preparationJobsCode jobs).length := by
  induction jobs with
  | nil => exact Nat.zero_le _
  | cons job jobs ih =>
    change jobs.length+1 ≤ (selfDelim job.code ++ preparationJobsCode jobs).length
    rw [List.length_append,selfDelim_length]
    omega

/-- Bound the actual grid size, actual preparation jobs, and a common
measurement cap by one exponential linear in the protocol scale. -/
theorem protocolNativeCounts_le_exp {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ lam C,
      let μ := protocolScale lam C.encode.length
      let p := protocolPreparationPublicSetup lam C
      let K := p.side*p.side
      let J := (protocolPreparationJobs lam C).length
      let M := protocolNativeCheckedBitCap lam C
      1 ≤ K ∧ (K : ℝ) ≤ Real.exp (B*μ) ∧ (2*J+M : ℝ) ≤ Real.exp (B*μ) := by
  obtain ⟨p,hp⟩ := hV.2.2.2.2.2
  obtain ⟨jobs,hJobs,hCode⟩ := protocolPreparationJobs_polytime
  obtain ⟨q,hq⟩ := hJobs.output_length_polynomial
  let size : Polynomial ℕ := 2*(Polynomial.X+1)
  let budget := (2*q+p*p+p).comp size
  obtain ⟨B,hB,hBudget⟩ := polynomial_eval_le_exp_protocolScale budget
  refine ⟨B,hB,?_⟩
  intro lam C μ pub K J M
  let x := commonInput lam C
  have hInput : x.length = 2*(lam+C.encode.length+1) := by
    simp only [x,commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  have hEval : budget.eval (lam+C.encode.length) = 2*q.eval x.length+p.eval x.length*p.eval x.length+p.eval x.length := by
    simp only [budget,Polynomial.eval_comp,size,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_ofNat,Polynomial.eval_one,← hInput]
  obtain ⟨hDefect,hGrid,hAttempts⟩ := protocol_preparation_counts hFront lam C
  have hPositive : 1 ≤ K := by
    change 1 ≤ pub.side*pub.side
    have hModes : pub.modes.length = pub.side*pub.side := (protocolPreparationPublicSetup_valid lam C).2.2.2.2
    have hMu : 1 ≤ μ := by unfold μ; delta protocolScale; omega
    change 8*μ ≤ pub.modes.length at hDefect
    omega
  have hRounds : V.rounds x ≤ p.eval x.length := by
    have h := hp x
    omega
  have hCap : V.msgBound x ≤ p.eval x.length := by
    have h := hp x
    omega
  have hCoreClock : V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C := hClock lam C
  have hK : K ≤ p.eval x.length := hGrid.trans (hAttempts.trans ((show front.rounds x ≤ V.rounds x by omega).trans hRounds))
  have hJ : J ≤ q.eval x.length := by
    have h := hq x
    rw [hCode lam C] at h
    exact (cvqcPrivate7_preparationJobs_le_code_length _).trans h
  have hM : M ≤ p.eval x.length*p.eval x.length := by
    apply Nat.mul_le_mul
    · exact (show protocolThroughTargetRounds lam C ≤ V.rounds x by omega).trans hRounds
    · exact (hFit lam C).2.2.trans hCap
  have hK' : K ≤ budget.eval (lam+C.encode.length) := by rw [hEval]; omega
  have hJM : 2*J+M ≤ budget.eval (lam+C.encode.length) := by rw [hEval]; omega
  refine ⟨hPositive,?_,?_⟩
  · exact (by exact_mod_cast hK' : (K : ℝ) ≤ ((budget.eval (lam+C.encode.length) : ℕ) : ℝ)).trans
      (hBudget lam C.encode.length)
  · exact (by exact_mod_cast hJM : (2*J+M : ℝ) ≤ ((budget.eval (lam+C.encode.length) : ℕ) : ℝ)).trans
      (hBudget lam C.encode.length)

/-- The original counts, cutoff and code distance make the weighted native
error at most `4 exp(-μ)` above a fixed security threshold. -/
theorem protocolNativeWeightedError_eventually_le {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam →
      let μ := protocolScale lam C.encode.length
      let p := protocolPreparationPublicSetup lam C
      let K := p.side*p.side
      let J := (protocolPreparationJobs lam C).length
      let M := protocolNativeCheckedBitCap lam C
      let d := 8*μ
      let t := 256*d
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ) ≤ 4*Real.exp (-(μ : ℝ)) := by
  obtain ⟨B,hB,hCounts⟩ := protocolNativeCounts_le_exp hFront hV hFit hClock
  obtain ⟨threshold,hThreshold⟩ := exists_nat_ge (16*(2570+9*B))
  refine ⟨threshold,?_⟩
  intro lam C hLam μ pub K J M d t
  obtain ⟨hK,hKExp,hCountExp⟩ := hCounts lam C
  have hMu : 1 ≤ μ := by unfold μ; delta protocolScale; omega
  have hLamMu : lam ≤ μ := by unfold μ; delta protocolScale; omega
  have hDistance : μ^3 ≤ 3^Nat.clog 3 (μ^3) := Nat.le_pow_clog (by decide) _
  have hExp := factorizableNative_weighted_parameter_bound μ K (μ^3) (3^Nat.clog 3 (μ^3)) J M B
    hMu hK hB hKExp hCountExp le_rfl hDistance
  refine hExp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hR : (1 : ℝ) ≤ μ := by exact_mod_cast hMu
  have hMuThreshold : (threshold : ℝ) ≤ μ := by exact_mod_cast hLam.trans hLamMu
  have hGap : 0 ≤ (μ : ℝ)/16-(2570+9*B) := by linarith
  nlinarith only [mul_nonneg (sq_nonneg (μ : ℝ)) hGap,
    mul_nonneg (show (0 : ℝ) ≤ μ by positivity) (sub_nonneg.mpr hR)]

/-- The signed output comparison for the original verifier, including the
acceptance test and its centered native error on the compiled alphabet. -/
def ProtocolNativeSignedOutputBound (V : ClassicalVerifier) (A : ℝ) : Prop :=
  ∀ q : Polynomial ℕ, ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
  ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
  ∀ D : QDistinguisher, D.size ≤ q.eval (lam+C.encode.length) →
  let μ := protocolScale lam C.encode.length
  let p := protocolPreparationPublicSetup lam C
  let K := p.side*p.side
  let J := (protocolPreparationJobs lam C).length
  let M := protocolNativeCheckedBitCap lam C
  let d := 8*μ
  let t := 256*d
  let compiled := compiledTargetCircuit lam C
  let actual := outDist V P lam C
  let εsrc := A*Real.exp (-(μ : ℝ))
  ∃ Y : Qubits compiled.outW.length → ℂ,
    let value := finiteNativeOutput (nativeOutputBits compiled.outW.length) (fun o => (Y o).re)
    |acceptedExpectation D (fun s => actual (some s)-value s)| ≤ εsrc ∧
    |acceptedExpectation acceptedFlagDistinguisher (fun s => actual (some s)-value s)| ≤ εsrc ∧
    acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)

/-- A single stopped signed output comparison controls both the weighted
test and the verifier's acceptance mass. Its native centered error uses
the actual grid, chronological rounds and compiled terminal alphabet. -/
theorem protocolNativeSoundness_of_signedOutput {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (A : ℝ)
    (hSigned : ProtocolNativeSignedOutputBound V A) :
    ∀ q : Polynomial ℕ, ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      ∀ D : QDistinguisher, D.size ≤ q.eval (lam+C.encode.length) →
      let actual := outDist V P lam C
      advantage D actual (sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) (actual none)) ≤
        (2*A+4)*Real.exp (-(protocolScale lam C.encode.length : ℝ)) := by
  obtain ⟨nativeThreshold,hNative⟩ := protocolNativeWeightedError_eventually_le hFront hV hFit hClock
  intro q
  obtain ⟨sourceThreshold,hSource⟩ := hSigned q
  refine ⟨max sourceThreshold nativeThreshold,?_⟩
  intro lam C hLam hC P hP D hD actual
  obtain ⟨Y,hDirect,hFlag,hL1⟩ := hSource lam C ((le_max_left _ _).trans hLam) hC P hP D hD
  let μ := protocolScale lam C.encode.length
  let compiled := compiledTargetCircuit lam C
  have hDecay := hNative lam C ((le_max_right _ _).trans hLam)
  have hAdv := advantage_le_of_finite_native_output (nativeOutputBits compiled.outW.length) D actual
    (outDist_hasSum V P lam C) compiled.outputDist compiled.outputDist_nonneg compiled.sum_outputDist Y
    (A*Real.exp (-(μ : ℝ))) (4*Real.exp (-(μ : ℝ))) hDirect hFlag (hL1.trans hDecay)
  rw [compiledTarget_finiteNativeOutput lam C] at hAdv
  exact hAdv.trans (by ring_nf; exact le_rfl)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedTerminalSuffix


set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- Two accepted original preparation paths with the same decoded
later tape and selected terminal pad rows have the same literal
continuation at the disclosure, Four, CCZ and target clocks. -/
theorem protocolSelectedTerminal_suffix_callbacks
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let prep := front.rounds x
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary leftTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let after := V.rounds x-prep
    left.length = prep → right.length = prep →
    (front.output (front.view x leftTape left)).isSome = true →
    (front.output (front.view x rightTape right)).isSome = true →
    leftTape.drop boundary = rightTape.drop boundary →
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p) →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail))) := by
  intro x prep boundary plans p copies jobs reveals v after hLeft hRight hPassL hPassR hTape hPads
  let cut := prep+1
  let middle := beforeCCZ.rounds x
  let target := prior.rounds x
  let finish := V.rounds x
  have hBefore : middle = cut+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
  have hTargetClock : target = cut+protocolThroughCCZRounds lam C := (hClocks lam C).1
  have hEndClock : finish = cut+protocolThroughTargetRounds lam C := (hClocks lam C).2
  have hMiddle : cut ≤ middle := by omega
  have hMidPrior : middle ≤ target := by rw [hBefore,hTargetClock,protocolThroughCCZRounds]; omega
  have hFinish : cut ≤ finish := by omega
  obtain ⟨_,_,hReveal,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary
    leftTape rightTape le_rfl hTape
  have hEqualLen (tail : Transcript) : (left++tail).length = (right++tail).length := by
    simp only [List.length_append,hLeft,hRight]
  have hAtLen (tail : Transcript) : (left++tail).length = prep+tail.length := by simp [hLeft]
  have hRaw (W : ClassicalVerifier) (tail : Transcript) (j : ℕ) (hj : prep ≤ j) :
      ((left++tail).getD j ([],[])).2.take (W.msgBound x) = ((right++tail).getD j ([],[])).2.take (W.msgBound x) := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (hLeft.symm ▸ hj),
      List.getElem?_append_right (hRight.symm ▸ hj),hLeft,hRight]
  have hTrims (tail : Transcript) (j : ℕ) (hj : prep ≤ j) :
      (left++tail).take j = left++tail.take (j-prep) ∧ (right++tail).take j = right++tail.take (j-prep) := by
    constructor
    · rw [List.take_append,List.take_of_length_le (hLeft.symm ▸ hj),hLeft]
    · rw [List.take_append,List.take_of_length_le (hRight.symm ▸ hj),hRight]
  have hTakeL (tail : Transcript) : (left++tail).take prep = left := by rw [← hLeft,List.take_append_length]
  have hTakeR (tail : Transcript) : (right++tail).take prep = right := by rw [← hRight,List.take_append_length]
  have hPrepL (tail : Transcript) : (front.output (front.view x leftTape ((left++tail).take prep))).isSome = true := by
    rw [hTakeL]
    exact hPassL
  have hPrepR (tail : Transcript) : (front.output (front.view x rightTape ((right++tail).take prep))).isSome = true := by
    rw [hTakeR]
    exact hPassR
  obtain ⟨hGeo,hBase,hFit⟩ := hLayout lam C
  let base := (physicalBase x).length
  let ambient := (Pprep lam C).n
  obtain ⟨perm,roster,hRoster,hBankL,hBankR⟩ :=
    protocolCCZBank_of_selectedTerminalKeys hFront hAuth hFrontMsg lam C leftTape rightTape left right base ambient
      hGeo hBase (hFit leftTape) hLeft.ge hRight.ge
      (by rwa [List.take_of_length_le hLeft.le]) (by rwa [List.take_of_length_le hRight.le]) hTape hPads
  have hBank (W : ClassicalVerifier) (hEq : W.msgBound = V.msgBound) (tail : Transcript) :
      ∃ perm roster, roster.length = (protocolPreparationJobs lam C).length ∧
        bank (W.view x leftTape (left++tail)) = tup [perm,tup roster] ∧
        bank (W.view x rightTape (right++tail)) = tup [perm,tup roster] := by
    have hLen : prep ≤ (left++tail).length := by rw [hAtLen]; omega
    have hLenR : prep ≤ (right++tail).length := hEqualLen tail ▸ hLen
    have hGrowL := protocolCCZBank_takeFront hFront hAuth hFrontMsg lam C leftTape (left++tail) base ambient
      hGeo hBase (hFit leftTape) hLen (hPrepL tail)
    have hGrowR := protocolCCZBank_takeFront hFront hAuth hFrontMsg lam C rightTape (right++tail) base ambient
      hGeo hBase (hFit rightTape) hLenR (hPrepR tail)
    rw [hTakeL] at hGrowL
    rw [hTakeR] at hGrowR
    refine ⟨perm,roster,hRoster,?_,?_⟩
    · simpa only [ClassicalVerifier.view,hEq] using hGrowL.symm.trans hBankL
    · simpa only [ClassicalVerifier.view,hEq] using hGrowR.symm.trans hBankR
  have hBeforeCap : beforeCCZ.msgBound = V.msgBound := hRun.2.2.2.2.2.symm.trans hMsg.symm
  have hFourAt (tail : Transcript) :
      beforeCCZ.next (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.next (beforeCCZ.view x rightTape (right++tail)) ∧
      beforeCCZ.output (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.output (beforeCCZ.view x rightTape (right++tail)) := by
    have hLen : prep ≤ (left++tail).length := by rw [hAtLen]; omega
    exact hFour lam C leftTape rightTape (left++tail) (right++tail) hLen (hEqualLen tail) ⟨hReveal,hOrder⟩
      ((hPrepL tail).trans (hPrepR tail).symm) (fun _ => hBank beforeCCZ hBeforeCap tail)
      (fun j hj => hRaw beforeCCZ tail j (Nat.le_of_succ_le hj))
  have hCCZAt (tail : Transcript) (hLen : middle ≤ (left++tail).length) :
      ((left++tail).length < target → prior.next (prior.view x leftTape (left++tail)) =
        prior.next (prior.view x rightTape (right++tail))) ∧
      prior.output (prior.view x leftTape (left++tail)) = prior.output (prior.view x rightTape (right++tail)) ∧
      retained (prior.view x leftTape (left++tail)) = retained (prior.view x rightTape (right++tail)) := by
    have hPair := hTrims tail middle ((Nat.le_succ prep).trans hMiddle)
    have hAccepted := (hFourAt (tail.take (middle-prep))).2
    rw [← hPair.1,← hPair.2] at hAccepted
    obtain ⟨hNext,hOut,hRetained⟩ := hCCZ lam C leftTape rightTape (left++tail) (right++tail) hLen (hEqualLen tail)
      hOrder ((hPrepL tail).trans (hPrepR tail).symm) hAccepted
      (fun _ => by obtain ⟨perm,roster,_,hL,hR⟩ := hBank prior hMsg.symm tail; exact hL.trans hR.symm)
      (fun j hj => hRaw prior tail j ((Nat.le_succ prep).trans (hMiddle.trans hj)))
    exact ⟨hNext,hOut,hRetained (hPrepL tail)⟩
  have hTargetAt (tail : Transcript) (hLen : target ≤ (left++tail).length) :
      (finish ≤ (left++tail).length → V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
      ((prior.output (prior.view x leftTape ((left++tail).take target))).isSome = true →
        (left++tail).length < finish → V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail))) := by
    have hPair := hTrims tail target ((Nat.le_succ prep).trans (hMiddle.trans hMidPrior))
    have hAccepted := (hCCZAt (tail.take (target-prep)) (by
      rw [← hPair.1,List.length_take,Nat.min_eq_left hLen]
      exact hMidPrior)).2.1
    rw [← hPair.1,← hPair.2] at hAccepted
    apply hTarget lam C leftTape rightTape (left++tail) (right++tail) hLen (hEqualLen tail)
      (congrArg Option.isSome hAccepted) hOrder
    · intro _
      obtain ⟨perm,roster,_,hL,hR⟩ := hBank V rfl tail
      have hRetained := (hCCZAt tail (hMidPrior.trans hLen)).2.2
      exact ⟨hL.trans hR.symm,by simpa only [ClassicalVerifier.view, hMsg] using hRetained⟩
    · intro j hj
      exact hRaw V tail j ((Nat.le_succ prep).trans (hMiddle.trans hj))
  constructor
  · intro tail ht
    have hL : (left++tail).length = finish := by rw [hAtLen,ht]; change prep+(finish-prep) = finish; omega
    exact (hTargetAt tail (by rw [hL,hTargetClock,hEndClock,protocolThroughTargetRounds]; omega)).1 hL.ge
  · intro tail ht hExtra
    have hFin : (left++tail).length < finish := by rw [hAtLen]; change tail.length < finish-prep at ht; omega
    by_cases hBeforeCCZ : (left++tail).length < middle
    · have hBefore := hBeforeCCZ.trans_le hMidPrior
      rw [hNextPrior lam C leftTape _ hBefore,hNextPrior lam C rightTape _ (by rwa [← hEqualLen tail]),
        hRun.2.2.2.2.1 x leftTape _ hBeforeCCZ,
        hRun.2.2.2.2.1 x rightTape _ (by rwa [← hEqualLen tail])]
      exact (hFourAt tail).1
    by_cases hPrior : (left++tail).length < target
    · rw [hNextPrior lam C leftTape _ hPrior,hNextPrior lam C rightTape _ (by rwa [← hEqualLen tail])]
      exact (hCCZAt tail (Nat.le_of_not_gt hBeforeCCZ)).1 hPrior
    · have hLen := Nat.le_of_not_gt hPrior
      obtain ⟨extra,_,hPass⟩ := hExtra
      have hp := hAcceptPrior lam C leftTape (left++tail++extra) hPass
      have hTake : ((left++tail)++extra).take target = (left++tail).take target := by
        rw [List.take_append,show target-(left++tail).length = 0 by omega,List.take_zero,List.append_nil]
      change (prior.output (prior.view x leftTape (((left++tail)++extra).take target))).isSome = true at hp
      rw [hTake] at hp
      exact (hTargetAt tail hLen).2 hp hFin

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalFourAuthenticatedRoster


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ TrapCode Distillation

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

/-- The completed preparation history fixes the typed Four roster and the
original key records used by the final verifier. The later disclosure and
all subsequent raw replies leave those records and the Four context fixed. -/
theorem of_accepted_front_with_original_keys
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary tape)
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let jobs := protocolPreparationJobs lam C
    let π := protocolPrivatePermutation lam C boundary tape
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let keys := protocolCCZRecordedKeys S V lam C boundary tape history p
    let cut := front.rounds x
    history.length = cut → (front.output (front.view x tape history)).isSome = true →
    Nonempty (FourRosterReplay v depth bits base ambient sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys) ∧
    ∀ q : Transcript, q.take cut = history →
      protocolCCZRecordedKeys S V lam C boundary tape q p = keys ∧
      context (beforeCCZ.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys := by
  intro x μ v depth bits boundary base ambient p sourceRounds jobs π tapes keys cut hLength hAccept
  obtain ⟨hGeo,hBase,hWires⟩ := hLayout lam C
  have hTake : history.take cut = history := List.take_of_length_le hLength.le
  obtain ⟨⟨R⟩,hCtx⟩ := of_accepted_front hFront hAuth hFrontCap hContext lam C tape history base ambient
    hGeo hBase (hWires tape) hLength.ge (hTake.symm ▸ hAccept)
  have hKeys : protocolCCZRecordedKeys S beforeCCZ lam C boundary tape history p = keys :=
    protocolCCZRecordedKeys_cap S beforeCCZ V hCap.symm lam C boundary tape history p
  refine ⟨⟨hKeys ▸ R⟩,?_⟩
  intro q hPrefix
  have hStable : protocolCCZRecordedKeys S V lam C boundary tape (q.take cut) p =
      protocolCCZRecordedKeys S V lam C boundary tape q p :=
    protocolCCZRecordedKeys_takeFront hFront V lam C tape q
  rw [hPrefix] at hStable
  have hSufficient : cut ≤ q.length := by
    have he := congrArg List.length hPrefix
    rw [List.length_take,hLength] at he
    exact he.symm.trans_le (Nat.min_le_right _ _)
  exact ⟨hStable.symm,(hCtx q hSufficient (hPrefix.trans hTake.symm)).trans
    (congrArg (contextWord v depth bits base sourceRounds π jobs tapes) hKeys)⟩

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalFourPriorGuard


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

/-- A passing original front and CCZ verdict imply the literal
decoration verdict, including transcripts at an earlier clock. -/
theorem protocolAcceptedPrior_passesDecoration
    {front beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained reveal send check : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourStageState front beforeCCZ reveal send check)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) :
    let x := commonInput lam C
    let cut := front.rounds x
    let mid := beforeCCZ.rounds x
    let finish := prior.rounds x
    finish = cut+1+protocolThroughCCZRounds lam C →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    (prior.output (prior.view x tape (tr.take finish))).isSome = true →
      (beforeCCZ.output (beforeCCZ.view x tape (tr.take mid))).isSome = true := by
  intro x cut mid finish hFinish hFront hPrior
  have hMid : mid = cut+1+protocolFourAndGadgetRounds lam C := hCCZ.2.2.2.1 lam C
  have hCutMid : cut ≤ mid := by rw [hMid]; omega
  have hMidFinish : mid ≤ finish := by rw [hMid,hFinish,protocolThroughCCZRounds]; omega
  by_cases hFit : cut ≤ tr.length
  · have hLen : (tr.take cut).length = cut := by rw [List.length_take,Nat.min_eq_left hFit]
    obtain ⟨R,_,_,_,hReplay⟩ := hCCZ.2.1 lam C tape (tr.take cut) hLen hFront
    have hCut : (tr.take finish).take cut = tr.take cut := by
      rw [List.take_take,Nat.min_eq_left (hCutMid.trans hMidFinish)]
    have hTake : (tr.take finish).take mid = tr.take mid := by
      rw [List.take_take,Nat.min_eq_left hMidFinish]
    have hVerdict := (hReplay (tr.take finish) hCut).2.2.1
    change prior.output (prior.view x tape (tr.take finish)) =
      (if (beforeCCZ.output (beforeCCZ.view x tape ((tr.take finish).take mid))).isSome then _ else none) at hVerdict
    rw [hTake] at hVerdict
    cases he : (beforeCCZ.output (beforeCCZ.view x tape (tr.take mid))).isSome
    · simp only [he,Bool.false_eq_true,if_false] at hVerdict
      rw [hVerdict] at hPrior
      contradiction
    · rfl
  · have hShort : tr.length ≤ mid := (Nat.le_of_not_ge hFit).trans hCutMid
    have hCompleted : min (tr.length-(cut+1)) (protocolFourAndGadgetRounds lam C) = 0 := by
      rw [Nat.sub_eq_zero_of_le ((Nat.le_of_not_ge hFit).trans (Nat.le_succ _)),Nat.zero_min]
    have hState := (hFour lam C tape tr (fun _ => true) (by
      intro i hi
      change i < min (tr.length-(cut+1)) (protocolFourAndGadgetRounds lam C) at hi
      rw [hCompleted] at hi
      omega)).2
    change beforeCCZ.output (beforeCCZ.view x tape tr) =
      (if (front.output (front.view x tape (tr.take cut))).isSome &&
        ((List.range (min (tr.length-(cut+1)) (protocolFourAndGadgetRounds lam C))).map (fun _ => true)).all id
      then some [] else none) at hState
    rw [List.take_of_length_le hShort,hState,hFront,hCompleted]
    rfl

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeDecodedOrderFields


set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10500
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout HNTest.NativeMeasurement
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate11_jobCoinSlot (depth : ℕ) (k : PreparationTreeKind) : PreparationCoinSlot :=
  ⟨1,k.copies depth,k.copies depth⟩

private def cvqcPrivate11_preparationSlotTableHead (first : PreparationCoinSlot) (xs : List PreparationCoinSlot)
    (F : PreparationCoinSlot → Type) :
    ((i : Fin (first::xs).length) → F ((first::xs)[i])) ≃ (F first × ((i : Fin xs.length) → F (xs[i]))) where
  toFun f := (f 0,fun i => f i.succ)
  invFun y := Fin.cons (α := fun i : Fin (xs.length+1) => F ((first::xs)[i])) y.1 y.2
  left_inv f := by
    funext i
    cases i using Fin.cases <;> rfl
  right_inv y := rfl

private def cvqcPrivate11_preparationMappedSlotFields {A : Type} (make : A → PreparationCoinSlot) (xs : List A)
    (F : PreparationCoinSlot → Type) :
    ((j : Fin (xs.map make).length) → F (xs.map make)[j]) ≃ ((j : Fin xs.length) → F (make xs[j])) where
  toFun f j := Equiv.cast (congrArg F (List.getElem_map ..))
    (f ⟨j.val,by simpa only [List.length_map] using j.isLt⟩)
  invFun f j := (Equiv.cast (congrArg F (List.getElem_map ..))).symm
    (f ⟨j.val,by simpa only [List.length_map] using j.isLt⟩)
  left_inv f := by
    funext j
    exact Equiv.symm_apply_apply (Equiv.cast (congrArg F (List.getElem_map ..))) _
  right_inv f := by
    funext j
    exact Equiv.apply_symm_apply (Equiv.cast (congrArg F (List.getElem_map ..))) _

private def cvqcPrivate11_preparationRankFields (lam : ℕ) (C : TargetCircuit) (F : PreparationCoinSlot → Type) :
    let μ := protocolScale lam C.encode.length
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first : PreparationCoinSlot := ⟨0,3*7^Nat.clog 3 (μ^3),0⟩
    let slots := protocolPreparationCoinSlots lam C
    ((i : Fin slots.length) → F slots[i]) ≃
      (F first × ((j : Fin (protocolPreparationJobs lam C).length) →
        F (cvqcPrivate11_jobCoinSlot depth (protocolPreparationJobs lam C)[j]))) := by
  intro μ depth first slots
  let js := protocolPreparationJobs lam C
  let tail := js.map (cvqcPrivate11_jobCoinSlot depth)
  let tails : ((j : Fin tail.length) → F tail[j]) ≃ ((j : Fin js.length) → F (cvqcPrivate11_jobCoinSlot depth js[j])) :=
    cvqcPrivate11_preparationMappedSlotFields (cvqcPrivate11_jobCoinSlot depth) js F
  exact (cvqcPrivate11_preparationSlotTableHead first tail F).trans ((Equiv.refl _).prodCongr tails)

/-- The literal exact slot coins consist of one order bit per
original job, independent of the corresponding color words. -/
def protocolPreparationExactCoinFields (lam : ℕ) (C : TargetCircuit) :
    let μ := protocolScale lam C.encode.length
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    PreparationExactCoins (protocolPreparationCoinSlots lam C) ≃
      ((Qubits 0 × Qubits 0) × ((Fin jobs.length → Bool) ×
        ((j : Fin jobs.length) → Qubits (jobs[j].copies depth)))) := by
  intro μ depth jobs
  let split (j : Fin jobs.length) : (cvqcPrivate11_jobCoinSlot depth jobs[j]).Exact ≃ Bool × Qubits (jobs[j].copies depth) :=
    (Equiv.funUnique (Fin 1) Bool).prodCongr (Equiv.refl _)
  let independent : ((j : Fin jobs.length) → Bool × Qubits (jobs[j].copies depth)) ≃
      ((Fin jobs.length → Bool) × ((j : Fin jobs.length) → Qubits (jobs[j].copies depth))) :=
    ⟨fun a => (fun j => (a j).1,fun j => (a j).2),fun a j => (a.1 j,a.2 j),
      by intro a; funext j; exact Prod.eta _,fun a => Prod.eta _⟩
  exact (cvqcPrivate11_preparationRankFields lam C PreparationCoinSlot.Exact).trans
    ((Equiv.refl _).prodCongr ((Equiv.piCongrRight split).trans independent))

/-- The shared code permutation and each original run's independent
priority permutation are the separate decoded rank coordinates. -/
def protocolPreparationPermutationFields (lam : ℕ) (C : TargetCircuit) :
    let μ := protocolScale lam C.encode.length
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let v := Nat.clog 3 (μ^3)
    let jobs := protocolPreparationJobs lam C
    PreparationPermutations (protocolPreparationCoinSlots lam C) ≃
      (Equiv.Perm (Fin (3*7^v)) × ((j : Fin jobs.length) → Equiv.Perm (Fin (jobs[j].copies depth)))) :=
  cvqcPrivate11_preparationRankFields lam C PreparationCoinSlot.Order

/-- The verifier's one shared code permutation is the first independent
permutation coordinate of the encoded exact rank experiment. -/
theorem protocolPreparationPermutationFields_encoded (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    ∀ (exactBits : PreparationExactCoins slots) (π : PreparationPermutations slots),
      protocolPrivatePermutation lam C earlier.length (earlier++List.ofFn (encodePreparationCoins slots bits exactBits π)) =
        (protocolPreparationPermutationFields lam C π).1 := by
  intro slots bits exactBits π
  have h := protocolPreparationCoinSlots_permutation lam C earlier (encodePreparationCoins slots bits exactBits π)
  rw [decodePreparationCoins_encode] at h
  exact h

private abbrev cvqcPrivate11_OtherJobs (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (protocolPreparationJobs lam C).length // j ∉ Set.range (targetCCZOrderJob lam C)}

/-- The target CCZ order bits are an independent subarray of the
decoded job bits. Its complement retains the exact order bits on
all other preparation jobs. -/
noncomputable def protocolTargetDecodedOrderFields (lam : ℕ) (C : TargetCircuit) :
    (Fin (protocolPreparationJobs lam C).length → Bool) ≃
      (((TargetCCZIndex lam C × Fin 3) → Bool) × (cvqcPrivate11_OtherJobs lam C → Bool)) :=
  let e := targetCCZOrderJob lam C
  let p := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range e)
  (Equiv.arrowCongr p.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem protocolTargetDecodedOrderFields_read (lam : ℕ) (C : TargetCircuit)
    (order : Fin (protocolPreparationJobs lam C).length → Bool) (i : TargetCCZIndex lam C) (g : Fin 3) :
    (protocolTargetDecodedOrderFields lam C order).1 (i,g) = order (targetCCZOrderJob lam C (i,g)) := rfl

private theorem cvqcPrivate11_exact_cast_first {s t : PreparationCoinSlot} (h : s = t) (g : s.Exact × s.Order) :
    (h ▸ g : t.Exact × t.Order).1 = Equiv.cast (congrArg PreparationCoinSlot.Exact h) g.1 := by
  cases h
  rfl

/-- On the original contiguous word the verifier's order table reads
exactly the order component of each decoded job's private bits. -/
theorem protocolPreparationExactCoinFields_order (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let jobs := protocolPreparationJobs lam C
    ∀ (seed : Qubits (slots.map (fun s => s.width bits)).sum) (j : Fin jobs.length),
      (protocolDistillationOrderTable lam C earlier.length (earlier++List.ofFn seed)).getD j.val false =
        (protocolPreparationExactCoinFields lam C (decodePreparationCoins slots bits seed).1).2.1 j := by
  intro slots bits jobs seed j
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let k := jobs[j]
  let site : Fin slots.length := ⟨j.val+1,by
    simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map]
    exact Nat.succ_lt_succ j.isLt⟩
  let s := cvqcPrivate11_jobCoinSlot depth k
  have hSlot : slots[site] = s := by
    change (⟨0,3*7^Nat.clog 3 (μ^3),0⟩ :: jobs.map (cvqcPrivate11_jobCoinSlot depth))[j.val+1] = s
    rw [List.getElem_cons_succ,List.getElem_map]
    rfl
  let first : Fin s.before := ⟨0,by exact Nat.zero_lt_one⟩
  let word : Qubits (s.width bits) := congrArg (fun S : PreparationCoinSlot => S.width bits) hSlot ▸
    preparationSlotWords slots bits seed site
  obtain ⟨hWord,hDecode⟩ := protocolPreparationCoinSlots_runWord lam C earlier seed j
  have hWord' : (protocolPreparationRunTapes lam C earlier.length (earlier++List.ofFn seed))[j.val]? =
      some (List.ofFn word) := hWord
  have hFirst : (List.ofFn word).getD 0 false = (s.decode bits word).1.1 first :=
    (preparationRunTapeFromWord_decoded k depth bits word).1
  unfold protocolDistillationOrderTable
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,hWord',Option.map_some,Option.getD_some,hFirst]
  have hStored : (s.decode bits word).1 = Equiv.cast (congrArg PreparationCoinSlot.Exact hSlot)
      ((decodePreparationCoins slots bits seed).1 site) :=
    (congrArg Prod.fst hDecode).trans (cvqcPrivate11_exact_cast_first hSlot _)
  exact (congrArg (fun u : s.Exact => u.1 first) hStored).trans (by rfl)

/-- Target CCZ requests read the genuine independent order coordinates
of the exact decoded rank experiment. -/
theorem protocolTargetDecodedOrderFields_encoded_read (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    ∀ (exactBits : PreparationExactCoins slots) (π : PreparationPermutations slots)
      (i : TargetCCZIndex lam C) (g : Fin 3),
      let tape := earlier++List.ofFn (encodePreparationCoins slots bits exactBits π)
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C earlier.length tape) g =
      (protocolTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C exactBits).2.1).1 (i,g) := by
  intro slots bits exactBits π i g tape
  let j := targetCCZOrderJob lam C (i,g)
  unfold targetCCZSecretOrder
  change (protocolDistillationOrderTable lam C earlier.length tape).getD j.val false = _
  rw [protocolTargetDecodedOrderFields_read]
  have h := protocolPreparationExactCoinFields_order lam C earlier (encodePreparationCoins slots bits exactBits π) j
  rw [decodePreparationCoins_encode] at h
  exact h

end QSampVerif

end


