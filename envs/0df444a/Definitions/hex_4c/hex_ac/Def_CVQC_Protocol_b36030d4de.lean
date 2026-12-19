-- Prove2me | Definitions.hex_4c.hex_ac.Def_CVQC_Protocol_b36030d4de
-- name    : CVQC_Protocol_b36030d4de
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:42:30.935778+00:00
-- url     : https://prove2.me/theorems/4cacd79d-7c48-520d-ace5-ceb6d397090d
-- title:
--   Weighted Source Tape Paths
-- statement:
--   - **Weighted Source Tape Paths.** The actual accepted test has a fixed-source path expression with exact original suffix randomness, setup tape, cipher choices and the two raw replies per attempt. All source cipher weights are carried by the physical first-response amplitudes.
--   - **Marked Moment Scale.** The original verifier's source horizon has a linear exponential bound in the security scale, including the whole ordered retained grid.
--   - **Selected Terminal Equality.** Compare the retained terminal pad rows in each disclosed job and leaf position. Other rows of the original terminal tape are unrestricted.
--   - **Terminal Key Replay.** The serialized terminal record is exactly the two specialized pad bits from the full replay used to identify the selected leaf's quantum output.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolWeightedSourceTapePaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolWeightedSourceTapePaths.lean), [Lem_QSampVerif_ProtocolMarkedMomentScale](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolMarkedMomentScale.lean), [Lem_QSampVerif_ProtocolSelectedTerminalEquality](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedTerminalEquality.lean), [Lem_QSampVerif_ProtocolTerminalKeyReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTerminalKeyReplay.lean), [Lem_QSampVerif_ProtocolHonestTapeEvent](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestTapeEvent.lean), [Lem_QSampVerif_ProtocolHonestTargetSplice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestTargetSplice.lean), [Lem_QSampVerif_ProtocolHonestRetainedEvent](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestRetainedEvent.lean), [Lem_QSampVerif_ProtocolSharedHorizonInitial](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSharedHorizonInitial.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolWeightedSourceTapePaths.lean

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

import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_43.hex_27.Def_CVQC_QuantumCircuits_69a35964f8
import Definitions.hex_0b.hex_55.Def_CVQC_StatePreparation_c38c26c3f8
import Definitions.hex_13.hex_b6.Def_CVQC_StatePreparation_e217c9ddf7
import Definitions.hex_6e.hex_5c.Def_CVQC_StatePreparation_1cf1d0a1de
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d
import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_b5.hex_48.Def_CVQC_TargetCircuit_cd17c11093
import Definitions.hex_4d.hex_e5.Def_CVQC_StatePreparation_deaa8d9a3e
import Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolWeightedSourceTapePaths


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped Matrix BigOperators Classical

private theorem cvqcPrivate1_fairAverage_width_cast {a b : ℕ} (h : a = b) (f : Qubits a → ℝ) :
    rspFairAverage f = rspFairAverage (fun tape : Qubits b => f (tape ∘ Fin.cast h)) := by
  subst b
  rfl

/-- The actual accepted test has a fixed-source path expression with
exact original suffix randomness, setup tape, cipher choices and the two
raw replies per attempt. All source cipher weights are carried by the
physical first-response amplitudes. -/
theorem acceptedExpectation_protocolNativeSource_reindex {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (width W : ℕ)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hNext : ∀ tape (tr : Transcript), tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr))
    (hWidth : ∀ (seed : Qubits (V.coinLen (commonInput lam C))) (tr : Transcript),
      let x := commonInput lam C
      tr.length = V.rounds x → ∀ s : Str, V.output (V.view x (List.ofFn seed) tr) = some s → s.length = width) :
    let x := commonInput lam C
    let N := protocolPreparationPublicAttempts lam C
    let μ := protocolScale lam C.encode.length
    let κ := μ^b
    let L := protocolSourceDepth
    let bits := protocolCoinPrecision μ
    let sourceWidth := N*rspAttemptCoinWidth S κ L bits
    ∀ hTape : V.coinLen x = sourceWidth+W,
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let cipher := rspCoinTapeSections S κ L bits N
    let all := qubitsAppendEquiv sourceWidth W
    let tapeOf (base : Fin N → RSPAttemptSetupCoins bits) (crypto : Fin N → RSPAttemptCipherCoins S κ L)
        (extra : Qubits W) : Str :=
      List.ofFn (all.symm (cipher.symm (base,crypto),extra) ∘ Fin.cast hTape)
    acceptedExpectation D (fun s => outDist V P lam C (some s)) =
      (((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹) *
        ∑ extra : Qubits W, ∑ base : Fin N → RSPAttemptSetupCoins bits, ∑ crypto : Fin N → RSPAttemptCipherCoins S κ L,
          ∑ path : AttemptPath P 0 N,
            let tape := tapeOf base crypto extra
            let msg := protocolNativeSourceMessage S b suffix offset family lam C tape
            let data := weightedAttemptPathState P msg (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path (zeroState P.n)
            let tr := attemptPathTranscript P msg 0 N path
            let next := fun h => (V.next (V.view x tape h)).take (V.msgBound x)
            let output := fun h => nativeOutputWord width (V.output (V.view x tape h))
            let weight := fun o => D.accept (some (nativeOutputBits width o))
            (nativeAcceptedWeightedEffect P next output (2*N) (V.rounds x-2*N) tr weight *
              Matrix.vecMulVec data (star data)).trace.re := by
  intro x N μ κ L bits sourceWidth hTape setupWidth cipher all tapeOf
  let oldTape (tape : Qubits (V.coinLen x)) : Str := List.ofFn tape
  let newTape (tape : Qubits (sourceWidth+W)) : Str := oldTape (tape ∘ Fin.cast hTape)
  let message (tape : Str) := protocolNativeSourceMessage S b suffix offset family lam C tape
  let weight := fun o => D.accept (some (nativeOutputBits width o))
  let effect (tape : Str) (tr : Transcript) :=
    nativeAcceptedWeightedEffect P (fun h => (V.next (V.view x tape h)).take (V.msgBound x))
      (fun h => nativeOutputWord width (V.output (V.view x tape h))) (2*N) (V.rounds x-2*N) tr weight
  let G (tape : Qubits (V.coinLen x)) :=
    ∑ path : Path P 0 (2*N), let p := oldTape tape
      let ψ := pathState P (message p) 0 (2*N) path (zeroState P.n)
      (effect p (pathTranscript P (message p) 0 (2*N) path) * Matrix.vecMulVec ψ (star ψ)).trace.re
  have hActual := acceptedExpectation_protocolNativeSource hFront hCap D P lam C width hRounds hNext hWidth
  change acceptedExpectation D (fun s => outDist V P lam C (some s)) = rspFairAverage G at hActual
  rw [hActual,cvqcPrivate1_fairAverage_width_cast hTape]
  exact nativeWeightedSourceTapePaths S κ L bits N W P (message ∘ newTape) (effect ∘ newTape) (zeroState P.n)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolMarkedMomentScale


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel

attribute [local irreducible] protocolScale

/-- The original verifier's source horizon has a linear exponential
bound in the security scale, including the whole ordered retained grid. -/
theorem protocolSourceClock_exp {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ lam C,
      let μ := protocolScale lam C.encode.length
      let K := (protocolPreparationPublicSetup lam C).modes.length
      let N := protocolPreparationPublicAttempts lam C
      8*μ ≤ K ∧ K ≤ N ∧ (N : ℝ) ≤ Real.exp (A * μ) := by
  obtain ⟨p,hp⟩ := hV.2.2.2.2.2
  let A := ((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ)*(2+1)
  refine ⟨A,by positivity,?_⟩
  intro lam C μ K N
  let x := commonInput lam C
  have hμ : (1 : ℝ) ≤ μ := by
    exact_mod_cast (show 1 ≤ μ by unfold μ; delta protocolScale; omega)
  have hLen : x.length = 2*(lam+C.encode.length+1) := by
    simp only [x,commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  have hx : (x.length : ℝ) ≤ Real.exp (2*(μ : ℝ)) := by
    rw [hLen,Nat.cast_mul,Nat.cast_ofNat,show 2*(μ : ℝ) = μ+μ by ring,Real.exp_add]
    have hRoot := protocolScale_exp_bound lam C.encode.length
    have hTwo : (2 : ℝ) ≤ Real.exp μ := by linarith only [hμ,Real.add_one_le_exp (μ : ℝ)]
    exact mul_le_mul hTwo (by exact_mod_cast hRoot) (by positivity) (by positivity)
  obtain ⟨hSize,hSquare,hN⟩ := protocol_preparation_counts hFront lam C
  have hK : K = (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side :=
    (protocolPreparationPublicSetup_valid lam C).2.2.2.2
  have hHorizon : N ≤ p.eval x.length := hN.trans
    ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (hp x)))
  refine ⟨hSize,hK.trans_le hSquare,?_⟩
  exact (show (N : ℝ) ≤ ((p.eval x.length : ℕ) : ℝ) by exact_mod_cast hHorizon).trans
    (natPolynomial_eval_le_exp_of_one_le p hμ (by norm_num : (0 : ℝ) ≤ 2) hx)

/-- The exponential failure tilt, the number of rare counter events and
the physical ticket errors together remain on a quadratic scale. -/
theorem markedMoment_errorCoefficient_le (μ K N : ℕ) (A : ℝ)
    (hμ : 1 ≤ μ) (hA : 0 ≤ A) (hK : 8*μ ≤ K) (hKN : K ≤ N) (hN : (N : ℝ) ≤ Real.exp (A*μ)) :
    let d := 8*μ
    let β : ℝ := d / K
    let s := 2 * Real.log (128 * 63 / β)
    let E := 16*(8064+A)+7*(A+1)+125
    Real.exp (s*d) * (2*((N : ℝ)+1)^7+2*N+121*K) ≤ Real.exp (E*(μ : ℝ)^2) := by
  intro d β s E
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hsq : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hμR) hμ0]
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by unfold d; omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKN' : (K : ℝ) ≤ N := by exact_mod_cast hKN
  have hRatio : 128*63/β ≤ 8064 * Real.exp (A*μ) := by
    change (128*63 : ℝ)/((d : ℝ)/K) ≤ _
    rw [div_div_eq_mul_div]
    norm_num
    calc
      _ ≤ (8064 : ℝ)*K := div_le_self (by positivity) hD
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKN'.trans hN) (by norm_num)
  have hLog : Real.log (128*63/β) ≤ 8064 + A*μ := by
    have hp : 0 < 128*63/β := div_pos (by norm_num) (div_pos (lt_of_lt_of_le zero_lt_one hD) hK0)
    have he := Real.log_le_log hp hRatio
    rw [Real.log_mul (by norm_num : (8064 : ℝ) ≠ 0) (Real.exp_ne_zero _),Real.log_exp] at he
    have hConst := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8064)
    linarith only [he,hConst]
  have hdR : (d : ℝ) = 8*μ := by simp [d]
  have hTilt : s*d ≤ 16*(8064+A)*(μ : ℝ)^2 := by
    change 2*Real.log (128*63/β)*(d : ℝ) ≤ _
    rw [hdR]
    have hM := mul_le_mul_of_nonneg_right hLog hμ0
    nlinarith only [hM,hsq]
  have hNOne : (N : ℝ)+1 ≤ Real.exp ((A+1)*μ) := by
    have hExpOne : (1 : ℝ) ≤ Real.exp (A*μ) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hA hμ0)
    have hExpTwo : (2 : ℝ) ≤ Real.exp μ := by linarith only [hμR,Real.add_one_le_exp (μ : ℝ)]
    calc
      _ ≤ 2 * Real.exp (A*μ) := by linarith
      _ ≤ Real.exp μ * Real.exp (A*μ) := mul_le_mul_of_nonneg_right hExpTwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hSeven : (N : ℝ)+1 ≤ ((N : ℝ)+1)^7 := by
    have hN' : (1 : ℝ) ≤ (N : ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
    simpa only [pow_one] using pow_le_pow_right₀ hN' (by decide : 1 ≤ 7)
  have hCount : 2*((N : ℝ)+1)^7+2*N+121*K ≤ 125*((N : ℝ)+1)^7 := by
    linarith only [hKN',hSeven]
  have h125 : (125 : ℝ) ≤ Real.exp (125*(μ : ℝ)^2) := by
    linarith only [hsq,hμR,Real.add_one_le_exp (125*(μ : ℝ)^2)]
  have hPow : ((N : ℝ)+1)^7 ≤ Real.exp (7*(A+1)*(μ : ℝ)^2) := by
    refine (pow_le_pow_left₀ (by positivity) hNOne 7).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ A+1 by positivity)]
  have hBudget := mul_le_mul h125 hPow (by positivity : 0 ≤ ((N : ℝ)+1)^7) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (16*(8064+A)*(μ : ℝ)^2) *
        (Real.exp (125*(μ : ℝ)^2) * Real.exp (7*(A+1)*(μ : ℝ)^2)) := by
      apply mul_le_mul (Real.exp_le_exp.mpr hTilt) (hCount.trans hBudget) (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; unfold E; ring

/-- The common QFHE loss and the cubic coin precision absorb the
weighted error terms of the original marked comparison uniformly in
the target circuit. The comparison error may already include a
quadratic exponential factor from conditioning on a common event. -/
theorem protocolMarkedMoment_residual_eventually {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 ≤ η μ) (hSecure : QFHEPowerSecurity S b η)
    (D J : ℝ) (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam →
      let μ := protocolScale lam C.encode.length
      let K := (protocolPreparationPublicSetup lam C).modes.length
      let N := protocolPreparationPublicAttempts lam C
      let s := 2 * Real.log (128 * 63 / (((8*μ : ℕ) : ℝ) / K))
      let γ := Real.exp (-((E+1)*(μ : ℝ)^2))
      let ticket := ((2 : ℝ)^protocolCoinPrecision μ)⁻¹
      ∀ comparison : ℝ, 0 ≤ comparison → comparison ≤ D*Real.exp (J*(μ : ℝ)^2)*ticket →
        let ε := physicalDriftSlack (protocolCoinPrecision μ) (η μ) γ +
          (1+canonicalPreparationConstant)*comparison
        Real.exp (s*((8*μ : ℕ) : ℝ)) * (2*((N : ℝ)+1)^7*γ+2*N*ε+121*K*ticket) ≤
          (4*(1+2*canonicalPreparationConstant)+2)*Real.exp (-(μ : ℝ)) := by
  obtain ⟨A,hA,hClock⟩ := protocolSourceClock_exp hV hFront
  let E := 16*(8064+A)+7*(A+1)+125
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨tη,hLoss⟩ := hSecure 0 E
  obtain ⟨t₀,hRound⟩ := protocolCoinPrecision_weighted_error E 1 (by norm_num)
  obtain ⟨t₁,hComparison⟩ := protocolCoinPrecision_weighted_error (E+J) D hD
  refine ⟨E,hE,max tη (max t₀ t₁),?_⟩
  intro lam C hLam μ K N s γ ticket comparison hComparison0 hComparisonBound ε
  have hμNat : 1 ≤ μ := by unfold μ; delta protocolScale; omega
  have hLamμ : lam ≤ μ := by unfold μ; delta protocolScale; omega
  have hμ : (1 : ℝ) ≤ μ := by exact_mod_cast hμNat
  have hsq : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  have hThreshold := hLam.trans hLamμ
  have hηSmall := (hLoss μ ((le_max_left _ _).trans hThreshold)).2.2
  let M := Real.exp (E*(μ : ℝ)^2)
  let err := Real.exp (-(μ : ℝ))
  have hGamma : M*γ ≤ err := by
    unfold M γ err
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hsq])
  have hTicket : M*ticket ≤ err := by
    have h := hRound μ ((le_max_left _ _).trans ((le_max_right _ _).trans hThreshold))
    simpa only [M,ticket,err,one_mul,div_eq_mul_inv] using h
  have hCompare : M*comparison ≤ err := by
    refine (mul_le_mul_of_nonneg_left hComparisonBound (Real.exp_pos _).le).trans ?_
    have h := hComparison μ ((le_max_right _ _).trans ((le_max_right _ _).trans hThreshold))
    calc
      M*(D*Real.exp (J*(μ : ℝ)^2)*ticket) = D*Real.exp ((E+J)*(μ : ℝ)^2)*ticket := by
        unfold M
        rw [show (E+J)*(μ : ℝ)^2 = E*(μ : ℝ)^2+J*(μ : ℝ)^2 by ring,Real.exp_add]
        ring
      _ ≤ err := by simpa only [ticket,err,div_eq_mul_inv] using h
  let R := 1+2*canonicalPreparationConstant
  have hC : 0 ≤ canonicalPreparationConstant := by unfold canonicalPreparationConstant; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hη0 := hη μ
  have hTick0 : 0 ≤ ticket := by unfold ticket; positivity
  have hGamma0 : 0 ≤ γ := (Real.exp_pos _).le
  have hDen : (1 : ℝ) ≤ 24*Real.sqrt 2 := by
    have hSqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      have hn := Real.sqrt_nonneg (2 : ℝ)
      have he := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      by_contra! hh
      nlinarith only [hn,he,hh,mul_nonneg hn (sub_nonneg.mpr hh.le)]
    linarith
  have hScore := div_le_self hη0 hDen
  have hSlack : ε ≤ R*(η μ+ticket+γ+comparison) := by
    have hScaled := mul_le_mul_of_nonneg_left hScore hC
    have hEtaNonneg := mul_nonneg hC hη0
    have hGammaNonneg := mul_nonneg hC hGamma0
    have hCompNonneg := mul_nonneg hC hComparison0
    change η μ/(24*Real.sqrt 2) + ticket +
      canonicalPreparationConstant*(η μ/(24*Real.sqrt 2)+ticket+ticket+η μ) +
      (1+canonicalPreparationConstant)*γ+(1+canonicalPreparationConstant)*comparison ≤
      (1+2*canonicalPreparationConstant)*(η μ+ticket+γ+comparison)
    nlinarith only [hScore,hScaled,hEtaNonneg,hGammaNonneg,hCompNonneg,hC,hTick0,
      mul_nonneg hC hTick0]
  have hM : 0 ≤ M := (Real.exp_pos _).le
  have hEps : M*ε ≤ R*(4*err) := by
    refine (mul_le_mul_of_nonneg_left hSlack hM).trans ?_
    have hSum : M*(η μ+ticket+γ+comparison) ≤ 4*err := by
      change M*η μ ≤ err at hηSmall
      linarith only [hηSmall,hTicket,hGamma,hCompare]
    calc
      _ = R*(M*(η μ+ticket+γ+comparison)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum hR
  obtain ⟨hK,hKN,hN⟩ := hClock lam C
  have hBudget := markedMoment_errorCoefficient_le μ K N A hμNat hA hK hKN hN
  change Real.exp (s*((8*μ : ℕ) : ℝ)) * (2*((N : ℝ)+1)^7+2*N+121*K) ≤ M at hBudget
  let F := Real.exp (s*((8*μ : ℕ) : ℝ))
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hN7 : (0 : ℝ) ≤ ((N : ℝ)+1)^7 := by positivity
  have hRare : F*(2*((N : ℝ)+1)^7)*γ ≤ err :=
    (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hN0,hK0] : 2*((N : ℝ)+1)^7 ≤
      2*((N : ℝ)+1)^7+2*N+121*K) hF) hBudget) hGamma0).trans hGamma
  have hEps0 : 0 ≤ ε := by unfold ε physicalDriftSlack physicalScoreSlack; dsimp only; positivity
  have hDrift : F*(2*N)*ε ≤ R*(4*err) :=
    (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hN7,hK0] : 2*(N : ℝ) ≤
      2*((N : ℝ)+1)^7+2*N+121*K) hF) hBudget) hEps0).trans hEps
  have hSampling : F*(121*K)*ticket ≤ err :=
    (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hN7,hN0] : 121*(K : ℝ) ≤
      2*((N : ℝ)+1)^7+2*N+121*K) hF) hBudget) hTick0).trans hTicket
  change F*(2*((N : ℝ)+1)^7*γ+2*N*ε+121*K*ticket) ≤ (4*R+2)*err
  nlinarith only [hRare,hDrift,hSampling]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedTerminalEquality


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- Compare the retained terminal pad rows in each disclosed job and
leaf position. Other rows of the original terminal tape are unrestricted. -/
def PreparationSelectedTerminalKeysEq (v : ℕ) (jobs : List PreparationTreeKind)
    (reveals : List PreparationRevealRow) (copies : List MBQCVerifierCopy)
    (left right : List Str) : Prop :=
  ∀ i < jobs.length, ∀ j ∈ (reveals.getD i ([],[])).2,
    let first := mbqcTerminalKeyIndex copies (preparationRevealCopyOffset reveals i+j) 0
    let count := (jobs.getD i .zero).resourceRows v
    (left.drop first).take count = (right.drop first).take count

theorem PreparationSelectedTerminalKeysEq.roster {v : ℕ} {jobs : List PreparationTreeKind}
    {reveals : List PreparationRevealRow} {copies : List MBQCVerifierCopy} {left right : List Str}
    (h : PreparationSelectedTerminalKeysEq v jobs reveals copies left right) (base : ℕ) :
    preparationSelectedRosterBank v base jobs reveals copies left =
      preparationSelectedRosterBank v base jobs reveals copies right := by
  unfold preparationSelectedRosterBank
  apply List.map_congr_left
  intro i hi
  apply congrArg tup
  unfold preparationSelectedRunBank
  apply List.map_congr_left
  intro j hj
  unfold preparationSelectedResourceRecord
  dsimp only
  rw [h i (List.mem_range.mp hi) j hj]

namespace TriorthogonalCCZ

open HNTest NativeMeasurement

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- Equality of the actual serialized selected terminal rows gives the
same authenticated wire and pad bank at both accepted preparation cuts. -/
theorem protocolCCZBank_of_selectedTerminalKeys {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) (base ambient : ℕ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary leftTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ left.length → front.rounds x ≤ right.length →
    (front.output (front.view x leftTape (left.take (front.rounds x)))).isSome = true →
    (front.output (front.view x rightTape (right.take (front.rounds x)))).isSome = true →
    leftTape.drop boundary = rightTape.drop boundary →
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p) →
    ∃ perm roster, roster.length = jobs.length ∧
      bank (V.view x leftTape left) = tup [perm,tup roster] ∧
      bank (V.view x rightTape right) = tup [perm,tup roster] := by
  intro x boundary plans p copies jobs reveals v hGeo hBase hFit hLeft hRight hAcceptL hAcceptR hTape hPads
  have hPlans : protocolRosterPlansFromTape lam C boundary rightTape = plans :=
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl hTape).symm
  obtain ⟨hPerm,hReveal,_,_⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl hTape
  have hFitR : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary rightTape) ≤ ambient := by
    rwa [hPlans]
  obtain ⟨_,hL⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C leftTape left base ambient
    hGeo hBase hFit hLeft hAcceptL
  obtain ⟨_,hR⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C rightTape right base ambient
    hGeo hBase hFitR hRight hAcceptR
  let bankCode (tape : Str) (plan : List MBQCCopyPlan) (row : RSPPublicSetup) (tr : Transcript) :=
    tup [wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)),
      tup (preparationSelectedRosterBank v base jobs (protocolPreparationRevealRows lam C boundary tape)
        (mbqcVerifierCopies 0 0 (2*rspAttemptCount row.calibration row.modes.length row.defect+1) plan)
        (protocolCCZRecordedKeys S V lam C boundary tape tr row))]
  have hLeftCode : bank (V.view x leftTape left) = bankCode leftTape plans p left := hL
  have hRightCode : bank (V.view x rightTape right) = bankCode rightTape plans p right := by
    let plan := protocolRosterPlansFromTape lam C boundary rightTape
    let q := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plan
    have hQ : q = p := congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
    have hEq : bank (V.view x rightTape right) = bankCode rightTape plan q right := hR
    exact hEq.trans (congrArg₂ (fun a b => bankCode rightTape a b right) hPlans hQ)
  let perm := wireList (List.ofFn (protocolPrivatePermutation lam C boundary leftTape))
  let roster := preparationSelectedRosterBank v base jobs reveals copies (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
  refine ⟨perm,roster,by simp only [roster,preparationSelectedRosterBank,List.length_map,List.length_range],hLeftCode,?_⟩
  rw [hRightCode]
  simp only [bankCode,← hPerm,← hReveal]
  exact congrArg (fun rows => tup [perm,tup rows]) (hPads.roster base).symm

end TriorthogonalCCZ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTerminalKeyReplay


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeFixedTranscript

noncomputable section

theorem terminalReplayKeyIndex_lt (plans : List MBQCCopyPlan) (start : ℕ)
    (i : Fin (dimensions plans).length) (hCol : 0 < (dimensions plans)[i].2) (r : Fin (dimensions plans)[i].1) :
    mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 start plans) i.val r.val <
      ((mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds).sum := by
  let copies := mbqcVerifierCopies 0 0 start plans
  let sizes := copies.map MBQCVerifierCopy.terminalRounds
  have hi : i.val < sizes.length := by simpa only [sizes,copies,List.length_map,mbqcVerifierCopies_length] using i.isLt
  have hWidth : sizes[i.val] = (dimensions plans)[i].1 := by
    change (copies.map MBQCVerifierCopy.terminalRounds)[i.val]'hi = _
    rw [List.getElem_map]
    have hC : 0 < (copy plans start i).layout.columns := copy_cols plans start i ▸ hCol
    change (copy plans start i).terminalRounds = _
    rw [MBQCVerifierCopy.terminalRounds,if_pos hC,copy_rows]
  have hPrefix : (sizes.take (i.val+1)).sum ≤ sizes.sum := by
    conv_rhs => rw [← List.take_append_drop (i.val+1) sizes]
    simp only [List.sum_append,Nat.le_add_right]
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton,hWidth] at hPrefix
  change (sizes.take i.val).sum + r.val < sizes.sum
  exact (Nat.add_lt_add_left r.isLt _).trans_le hPrefix

/-- The serialized terminal record is exactly the two specialized pad bits
from the full replay used to identify the selected leaf's quantum output. -/
theorem terminalKeyAt_replay (plans : List MBQCCopyPlan) (start : ℕ)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (i : Fin (dimensions plans).length) (hCol : 0 < (dimensions plans)[i].2) (r : Fin (dimensions plans)[i].1) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let first := start+mbqcPlanEdgeRounds plans
    let B := (replay plans start keys mask V x tr i).outputKey (dimensions plans)[i].2 r.val
    mbqcTerminalKeyAt first copies keys mask V x tr (mbqcTerminalKeyIndex copies i.val r.val) =
      [decide (B.1 = 1),decide (downgradePhase B.1 B.2 = 1)] := by
  intro copies first B
  let j : Fin copies.length := ⟨i.val,by simpa only [copies,mbqcVerifierCopies_length,List.length_map] using i.isLt⟩
  let p := copy plans start i
  have hC : 0 < p.layout.columns := copy_cols plans start i ▸ hCol
  have hR : r.val < p.layout.rows := by rw [copy_rows]; exact r.isLt
  have hWidth : r.val < copies[j].terminalRounds := by
    change r.val < p.terminalRounds
    rwa [MBQCVerifierCopy.terminalRounds,if_pos hC]
  have hMember : p ∈ copies := List.getElem_mem j.isLt
  have hEdge : p.layout.firstRound + (brickworkEdges p.layout.rows p.layout.columns).length ≤ first :=
    (mbqcVerifierCopies_bounded start plans p hMember).2
  let slot := mbqcTerminalKeyIndex copies i.val r.val
  have hKey := p.layout.outputKey_take_after_edges p.choice keys mask V x tr (first+slot) r.val hR
    (hEdge.trans (Nat.le_add_right _ _))
  have hB : (p.layout.replay p.choice keys mask V x tr).outputKey p.layout.columns r.val = B := by
    change (p.layout.replay p.choice keys mask V x tr).outputKey p.layout.columns r.val =
      (p.layout.replay p.choice keys mask V x tr).outputKey (dimensions plans)[i].2 r.val
    rw [copy_cols]
  have hs := mbqcTerminalKeyAt_copy first copies keys mask V x tr j r.val hWidth
  exact hs.trans (congrArg (fun k : Key => [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)]) (hKey.trans hB))

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

namespace QSampVerif.PreparationLeafPlacement

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeFixedTranscript Distillation HNTest.RSPMBQCSharedReplay

noncomputable section

variable {k : PreparationTreeKind} {v base ambient start : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient start plans)

def compactCopyIndex (a : Fin L.selected.length) : Fin (dimensions plans).length :=
  ⟨(L.copyIndex a).val,by simpa only [mbqcVerifierCopies_length,List.length_map] using (L.copyIndex a).isLt⟩

theorem compactCopy_shape (a : Fin L.selected.length) : (dimensions plans)[L.compactCopyIndex a] = k.dimensions v := by
  have hShape := (L.fits L.selected[a] (List.getElem_mem a.isLt)).choose_spec.1
  change ((copy plans start (L.compactCopyIndex a)).layout.rows,(copy plans start (L.compactCopyIndex a)).layout.columns) = _ at hShape
  simpa only [copy_rows,copy_cols,Prod.mk.eta] using hShape

/-- The original accepted distillation bank parses the exact X and Z pads
of the authenticated terminal packet at the same physical row. -/
theorem distillationBank_terminalKey (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (a : Fin L.selected.length) (r : Fin (k.resourceRows v)) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let words := (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies keys mask V x tr)
    let parsed := terminalDistillationLeaves (n := k.resourceRows v) (L.distillationBank words) a.val
    let j := L.compactCopyIndex a
    let replayed := (replay plans start keys mask V x tr j).outputKey (dimensions plans)[j].2 r.val
    (parsed.1 r,parsed.2 r) = (replayed.1,downgradePhase replayed.1 replayed.2) := by
  intro copies words parsed j replayed
  have hShape : (dimensions plans)[j] = k.dimensions v := L.compactCopy_shape a
  have hCol : 0 < (dimensions plans)[j].2 := by rw [hShape]; simp [PreparationTreeKind.dimensions]
  have hR : r.val < (dimensions plans)[j].1 := by rw [hShape]; exact r.isLt.trans_le (k.resourceRows_le v)
  let row : Fin (dimensions plans)[j].1 := ⟨r.val,hR⟩
  let offset := mbqcTerminalKeyIndex copies j.val 0
  let slot := mbqcTerminalKeyIndex copies j.val r.val
  have hSlot : slot = offset+r.val := by simp [slot,offset,mbqcTerminalKeyIndex]
  have hSlotBound : slot < (copies.map MBQCVerifierCopy.terminalRounds).sum := terminalReplayKeyIndex_lt plans start j hCol row
  have hWordBound : slot < words.length := by simpa [words] using hSlotBound
  have hRowBound : r.val < ((words.drop offset).take (k.resourceRows v)).length := by
    simp only [List.length_take,List.length_drop]
    omega
  have hBank : (L.distillationBank words).getD a.val ([],[]) =
      (wireList (List.ofFn fun t : Fin (k.resourceRows v) => L.placement (a,t)), (words.drop offset).take (k.resourceRows v)) := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [distillationBank,List.getElem_ofFn]
    rfl
  have hDigit (b : ZMod 2) : ((decide (b = 1)).toNat : ZMod 2) = b := by decide +revert
  have hRecord : ((L.distillationBank words).getD a.val ([],[])).2.getD r.val [] =
      [decide (replayed.1 = 1),decide (downgradePhase replayed.1 replayed.2 = 1)] := by
    rw [hBank,List.getD_eq_getElem _ _ hRowBound,List.getElem_take,List.getElem_drop]
    have hWord : words[offset+r.val]'(hSlot ▸ hWordBound) = mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies keys mask V x tr slot := by
      simp only [words,List.getElem_map,List.getElem_range,hSlot]
    rw [hWord]
    exact terminalKeyAt_replay plans start keys mask V x tr j hCol row
  unfold parsed terminalDistillationLeaves
  change (terminalPauliDigit 0 (((L.distillationBank words).getD a.val ([],[])).2.getD r.val []),
    terminalPauliDigit 1 (((L.distillationBank words).getD a.val ([],[])).2.getD r.val [])) = _
  rw [hRecord]
  simp only [terminalPauliDigit,show (0 : Fin 2).val = 0 from rfl,show (1 : Fin 2).val = 1 from rfl,
    List.getD_cons_zero,List.getD_cons_succ,hDigit]

end

end QSampVerif.PreparationLeafPlacement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestTapeEvent


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout
open scoped Classical

noncomputable section

/-- The fixed-tape event mass uses the literal sampled strings of the
original verifier. -/
def protocolTapeEvent (V : ClassicalVerifier) (P : Prover) (x tape : Str) (event : Finset Str) : ℝ :=
  ∑ s ∈ event, runParty (V.party x tape) P (V.rounds x) (some s)

theorem outDist_event_eq_fairTape (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (event : Finset Str) :
    let x := commonInput lam C
    (∑ s ∈ event, outDist V P lam C (some s)) =
      rspFairAverage (fun tape : Qubits (V.coinLen x) => protocolTapeEvent V P x (List.ofFn tape) event) := by
  intro x
  unfold outDist rspFairAverage protocolTapeEvent
  rw [← Finset.mul_sum,Finset.sum_comm]

/-- A uniform event lower bound conditional on the later private coins
gives the same bound on the actual verifier's complete private tape. -/
theorem honest_output_bounds_of_tape_events (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (ε : ℝ) (source later : ℕ)
    (hCoin : V.coinLen (commonInput lam C) = source+later)
    (hConditional : ∀ (event : Finset Str) (tail : Qubits later),
      (∑ s ∈ event, compiledTargetLaw lam C (some s))-ε ≤
        rspFairAverage (fun seed : Qubits source =>
          protocolTapeEvent V P (commonInput lam C) (List.ofFn seed++List.ofFn tail) event)) :
    outDist V P lam C none ≤ ε ∧
      tvDist (outDist V P lam C) (compiledTargetCircuit lam C).pushSome ≤ ε := by
  apply honest_output_bounds_of_events
  intro event
  let x := commonInput lam C
  let f (tape : Str) := protocolTapeEvent V P x tape event
  let lower := (∑ s ∈ event, compiledTargetLaw lam C (some s))-ε
  have hAvg : lower ≤ rspFairAverage (fun tape : Qubits (source+later) => f (List.ofFn tape)) := by
    apply rspFairAverage_append_lower
    intro tail
    simpa only [List.ofFn_fin_append] using hConditional event tail
  rw [outDist_event_eq_fairTape]
  exact (congrArg (fun n => lower ≤ rspFairAverage (fun tape : Qubits n => f (List.ofFn tape))) hCoin).mpr hAvg

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestTargetSplice


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RealCompilerLayout NativeEvalProgram
open scoped Classical

noncomputable section

/-- Once the original initialized histories carry the full incoming
mass, their exact target law accounts for the entire native experiment. -/
theorem runFrom_compiledTargetLaw_of_initializedPrefixes
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (first count tail : ℕ) (history : Transcript)
    (ψ : QState P.n) (initialized : Path P first count → Prop)
    (hLaws : ∀ a : Path P first count, initialized a →
      let leaf := adaptivePath P next first count a history ψ
      ∀ sample : Option Str, runFrom (adaptiveParty next output) P sample (first+count) tail leaf.1 leaf.2 =
        bornWeight leaf.2 * compiledTargetLaw lam C sample)
    (hMass : bornWeight ψ ≤ ∑ a : Path P first count,
      if initialized a then bornWeight (adaptivePath P next first count a history ψ).2 else 0) :
    ∀ sample : Option Str, runFrom (adaptiveParty next output) P sample first (count+tail) history ψ =
      bornWeight ψ * compiledTargetLaw lam C sample := by
  let actual (sample : Option Str) := runFrom (adaptiveParty next output) P sample first (count+tail) history ψ
  let ideal (sample : Option Str) := bornWeight ψ * compiledTargetLaw lam C sample
  have hLower (sample : Option Str) : ideal sample ≤ actual sample := by
    have hNonneg := compiledTargetLaw_nonneg lam C sample
    refine (mul_le_mul_of_nonneg_right hMass hNonneg).trans ?_
    unfold actual
    rw [Finset.sum_mul,runFrom_adaptive_splice]
    apply Finset.sum_le_sum
    intro a _
    let leaf := adaptivePath P next first count a history ψ
    by_cases ha : initialized a
    · rw [if_pos ha]
      exact (hLaws a ha sample).ge
    · rw [if_neg ha,zero_mul]
      exact runFrom_nonneg _ _ _ _ _ _ _
  have hCompiled : HasSum (compiledTargetLaw lam C) 1 := by
    simpa only [compiledTargetLaw_none,add_zero] using
      hasSum_option_real (compiledTargetLaw lam C) (compiledTargetLaw_hasSum_some lam C)
  have hIdeal : HasSum ideal (bornWeight ψ) := by
    simpa only [ideal,mul_one] using hCompiled.mul_left (bornWeight ψ)
  have hActual : HasSum actual (bornWeight ψ) := runFrom_hasSum ..
  intro sample
  refine le_antisymm (le_of_not_gt ?_) (hLower sample)
  intro hStrict
  have h := Summable.tsum_lt_tsum hLower (show ideal sample < actual sample from hStrict)
    hIdeal.summable hActual.summable
  rw [hIdeal.tsum_eq,hActual.tsum_eq] at h
  exact (lt_irrefl _ h)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestRetainedEvent


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript
open IndependentEnsembleHybrid RSPMBQCSharedReplay RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale

noncomputable section

/-- The earlier QFHE coins and later exact preparation tape have their
original public lengths on every fixed private reference tape. -/
theorem protocolPreparation_coinSplit {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let μ := protocolScale lam C.encode.length
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let w := protocolPreparationPublicAttempts lam C*rspAttemptCoinWidth S (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
    let later := (4*m+m)+(protocolPreparationCoinWidths lam C).sum
    rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits = w ∧
    front.coinLen x = w+later := by
  intro x plans p μ m w later
  have hGeo : dimensions plans = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hM : mbqcPlanVertices plans = m := congrArg mbqcVertexCount hGeo
  have hCount := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2.symm
  have hW : rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits = w := by
    rw [hCount]
    rfl
  refine ⟨hW,?_⟩
  have hCoins := (hFront lam C tape).2.2.2.2.2.2.2.1
  change front.coinLen x = rspFrontPreparationOffset S p plans + (protocolPreparationCoinWidths lam C).sum at hCoins
  rw [hCoins,rspFrontPreparationOffset,hW,hM]
  unfold later
  omega

/-- The original source-error estimate applies to a bounded retained
finish effect for any accepted output event, conditional on the later
coins specifying that effect. -/
theorem protocolHonestRetainedEvent_tape_lower
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    {sourceFn tagFn : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (hCompiler : SourceCompilerCorrect S sourceFn)
    (lam : ℕ) (C : TargetCircuit) (referenceTape : Str) (honest : Prover) (event : Finset Str)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε) :
    let x := commonInput lam C
    let src := family lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length referenceTape
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop w
    let key := mbqcKeyTape referenceTape w m
    let mask := mbqcMaskTape referenceTape w m
    let hK : 11 ≤ src.circuit.k := (congrArg COCircuit.k (hFront lam C referenceTape).1).ge
    let d := rspPublicRoutedSchedule B M src p.side N hK
    let hp := protocolPreparationFrontSetup_valid src b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
    ∀ (hM : m ≤ p.side*p.side)
      (finish : (Fin (p.side*p.side) → Fin 9 → Axis) → (Fin (p.side*p.side) → Qubits 9) →
        Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ),
      let T := mbqcRetainedContinuation plans hM front x key mask
      let effect := T.effectWithFinal (CanonicalMBQC.compactPlacement copies hM) finish
      let ideal := ∑ s ∈ event, compiledTargetLaw lam C (some s)
      (∀ axes labels rel, IndependentEnsembleHybrid.IsEffect (finish axes labels rel)) →
      (∀ axes : Fin (p.side*p.side) → Fin 9 → Axis,
        (∀ i : Fin (p.side*p.side), ∃ c : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis c) →
        ideal ≤ (Ensemble.sequence (p.side*p.side) (fun i => idealPreparationEnsemble (axes i))).evaluate
          (rspRetainedTest effect axes)) →
      (∀ tape : Str, tape.drop w = later → protocolTapeEvent V honest x tape event =
        d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
          p.calibration p.defect p.modes hp.2.2.2.2.ge effect tape) →
      ideal-protocolPreparationError lam C ε ≤
        rspFairAverage (fun seed : Qubits w => protocolTapeEvent V honest x (List.ofFn seed++later) event) := by
  intro x src plans copies m P p N w later key mask hK d hp hM finish T effect ideal hFinish hIdeal hMass
  let _ : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
  let err := Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
    N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε
  have hCircuit : src.circuit = sourceCircuit := (hFront lam C referenceTape).1
  have hPacket : SourcePacketsFit S p.security p.depth src.packetSize src.data src.gates src.reports :=
    (hFront lam C referenceTape).2.1
  have hUpper : ideal ≤ 1 := by
    have h := compiledTargetLaw_hasSum_some lam C
    exact (h.summable.sum_le_tsum event (fun s _ => compiledTargetLaw_nonneg lam C (some s))).trans_eq h.tsum_eq
  have hError : err = protocolPreparationError lam C ε := by
    have hGeo : copies = protocolPreparationGeometry lam C :=
      protocolRosterPlansFromTape_geometry lam C (offset x).length referenceTape
    have ⟨hSide,hCount⟩ := protocolPreparationPublicSetup_sameSizes src b lam C (suffix x).length plans hGeo
    have hModes : p.modes.length = (protocolPreparationPublicSetup lam C).modes.length := by
      rw [hp.2.2.2.2, (protocolPreparationPublicSetup_valid lam C).2.2.2.2, hSide]
    dsimp only [err,N]
    rw [hCount.symm,hModes,← hSide]
    rfl
  have hBound := honestRoutedRetainedEvent_le B M src hCircuit hK p hp hPacket hCompiler _ ε hε hCorrect
    le_rfl le_rfl effect (T.effectWithFinal_bounded _ finish hFinish) (T.effectWithFinal_dependsOnLabels _ finish)
    ideal hUpper hIdeal
  change ideal-err ≤ rspFairAverage (fun tape : Qubits w => d.retainedTapeMass (S := S) (κ := p.security)
    (L := p.depth) (bits := p.bits) p.calibration p.defect p.modes hp.2.2.2.2.ge effect (List.ofFn tape)) at hBound
  rw [hError] at hBound
  refine hBound.trans_eq (congrArg rspFairAverage (funext fun seed => ?_))
  let tape := List.ofFn seed
  have hTape : tape.length = w := List.length_ofFn
  have hDrop : (tape++later).drop w = later := by rw [← hTape,List.drop_append_length]
  exact (d.retainedTapeMass_append (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
    p.calibration p.defect p.modes hp.2.2.2.2.ge effect tape later hTape).symm.trans (hMass _ hDrop).symm

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSharedHorizonInitial


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement

private theorem cvqcPrivate8_castQState_eval {m n : ℕ} (h : m = n) (ψ : QState m) (x : Qubits n) :
    (h ▸ ψ : QState n) x = ψ (x ∘ Fin.cast h) := by
  subst n
  rfl

private theorem cvqcPrivate8_castQState_xorBits {m n : ℕ} (h : m = n) (ψ : QState m) (mask : Qubits m) :
    (h ▸ ψ ∘ xorBits mask : QState n) = (h ▸ ψ : QState n) ∘ xorBits (h ▸ mask : Qubits n) := by
  subst n
  rfl

/-- Widening an initially clean shared interpreter from an earlier
horizon keeps every original data wire and makes all added work zero. -/
theorem appendZeroState_horizon {n : ℕ} (ψ : QState n) (a b width : ℕ) (h : a ≤ b)
    (size : n+a*width+(b-a)*width = n+b*width) :
    (size ▸ appendZeroState (appendZeroState ψ (a*width)) ((b-a)*width) : QState (n+b*width)) =
      appendZeroState ψ (b*width) := by
  let l := a*width
  let r := (b-a)*width
  have hSum : l+r = b*width := by
    change a*width+(b-a)*width = b*width
    rw [← Nat.add_mul,Nat.add_comm a,Nat.sub_add_cancel h]
  have hCast (t : ℕ) (he : l+r = t) (hc : n+l+r = n+t) :
      (hc ▸ appendZeroState (appendZeroState ψ l) r : QState (n+t)) = appendZeroState ψ t := by
    subst t
    funext x
    rw [cvqcPrivate8_castQState_eval,appendZeroState_appendZeroState ψ l r (Nat.add_assoc ..)]
    congr 1
  exact hCast _ hSum size

/-- The already spent interpreter work bits are transported to the
first part of the longer memory, with the rest left at zero. -/
theorem appendZeroState_horizon_xor {n : ℕ} (ψ : QState n) (a b width : ℕ) (h : a ≤ b)
    (size : n+a*width+(b-a)*width = n+b*width) (mask : Qubits (n+a*width)) :
    let enlarged : Qubits (n+b*width) := size ▸ Fin.addCases mask (fun _ : Fin ((b-a)*width) => false)
    (size ▸ appendZeroState (appendZeroState ψ (a*width) ∘ xorBits mask) ((b-a)*width) : QState (n+b*width)) =
      appendZeroState ψ (b*width) ∘ xorBits enlarged := by
  intro enlarged
  have hAppend := appendZeroState_xorBits (appendZeroState ψ (a*width)) mask ((b-a)*width)
  have hLift := congrArg (fun u : QState (n+a*width+(b-a)*width) => (size ▸ u : QState (n+b*width))) hAppend
  refine hLift.trans ?_
  rw [cvqcPrivate8_castQState_xorBits,appendZeroState_horizon ψ a b width h size]

end QSampVerif.NativeEvalProgram

end


