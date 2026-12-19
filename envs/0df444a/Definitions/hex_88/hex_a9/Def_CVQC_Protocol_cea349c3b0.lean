-- Prove2me | Definitions.hex_88.hex_a9.Def_CVQC_Protocol_cea349c3b0
-- name    : CVQC_Protocol_cea349c3b0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:37:46.377183+00:00
-- url     : https://prove2.me/theorems/88a96399-a107-5c8f-8eff-9d17301b20be
-- title:
--   Marked Compiler Scale
-- statement:
--   - **Marked Compiler Scale.** Every input to the compiled source-moment experiment is bounded uniformly by the original verifier's clock and the submitted prover bound.
--   - **Source Comparison Scale.** The largest native source experiment fits the same eventual IND-CPA scale for all private setups and for the entire original terminal tape.
--   - **Selected Authenticated Output.** The selected real preparation leaves jointly have the authenticated resource-bank density, with the actual terminal keys and addressing.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolMarkedCompilerScale](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolMarkedCompilerScale.lean), [Lem_QSampVerif_ProtocolNativeSourceComparisonScale](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSourceComparisonScale.lean), [Lem_QSampVerif_ProtocolSelectedAuthenticatedOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedAuthenticatedOutput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolMarkedCompilerScale.lean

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

import Definitions.hex_9d.hex_a6.Def_CVQC_FourState_7cca915d2a
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_e6.hex_30.Def_CVQC_FourState_006f45d844
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_55.hex_80.Def_CVQC_QuantumCircuits_0c4a2a1f24
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_b1.hex_62.Def_CVQC_GraphState_f82d5645bd
import Definitions.hex_00.hex_b5.Def_CVQC_GraphState_db19dbc7b5
import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_67.hex_73.Def_CVQC_QuantumCircuits_0e2eed3029
import Definitions.hex_6c.hex_f3.Def_CVQC_Protocol_d5478aff05
import Definitions.hex_4c.hex_ac.Def_CVQC_Protocol_b36030d4de
import Definitions.hex_0a.hex_d8.Def_CVQC_StatePreparation_da3dba040f
import Definitions.hex_1f.hex_9a.Def_CVQC_StatePreparation_9523ccd997
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_8f.hex_66.Def_CVQC_StatePreparation_92f6f44c01
import Definitions.hex_fb.hex_81.Def_CVQC_ProtocolPreparationGadget


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolMarkedCompilerScale


set_option autoImplicit false
set_option maxRecDepth 8800
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel

attribute [local irreducible] protocolScale

/-- Every input to the compiled source-moment experiment is bounded
uniformly by the original verifier's clock and the submitted prover bound. -/
theorem protocolMarkedCompiler_scale {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    (q : Polynomial ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ lam C tape (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let R := N*rspAttemptCoinWidth S p.security p.depth p.bits + N+K+P.size+x.length+p.evalCode.length+
        V.msgBound x+p.calibration+p.defect+p.security+p.depth+p.bits
      (N : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) ∧ (R : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) := by
  obtain ⟨pV,hVP⟩ := hV.2.2.2.2.2
  obtain ⟨_,_,hClock⟩ := protocolSourceClock_exp hV hFront
  let X := (Polynomial.X : Polynomial ℕ)
  let U := X+3
  let pBound := pV.comp (2*(X+1))+q+2*(X+1)+Polynomial.C sourceCircuit.code.length+
    9*U+U^b+Polynomial.C protocolSourceDepth+(U^3+1)
  obtain ⟨A,hA,hExp⟩ := polynomial_eval_le_exp_protocolScale pBound
  refine ⟨A,hA,?_⟩
  intro lam C tape P hP μ x plans p K N R
  let n := lam+C.encode.length
  have hμ₁ : 1 ≤ μ := by unfold μ; delta protocolScale; omega
  have hμ₂ : μ ≤ n+3 := by
    have hg : C.encode.length+2 ≤ 2^(C.encode.length+2) := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hLog := Nat.clog_le_of_le_pow hg
    unfold μ n
    delta protocolScale
    omega
  have hx : x.length = 2*(n+1) := by
    simp only [x,n,commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hN : N = protocolPreparationPublicAttempts lam C :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2.symm
  have hSide : (protocolPreparationPublicSetup lam C).side = p.side :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  have hActualSize : K = p.side*p.side :=
    (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.2
  have hPublicSize : (protocolPreparationPublicSetup lam C).modes.length =
      (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side :=
    (protocolPreparationPublicSetup_valid lam C).2.2.2.2
  have hSize : K = (protocolPreparationPublicSetup lam C).modes.length := by
    rw [hActualSize,hPublicSize,hSide]
  have hKN : K ≤ N := by rw [hSize,hN]; exact (hClock lam C).2.1
  have hFrontAt := hFront lam C tape
  have hCode : p.evalCode = sourceCircuit.code := congrArg (·.code) hFrontAt.1
  have hRounds : 2*N ≤ V.rounds x := by
    have h := hFrontAt.2.2.2.2.2.2.1
    change V.rounds x = (2*N+1)+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at h
    omega
  have hCoins : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ V.coinLen x := by
    have h := hFrontAt.2.2.2.2.2.2.2.1
    change V.coinLen x = rspFrontPreparationOffset S p plans+(protocolPreparationCoinWidths lam C).sum at h
    rw [h,rspFrontPreparationOffset]
    change N*rspAttemptCoinWidth S p.security p.depth p.bits ≤
      N*rspAttemptCoinWidth S p.security p.depth p.bits + 4*mbqcPlanVertices plans+mbqcPlanVertices plans+
        (protocolPreparationCoinWidths lam C).sum
    exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hCombined : N*rspAttemptCoinWidth S p.security p.depth p.bits+N+K+V.msgBound x ≤ pV.eval x.length := by
    have h := hVP x
    omega
  have hPow : μ^b ≤ (n+3)^b := Nat.pow_le_pow_left hμ₂ _
  have hBits : μ^3+1 ≤ (n+3)^3+1 := Nat.add_le_add_right (Nat.pow_le_pow_left hμ₂ _) _
  have hPN : P.size ≤ q.eval n := hP
  have hR : R ≤ pBound.eval n := by
    simp only [pBound,U,X,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_ofNat,← hx]
    change N*rspAttemptCoinWidth S p.security p.depth p.bits+N+K+P.size+x.length+p.evalCode.length+
      V.msgBound x+μ+8*μ+μ^b+protocolSourceDepth+(μ^3+1) ≤ _
    rw [hCode]
    omega
  have hUpper : ((pBound.eval n : ℕ) : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) := by
    have hU : (1 : ℝ) ≤ μ := by exact_mod_cast hμ₁
    have hSquare : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
    exact (hExp lam C.encode.length).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSquare hA))
  have hRad : (R : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) :=
    (by exact_mod_cast hR : (R : ℝ) ≤ (pBound.eval n : ℕ)).trans hUpper
  have hNR : N ≤ R := by unfold R; omega
  exact ⟨(by exact_mod_cast hNR : (N : ℝ) ≤ R).trans hRad,hRad⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSourceComparisonScale


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativePacket NativeMeasurement

attribute [local irreducible] protocolScale

/-- The largest native source experiment fits the same eventual IND-CPA
scale for all private setups and for the entire original terminal tape. -/
theorem protocolNativeSourceComparison_scale {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hFrontPPT : front.IsPPT) (hV : V.IsPPT)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η)
    (qP qD cost : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C (base : Str) (P : Prover) (D : QDistinguisher),
      let n := lam+C.encode.length
      let μ := protocolScale lam C.encode.length
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let cap := V.msgBound x
      let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      let after := V.rounds x-(2*N+1)
      threshold ≤ μ → base.length ≤ V.coinLen x → P.size ≤ qP.eval n → D.size ≤ qD.eval n →
      ∃ B key cipher : ℕ,
        p.security+p.depth+p.bits+2*P.size+p.evalCode.length ≤ B ∧
        max (max (max P.size D.size) cap) after ≤ B ∧
        max (max (max p.calibration p.defect) (max K N)) p.side ≤ B ∧
        max (max x.length later.length) (rspAttemptCoinWidth S p.security p.depth p.bits) ≤ B ∧
        key ≤ B ∧ cipher ≤ B ∧
        (∀ (g : Qubits (S.genCoins p.security p.depth)) (e : Qubits (S.encCoins p.security (Question.frameWidth 9))) (q : Str),
          q.length = Question.frameWidth 9 →
          let keys := S.gen p.security p.depth (List.ofFn g)
          keys.2.length ≤ key ∧ (S.enc p.security keys.1 q (List.ofFn e)).length ≤ cipher) ∧
        (∀ A : Prover, A.Valid → A.size ≤ cost.eval B → indcpaAdvantage S p.security p.depth A ≤ η μ) ∧
        sourceCpaSwitchCoefficient K p.defect*(4 : ℝ)^p.defect*η μ ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨grid,_,hClock⟩ := protocolSourceClock_exp hFrontPPT hFront
  obtain ⟨scale,_,hScale⟩ := protocolMarkedCompiler_scale hFrontPPT hFront qP
  obtain ⟨pV,hMachine⟩ := hV.2.2.2.2.2
  obtain ⟨key,cipher,hPackets⟩ := sourcePacketLengths_polynomial hS
  let X := (Polynomial.X : Polynomial ℕ)
  let runtime := pV.comp (2*(X+1))+qD
  obtain ⟨time,hTimeNonneg,hTime⟩ := polynomial_eval_le_exp_protocolScale runtime
  let inputScale := max (scale+1) time
  let fullSize := X+key+cipher
  let fullCost := cost.comp fullSize
  let budget : ℝ := ((fullCost.eval 1 : ℕ) : ℝ)+(fullCost.natDegree : ℝ)*(inputScale+1)
  obtain ⟨threshold,hThreshold⟩ := sourceLocalCpaSwitch_of_power (S := S) (b := b) hη
    (fun cost loss => by
      obtain ⟨threshold,hBound⟩ := hSecurity cost loss
      exact ⟨threshold,fun μ hμ => ⟨(hBound μ hμ).1,(hBound μ hμ).2.2⟩⟩) grid budget
  refine ⟨max 1 threshold,?_⟩
  intro lam C base P D n μ x plans p K N cap later after hμ hBase hP hD
  let R := N*rspAttemptCoinWidth S p.security p.depth p.bits+N+K+P.size+x.length+p.evalCode.length+
    front.msgBound x+p.calibration+p.defect+p.security+p.depth+p.bits
  let input := max (2*R) (runtime.eval n)
  let B := fullSize.eval input
  have hμN : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμN
  have hμSq : (1 : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  have hμLe : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  have hR : (R : ℝ) ≤ Real.exp (scale*(μ : ℝ)^2) := (hScale lam C base P hP).2
  have h2R : ((2*R : ℕ) : ℝ) ≤ Real.exp ((scale+1)*(μ : ℝ)^2) := by
    push_cast
    rw [add_mul,one_mul,Real.exp_add,mul_comm (2 : ℝ)]
    exact mul_le_mul hR (by linarith [Real.add_one_le_exp ((μ : ℝ)^2)]) (by positivity) (by positivity)
  have hInput : (input : ℝ) ≤ Real.exp (inputScale*(μ : ℝ)^2) := by
    have hTime' : time*(μ : ℝ) ≤ inputScale*(μ : ℝ)^2 :=
      (mul_le_mul_of_nonneg_left hμLe hTimeNonneg).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [Nat.cast_max]
    exact max_le (h2R.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
      ((hTime lam C.encode.length).trans (Real.exp_le_exp.mpr hTime'))
  have hCost : ((cost.eval B : ℕ) : ℝ) ≤ Real.exp (budget*(μ : ℝ)^2) := by
    have hEval : cost.eval B = fullCost.eval input := by simp only [B,fullCost,Polynomial.eval_comp]
    rw [hEval]
    exact natPolynomial_eval_le_exp fullCost hμN (hTimeNonneg.trans (le_max_right _ _)) hInput
  have hIn : input ≤ B := by
    simp only [B,fullSize,X,Polynomial.eval_add,Polynomial.eval_X]
    omega
  have hInR : 2*R ≤ input := le_max_left _ _
  have hNP : p.security+p.depth ≤ input := by dsimp only [R] at hInR; omega
  have hx : x.length = 2*(n+1) := by
    simp only [x,n,commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  have hRun : V.rounds x+V.coinLen x+V.msgBound x+D.size ≤ input := by
    refine (Nat.add_le_add (hMachine x) hD).trans ?_
    have hRuntime : pV.eval x.length + qD.eval n = runtime.eval n := by
      simp only [runtime,X,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_ofNat,Polynomial.eval_one,hx]
    rw [hRuntime]
    exact le_max_right _ _
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  have hActualSize : K = p.side*p.side :=
    (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.2
  have hSide : p.side ≤ K := by
    rw [hActualSize]
    by_cases h : p.side = 0
    · exact h.le.trans (Nat.zero_le _)
    · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
  have hCoin : rspAttemptCoinWidth S p.security p.depth p.bits ≤ R := by
    let w := rspAttemptCoinWidth S p.security p.depth p.bits
    have hN : 0 < N := by
      have hN : protocolPreparationPublicAttempts lam C = N :=
        (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2
      rw [← hN]
      obtain ⟨hK,hKN,_⟩ := hClock lam C
      omega
    have h := Nat.le_mul_of_pos_left w hN
    dsimp only [R,w] at h ⊢
    omega
  have hLater : later.length ≤ V.coinLen x := by
    simp only [later,List.length_drop]
    exact (Nat.sub_le _ _).trans hBase
  have hAfter : after ≤ V.rounds x := Nat.sub_le _ _
  have hSource : p.security+p.depth+p.bits+2*P.size+p.evalCode.length ≤ B := by
    dsimp only [R] at hInR
    omega
  have hExecutor : max (max (max P.size D.size) cap) after ≤ B := by
    rw [max_le_iff,max_le_iff,max_le_iff]
    dsimp only [R,cap] at hInR ⊢
    omega
  have hPublic : max (max (max p.calibration p.defect) (max K N)) p.side ≤ B := by
    rw [max_le_iff,max_le_iff,max_le_iff,max_le_iff]
    dsimp only [R] at hInR
    omega
  have hTape : max (max x.length later.length) (rspAttemptCoinWidth S p.security p.depth p.bits) ≤ B := by
    rw [max_le_iff,max_le_iff]
    dsimp only [R] at hInR
    omega
  have hKey : key.eval (p.security+p.depth) ≤ B := (evalNat_monotone key hNP).trans (by
    simp only [B,fullSize,X,Polynomial.eval_add,Polynomial.eval_X]; omega)
  have hCipher : cipher.eval (p.security+p.depth) ≤ B := (evalNat_monotone cipher hNP).trans (by
    simp only [B,fullSize,X,Polynomial.eval_add,Polynomial.eval_X]; omega)
  refine ⟨B,key.eval (p.security+p.depth),cipher.eval (p.security+p.depth),hSource,hExecutor,hPublic,hTape,hKey,hCipher,
    hPackets p.security p.depth,?_⟩
  obtain ⟨hSecure,hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  have hSec : p.security = μ^b := rfl
  have hDefect : p.defect = 8*μ := rfl
  have hSidePublic : (protocolPreparationPublicSetup lam C).side = p.side :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  have hPublicK : (protocolPreparationPublicSetup lam C).modes.length = K := by
    rw [hActualSize,← hSidePublic]
    exact (protocolPreparationPublicSetup_valid lam C).2.2.2.2
  obtain ⟨hCount,hCountN,hNExp⟩ := hClock lam C
  have hKPos : 1 ≤ K := hPublicK ▸ (show 1 ≤ (protocolPreparationPublicSetup lam C).modes.length by omega)
  have hKExp : (K : ℝ) ≤ Real.exp (grid*(μ : ℝ)) := by
    have hKN : K ≤ protocolPreparationPublicAttempts lam C := hPublicK ▸ hCountN
    exact (show (K : ℝ) ≤ protocolPreparationPublicAttempts lam C by exact_mod_cast hKN).trans hNExp
  refine ⟨?_,?_⟩
  · intro A hA hSize
    rw [hSec]
    exact hSecure p.depth A hA ((show (A.size : ℝ) ≤ ((cost.eval B : ℕ) : ℝ) by exact_mod_cast hSize).trans hCost)
  · rw [hDefect]
    exact hLoss K hKPos hKExp

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedAuthenticatedOutput


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest HNTest.RSPMBQCSharedReplay HNTest.NativeMeasurement
open NativeFixedTranscript MBQCSharedRecords MBQCRecordedCopy MBQCCopyOutputMarginal
open scoped Classical Matrix

noncomputable section

private theorem cvqcPrivate14_referenceMarginal_scalar {n m : ℕ} (e : Fin n ↪ Fin m) (c : ℂ)
    (D : Matrix (Qubits m) (Qubits m) ℂ) : referenceMarginal e (c • D) = c • referenceMarginal e D := by
  ext x y
  simp only [referenceMarginal,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

/-- The selected real preparation leaves jointly have the authenticated
resource-bank density, with the actual terminal keys and addressing. -/
theorem preparationRoster_compactAuthenticatedOutput (v depth bits base ambient sourceRounds : ℕ) (hv : 1 ≤ v)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    {K : ℕ} (leaf : Fin K ≃ PreparationRosterLeaf depth jobs)
    (initialKeys : List MBQCPadWord.Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (next : Transcript → Str)
    (sourceTrace : Transcript) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let selected := leaf.toEmbedding.trans (preparationRosterCopyEmbedding v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys)
    let kind (j : Fin K) := jobs[(leaf j).1]
    let privateOrder (j : Fin K) := (preparationRunTapeFromWord (kind j) depth bits
      (tapes[(leaf j).1.val]'(hLen ▸ (leaf j).1.isLt))).order
    let gates (j : Fin K) := (kind j).preparationSlots v π (privateOrder j)
    let hPlan (j : Fin K) : planAt plans (selected j) = fixedGateSlotCopyPlan (gates j) none :=
      preparationRosterCopyEmbedding_plan v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys (leaf j)
    let hD (j : Fin K) : copies[selected j] = (fixedGateSlotCopyPlan (gates j) none).dimensions :=
      (dimensions_at plans (selected j)).trans (congrArg MBQCCopyPlan.dimensions (hPlan j))
    let hRows (j : Fin K) : (kind j).physicalWires v+2 = copies[selected j].1 := by rw [hD]; rfl
    let localOut (j : Fin K) := terminalAddress copies[selected j] (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let pick (j : Fin K) := ((kind j).resourceEmbedding v).trans (finCongr (hRows j)).toEmbedding
    ∀ {total active : ℕ} (order : Fin total ≃ (j : Fin K) × Fin copies[selected j].1)
      (suborder : Fin active ≃ (j : Fin K) × Fin ((kind j).resourceRows v)) (k : ℕ) (a : Path P 0 k),
      let actual := adaptiveRecords P next 0 k a sourceTrace
      let B := replay plans sourceTrace.length initialKeys mask V x (sourceTrace++actual.map Prod.snd)
      let out := (outputSubrows order suborder pick).trans (outputWires bank hSep selected localOut order)
      let result := outputProduct suborder (fun j => (kind j).terminalResourceState v (privateOrder j) π
        (fun r => (B (selected j)).outputKey copies[selected j].2 r.val))
      let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans initialKeys)
      let final := (adaptivePath P next 0 k a sourceTrace initial).2
      actual = placedRecords bank (MBQCSharedRecords.jobs copies B) →
      referenceMarginal out (Matrix.vecMulVec final (star final)) =
        (bornWeight final : ℂ) • Matrix.vecMulVec result (star result) := by
  intro plans copies m P selected kind privateOrder gates hPlan hD hRows localOut bank hSep pick total active order suborder k a actual B out result initial final hRecords
  let e := outputWires bank hSep selected localOut order
  let sub := outputSubrows order suborder pick
  let full (j : Fin K) := fixedTarget copies[selected j] (hRows j) (B (selected j)) (gates j)
  let prepared (j : Fin K) := (kind j).terminalResourceState v (privateOrder j) π (fun r => (B (selected j)).outputKey copies[selected j].2 r.val)
  let spare (j : Fin K) (u : Qubits copies[selected j].1) := (kind j).terminalSpareState v
    (fun r => (B (selected j)).outputKey copies[selected j].2 r.val) (u ∘ finCongr (hRows j))
  have hFactor (j : Fin K) (u : Qubits copies[selected j].1) :
      full j u = prepared j (u ∘ pick j) * spare j u :=
    (kind j).fixedTarget_resourceFactor v hv (privateOrder j) π _ (hRows j) (B (selected j)) u
  have hSpare (j : Fin K) (u w : Qubits copies[selected j].1) (h : ∀ r, r ∉ Set.range (pick j) → u r = w r) : spare j u = spare j w :=
    (kind j).fixedTarget_spares_dependOff v _ (hRows j) _ u w h
  have hFull (j : Fin K) : bornWeight (full j) = 1 :=
    (kind j).fixedTarget_normalized v (privateOrder j) π _ (hRows j) (B (selected j))
  have hNorm (j : Fin K) : bornWeight (prepared j) = 1 := (kind j).terminalResourceState_normalized v (privateOrder j) π _
  have hSelected : referenceMarginal e (Matrix.vecMulVec final (star final)) =
      (bornWeight final : ℂ) • Matrix.vecMulVec (outputProduct order full) (star (outputProduct order full)) :=
    preparationRoster_compactSelectedOutput v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys leaf
      initialKeys mask V x next sourceTrace order k a hRecords
  change referenceMarginal (sub.trans e) (Matrix.vecMulVec final (star final)) =
    (bornWeight final : ℂ) • Matrix.vecMulVec (outputProduct suborder prepared) (star (outputProduct suborder prepared))
  rw [← referenceMarginal_trans,hSelected,cvqcPrivate14_referenceMarginal_scalar,
    outputProduct_reduced order suborder pick full prepared spare hFactor hSpare hFull hNorm]

end

end QSampVerif

end


