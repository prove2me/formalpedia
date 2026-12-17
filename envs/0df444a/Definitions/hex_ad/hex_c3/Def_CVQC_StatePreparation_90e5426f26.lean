-- Prove2me | Definitions.hex_ad.hex_c3.Def_CVQC_StatePreparation_90e5426f26
-- name    : CVQC_StatePreparation_90e5426f26
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T00:48:09.232249+00:00
-- url     : https://prove2.me/theorems/adc3f0e9-c543-5a32-bbcb-7a3f8b8fb850
-- title:
--   Hadamard–nonlocality sign chains and uniform honest source evaluation
-- statement:
--   - **HN Sign Chain.** A positive first sign and the signs of adjacent products control the deviation of every coordinate sign on the same source ensemble.
--   - **Honest Source Eval Uniform.** Evaluation is defined everywhere, including undersized results of the scheme's classical evaluation algorithm.
--   - **HN Global Signs.** Each edge in either original brick-wall matching constrains the product of its two coordinate signs on every literal source question.
--   - **HN Axis Sign Removal.** Removing the represented signs on any mask has bounded error on the same ensemble as the original test and preparation questions.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNSignChain](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSignChain.lean), [Lem_QSampVerif_HonestSourceEvalUniform](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalUniform.lean), [Lem_QSampVerif_HNGlobalSigns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNGlobalSigns.lean), [Lem_QSampVerif_HNAxisSignRemoval](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNAxisSignRemoval.lean), [Lem_QSampVerif_HNCanonicalParity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCanonicalParity.lean), [Lem_QSampVerif_HNCanonicalCoordinates](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCanonicalCoordinates.lean), [Lem_QSampVerif_SourceBankOperators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceBankOperators.lean), [Lem_QSampVerif_HNExtractionChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNExtractionChart.lean), [Lem_QSampVerif_HNNativeCentralFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeCentralFlag.lean), [Lem_QSampVerif_HNSignedDephasing](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSignedDephasing.lean), [Lem_QSampVerif_HNDephasingPacket](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNDephasingPacket.lean), [Lem_QSampVerif_HNNativeDephasingX](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDephasingX.lean), [Lem_QSampVerif_HNNativeDephasingReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDephasingReadout.lean), [Lem_QSampVerif_HNPreparationProjection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPreparationProjection.lean), [Lem_QSampVerif_HNJointPreparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNJointPreparation.lean), [Lem_QSampVerif_HNExtractedPreparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNExtractedPreparation.lean), [Lem_QSampVerif_HNNativeDephasingCpa](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDephasingCpa.lean), [Lem_QSampVerif_HNSourceResourcePolynomial](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceResourcePolynomial.lean), [Lem_QSampVerif_HNPreparationDeficit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPreparationDeficit.lean), [Lem_QSampVerif_HNSourceSubexponential](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceSubexponential.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSignChain.lean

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

import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
import Definitions.hex_4d.hex_b9.Def_CVQC_StatePreparation_c577613c51
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_c7.hex_2a.Def_CVQC_Authentication_61dbfc4990
import Definitions.hex_8a.hex_6a.Def_CVQC_StatePreparation_7b3b920651
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_1d.hex_91.Def_CVQC_StatePreparation_6a1ecef70f
import Definitions.hex_32.hex_57.Def_CVQC_StatePreparation_2c6d77c311
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSignChain


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- A positive first sign and the signs of adjacent products control the
deviation of every coordinate sign on the same source ensemble. -/
theorem sourceSignChain_error_le {n k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (V : Matrix A (Qubits n) ℂ) (U : Fin (k + 1) → Matrix A A ℂ)
    (hAdj : ∀ j, (U j)ᴴ = U j) (hSq : ∀ j, U j *ₘ U j = 1) (a b : ℝ)
    (hAnchor : refMass (sourceQuestionDensity S κ L first prep q) ((U 0 - 1) *ₘ V) ≤ a)
    (hEdge : ∀ j : Fin k, refMass (sourceQuestionDensity S κ L first prep q) ((U j.castSucc *ₘ U j.succ - 1) *ₘ V) ≤ b)
    (i : Fin (k + 1)) :
    refMass (sourceQuestionDensity S κ L first prep q) ((U i - 1) *ₘ V) ≤
      (2 : ℝ)^i.val * a + 2 * ((2 : ℝ)^i.val - 1) * b := by
  let μ (R : Matrix A (Qubits n) ℂ) := refMass (sourceQuestionDensity S κ L first prep q) R
  have hStep (j : Fin k) : μ ((U j.succ - 1) *ₘ V) ≤ 2 * (μ ((U j.castSucc - 1) *ₘ V) + b) := by
    let X := U j.castSucc
    let Y := U j.succ
    let D := X - 1
    let H := X *ₘ Y - 1
    have hX : Xᴴ *ₘ X = 1 := by
      rw [show Xᴴ = X from hAdj j.castSucc]
      exact hSq j.castSucc
    have hAlgebra : Y - 1 = D + X *ₘ H := by
      have h' : X *ₘ H = Y - X := by
        change X * (X * Y - 1) = _
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
        exact congrArg (fun M => M * Y - X) (hSq j.castSucc) |>.trans (by rw [Matrix.one_mul])
      rw [h']
      unfold D
      abel
    have hEq : (Y - 1) *ₘ V = D *ₘ V - (-(X *ₘ (H *ₘ V))) := by
      rw [hAlgebra, sub_neg_eq_add]
      change (D + X *ₘ H) *ₘ V = D *ₘ V + X *ₘ (H *ₘ V)
      have hAdd : (D + X *ₘ H) *ₘ V = D *ₘ V + (X *ₘ H) *ₘ V := Matrix.add_mul D (X *ₘ H) V
      have hAssoc : (X *ₘ H) *ₘ V = X *ₘ (H *ₘ V) := Matrix.mul_assoc X H V
      rw [hAdd, hAssoc]
    have hNext := sourceDensity_operator_sub_le S κ L first prep q (D *ₘ V) (-(X *ₘ (H *ₘ V)))
    dsimp only at hNext
    change μ (D *ₘ V - (-(X *ₘ (H *ₘ V)))) ≤ 2 * (μ (D *ₘ V) + μ (-(X *ₘ (H *ₘ V)))) at hNext
    have hn : μ (-(X *ₘ (H *ₘ V))) = μ (H *ₘ V) :=
      (sourceDensity_operator_neg S κ L first prep q _).trans
        (sourceDensity_operator_left_isometry S κ L first prep q X (H *ₘ V) hX)
    rw [← hEq, hn] at hNext
    have hBound : μ (H *ₘ V) ≤ b := hEdge j
    change μ ((Y - 1) *ₘ V) ≤ 2 * (μ (D *ₘ V) + b)
    linarith only [hNext, hBound]
  induction i using Fin.induction with
  | zero => simpa using hAnchor
  | succ j ih =>
    change μ ((U j.castSucc - 1) *ₘ V) ≤ (2 : ℝ)^j.val * a + 2 * ((2 : ℝ)^j.val - 1) * b at ih
    change μ ((U j.succ - 1) *ₘ V) ≤ (2 : ℝ)^(j.val + 1) * a + 2 * ((2 : ℝ)^(j.val + 1) - 1) * b
    rw [pow_succ]
    linarith only [hStep j, ih]

/-- A product of isometric signs can be replaced by the identity using
their individual deviations on the original source ensemble. -/
theorem sourceSignProduct_error_le {n : ℕ} {A J : Type*} [Fintype A] [DecidableEq A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (V : Matrix A (Qubits n) ℂ) (U : J → Matrix A A ℂ) (hIso : ∀ j, (U j)ᴴ *ₘ U j = 1)
    (a : ℝ) (h : ∀ j, refMass (sourceQuestionDensity S κ L first prep q) ((U j - 1) *ₘ V) ≤ a)
    (l : List J) :
    refMass (sourceQuestionDensity S κ L first prep q) (((l.map U).prod - 1) *ₘ V) ≤
      2 * ((2 : ℝ)^l.length - 1) * a := by
  let μ (R : Matrix A (Qubits n) ℂ) := refMass (sourceQuestionDensity S κ L first prep q) R
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, sub_self, Matrix.zero_mul, List.length_nil, pow_zero, mul_zero, zero_mul]
    rw [sourceQuestionDensity_mass]
    simp [bornWeight]
  | cons j l ih =>
    let R := (l.map U).prod
    let D := (U j - 1) *ₘ V
    let T := (R - 1) *ₘ V
    have hEq : (U j *ₘ R - 1) *ₘ V = D - (-(U j *ₘ T)) := by
      have hAlgebra : U j * R - 1 = (U j - 1) + U j * (R - 1) := by
        simp only [Matrix.mul_sub, Matrix.mul_one]
        abel
      change (U j * R - 1) *ₘ V = _
      rw [hAlgebra, sub_neg_eq_add]
      have hAdd : ((U j - 1) + U j * (R - 1)) *ₘ V = D + (U j * (R - 1)) *ₘ V :=
        Matrix.add_mul _ _ _
      have hAssoc : (U j * (R - 1)) *ₘ V = U j *ₘ T := Matrix.mul_assoc _ _ _
      rw [hAdd, hAssoc]
    have hAdd := sourceDensity_operator_sub_le S κ L first prep q D (-(U j *ₘ T))
    dsimp only at hAdd
    change μ (D - (-(U j *ₘ T))) ≤ 2 * (μ D + μ (-(U j *ₘ T))) at hAdd
    have hNorm : μ (-(U j *ₘ T)) = μ T :=
      (sourceDensity_operator_neg S κ L first prep q _).trans
        (sourceDensity_operator_left_isometry S κ L first prep q (U j) T (hIso j))
    rw [hNorm, ← hEq] at hAdd
    have hOne : μ D ≤ a := h j
    change μ T ≤ 2 * ((2 : ℝ)^l.length - 1) * a at ih
    change μ ((U j *ₘ R - 1) *ₘ V) ≤ 2 * ((2 : ℝ)^(l.length + 1) - 1) * a
    rw [pow_succ]
    linarith only [hAdd, hOne, ih]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalUniform


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeEvalProgram NativeProgramEncoding NativeRoundSerializer

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Evaluation is defined everywhere, including undersized results of the
scheme's classical evaluation algorithm. -/
def selectedEval (C : COCircuit) (E : EvalCircuit) : EvalCircuit :=
  if E.N < C.k then dummyEval else E

private theorem cvqcPrivate2_rawEvalProgram_congr (n gates reports : ℕ) {E E' : EvalCircuit} (h : E = E')
    (hWidth : E.N ≤ n) (hWidth' : E'.N ≤ n) :
    rawEvalProgram n gates reports E hWidth = rawEvalProgram n gates reports E' hWidth' := by
  subst E'
  rfl

set_option maxHeartbeats 3000000 in
set_option linter.style.haveILetI false in
/-- Fix a scheme and obtain a uniform first-round implementation indexed by
the public security, plaintext bound, and source circuit. It runs on every
generated literal ciphertext packet using the same fixed schedule. -/
theorem uniformFirstRound {S : QFHEScheme} (hS : S.Efficient) :
    ∃ (A : TM2ComputableAux Bool Bool) (alphabet : ∀ k, Fintype (A.tm.Γ k)) (bounds : Request → RoundBounds),
      letI := alphabet
      (∀ d, (bounds d).source = d.circuit) ∧
      (∃ encode : Str → Str, PolyTimeComputable encode ∧ ∀ d,
        encode d.serialInput = serializationInput (bounds d)) ∧
      ∀ d (g x e : Str), g.length = S.genCoins d.security d.level →
        x.length ≤ d.plaintextSize → e.length = S.encCoins d.security x.length →
        let keys := S.gen d.security d.level g
        let ct := S.enc d.security keys.1 x e
        let packet := tup [keys.2, ct]
        let E := selectedEval d.circuit (S.eval keys.2 d.circuit.code ct)
        let b := bounds d
        let P := b.firstStep A
        ∃ hFit : E.N ≤ b.pipeline.data, E.outW.length ≤ b.pipeline.reports ∧
          (∀ z : Qubits (b.width A),
            runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (b.width A))) z ≠ 0 →
            P.outW.map z = List.ofFn (fun i : Fin b.pipeline.reports =>
              ((E.outW[i.val]?).map (z ∘ ((Fin.castLEEmb hFit).trans
                ((dataWire (b.pipeline.layout A)).trans (b.evalBank A))))).getD false)) := by
  obtain ⟨f, hF, hProgram⟩ := packetCompilerWithDummy_polytime hS
  obtain ⟨M⟩ := hF
  let B := FiniteStackAlphabet.normalize M
  letI alphabet : ∀ k, Fintype (B.tm.Γ k) := fun k => FiniteStackAlphabet.normalizeAlphabet M k
  obtain ⟨source, hC, ⟨publicCode, hPublic, hp⟩, hFit⟩ := schemeBounds_polytime hS
  let bounds (d : Request) := (source d).bounds B
  obtain ⟨encode, hEncode, he⟩ := PublicSource.bounds_polytime B
  refine ⟨B.toTM2ComputableAux, alphabet, bounds, hC,
    ⟨encode ∘ publicCode, hEncode.comp hPublic, fun d => ?_⟩, ?_⟩
  · change encode (publicCode d.serialInput) = _
    rw [hp, he]
  · intro d g x e hg hx he
    dsimp only
    let b := bounds d
    let keys := S.gen d.security d.level g
    let ct := S.enc d.security keys.1 x e
    let E := S.eval keys.2 d.circuit.code ct
    let E' := selectedEval d.circuit E
    let packet := tup [keys.2, ct]
    obtain ⟨hPacket, hWidth, hGates, hReports⟩ := hFit d g x e hg hx he
    change E.N ≤ b.pipeline.data at hWidth
    change E.circ.flatten.length ≤ b.pipeline.gates at hGates
    change E.outW.length ≤ b.pipeline.reports at hReports
    have hWidth' : E'.N ≤ b.pipeline.data := by
      by_cases h : E.N < d.circuit.k
      · rw [show E' = dummyEval from if_pos h]
        exact Nat.zero_le _
      · rw [show E' = E from if_neg h]
        exact hWidth
    have hGates' : E'.circ.flatten.length ≤ b.pipeline.gates := by
      by_cases h : E.N < d.circuit.k
      · rw [show E' = dummyEval from if_pos h]
        exact Nat.zero_le _
      · rw [show E' = E from if_neg h]
        exact hGates
    have hReports' : E'.outW.length ≤ b.pipeline.reports := by
      by_cases h : E.N < d.circuit.k
      · rw [show E' = dummyEval from if_pos h]
        exact Nat.zero_le _
      · rw [show E' = E from if_neg h]
        exact hReports
    refine ⟨hWidth', hReports', fun z hz => ?_⟩
    have hHeader : b.headerCode = header b.pipeline.data b.pipeline.gates b.pipeline.reports d.circuit :=
      congrArg (header b.pipeline.data b.pipeline.gates b.pipeline.reports) (hC d)
    have hRaw : f (b.headerCode ++ packet) =
      rawEvalProgram b.pipeline.data b.pipeline.gates b.pipeline.reports E' hWidth' := by
      rw [hHeader]
      change f (compilerInput b.pipeline.data b.pipeline.gates b.pipeline.reports d.circuit keys.2 ct) = _
      have he := hProgram b.pipeline.data b.pipeline.gates b.pipeline.reports d.circuit keys.2 ct hWidth hGates hReports
      change f (compilerInput b.pipeline.data b.pipeline.gates b.pipeline.reports d.circuit keys.2 ct) =
        if E.N < d.circuit.k then rawEvalProgram b.pipeline.data b.pipeline.gates b.pipeline.reports dummyEval (Nat.zero_le _)
        else rawEvalProgram b.pipeline.data b.pipeline.gates b.pipeline.reports E hWidth at he
      by_cases h : E.N < d.circuit.k
      · rw [if_pos h] at he
        exact he.trans (cvqcPrivate2_rawEvalProgram_congr _ _ _ (show E' = dummyEval from if_pos h).symm _ hWidth')
      · rw [if_neg h] at he
        exact he.trans (cvqcPrivate2_rawEvalProgram_congr _ _ _ (show E' = E from if_neg h).symm _ hWidth')
    obtain ⟨hTime, hSpace⟩ := (source d).compiler_fits B packet hPacket
    exact firstStep_report B b packet hPacket hTime hSpace E' hWidth' hGates' hRaw z hz

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNGlobalSigns


set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

noncomputable def bellEdgeSignLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  let δ := sourceLocalLoss bits ε η
  6 * (24040000000016 * δ + 6008800000000 * η) +
    2 * pureRigidityLoss bits ε η + 2 * mixedRigidityLoss bits ε η + 16 * δ

noncomputable def adjacentSignLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  16 * bellEdgeSignLoss bits ε η + 6000 * parityWordLoss bits ε η 4 + 400 * η

noncomputable def firstSignLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  18 * pureRigidityLoss bits ε η + 16 * sourceLocalLoss bits ε η + 44 * η +
    192 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹)

noncomputable def globalSignLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  256 * firstSignLoss bits ε η + 510 * adjacentSignLoss bits ε η

private theorem cvqcPrivate3_adjacentSignLoss_nonneg (bits : ℕ) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    0 ≤ adjacentSignLoss bits ε η := by
  have hδ : 0 ≤ sourceLocalLoss bits ε η := by unfold sourceLocalLoss; positivity
  have hPure : 0 ≤ pureRigidityLoss bits ε η := by unfold pureRigidityLoss; positivity
  have hWord (k : ℕ) : 0 ≤ parityWordLoss bits ε η k := by unfold parityWordLoss; positivity
  have hMixed : 0 ≤ mixedRigidityLoss bits ε η := by
    have hWord5 := hWord 5
    unfold mixedRigidityLoss mixedBasisDecompositionLoss
    positivity
  have hBell : 0 ≤ bellEdgeSignLoss bits ε η := by dsimp only [bellEdgeSignLoss]; positivity
  have hWord4 := hWord 4
  unfold adjacentSignLoss
  positivity

theorem globalSignLoss_nonneg (bits : ℕ) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    0 ≤ globalSignLoss bits ε η := by
  have hA : 0 ≤ firstSignLoss bits ε η := by unfold firstSignLoss pureRigidityLoss sourceLocalLoss; positivity
  have hB := cvqcPrivate3_adjacentSignLoss_nonneg bits ε η hε hη
  unfold globalSignLoss
  positivity

private theorem cvqcPrivate3_bellRows_cover_adjacent (i : Fin 8) :
    ∃ (shifted : Bool) (j : Fin (bellCount 9 shifted)),
      bellRows 9 shifted j = (i.castSucc, i.succ) := by
  revert i
  decide

private theorem cvqcPrivate3_controlProjection_complement_scale {A : Type*} [DecidableEq A] (M : Matrix A A ℂ) :
    M - 1 = (-2 : ℂ) • (1 - controlProjection M false) := by
  simp only [controlProjection, show answerSign false = 1 from rfl, one_smul]
  module

/-- Each edge in either original brick-wall matching constrains the
product of its two coordinate signs on every literal source question. -/
theorem sourceAdjacentSign_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor : Fin 9) (i : Fin 8) :
    let U (j : Fin 9) := (signedCoordinateAxes (Qubits n) j).axisSign
    refMass (sourceQuestionDensity S κ L first prep q)
      ((U i.castSucc *ₘ U i.succ - 1) *ₘ sourceSignedDilation B anchor) ≤ adjacentSignLoss bits ε η := by
  obtain ⟨shifted, row, hRow⟩ := cvqcPrivate3_bellRows_cover_adjacent i
  let V := sourceSignedDilation B anchor
  let U (j : Fin 9) := (signedCoordinateAxes (Qubits n) j).axisSign
  let T := edgeSignReference (A := Qubits n) i.castSucc i.succ
  let R := sourceBellEdgeSigns (Qubits n) shifted row
  let q' (b : Bool) : Question 9 := if b then .bell shifted else q
  have hFit' (b : Bool) : (q' b).jointSize ≤ 3 := by
    cases b
    · exact hFit
    · change (Question.bell shifted : Question 9).jointSize ≤ 3
      cases shifted <;> decide
  have hSub : T = 1 - R := by
    unfold T
    rw [edgeSignReference_eq_groupSum]
    have h := sourceBellEdgeSigns_complement (Qubits n) shifted row
    dsimp only at h
    rw [hRow] at h
    rw [← h, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hBell : refMass (sourceQuestionDensity S κ L first prep (.bell shifted)) (T *ₘ V) ≤ bellEdgeSignLoss bits ε η := by
    unfold bellEdgeSignLoss
    rw [hSub, sourceQuestionDensity_mass]
    exact sourceBellEdgeSigns_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
      wire hOut anchor shifted row
  have hSwitch := edgeSignReference_switch_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q' hFit' anchor i.castSucc i.succ
  change refMass (sourceQuestionDensity S κ L first prep q) (T *ₘ V) ≤
    4 * refMass (sourceQuestionDensity S κ L first prep (.bell shifted)) (T *ₘ V) +
      1500 * parityWordLoss bits ε η 4 + 100 * η at hSwitch
  have hOp : U i.castSucc *ₘ U i.succ - 1 = (-2 : ℂ) • T := by
    change U i.castSucc * U i.succ - 1 = (-2 : ℂ) • T
    rw [hSub]
    have hr : R = controlProjection (U i.castSucc * U i.succ) false := by
      unfold R sourceBellEdgeSigns
      simp only [hRow]
      rfl
    rw [hr]
    exact cvqcPrivate3_controlProjection_complement_scale _
  have hMat : ((-2 : ℂ) • T) *ₘ V = (-2 : ℂ) • (T *ₘ V) :=
    Matrix.smul_mul (-2 : ℂ) T V
  have hMass : refMass (sourceQuestionDensity S κ L first prep q) ((-2 : ℂ) • (T *ₘ V)) =
      4 * refMass (sourceQuestionDensity S κ L first prep q) (T *ₘ V) := by
    convert sourceDensity_operator_real_smul S κ L first prep q (-2) (T *ₘ V) using 1 <;> norm_num
  change refMass (sourceQuestionDensity S κ L first prep q) ((U i.castSucc *ₘ U i.succ - 1) *ₘ V) ≤ _
  rw [hOp, hMat, hMass]
  unfold adjacentSignLoss
  linarith only [hBell, hSwitch]

/-- The encrypted CHSH anchor and the two encrypted brick-wall matchings
make all nine exact signs positive, on every literal source question. -/
theorem sourceCoordinateSign_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor i : Fin 9) :
    refMass (sourceQuestionDensity S κ L first prep q)
      (((signedCoordinateAxes (Qubits n) i).axisSign - 1) *ₘ sourceSignedDilation B anchor) ≤ globalSignLoss bits ε η := by
  let U (j : Fin 9) := (signedCoordinateAxes (Qubits n) j).axisSign
  let a := firstSignLoss bits ε η
  let b := adjacentSignLoss bits ε η
  have ha : 0 ≤ a := by unfold a firstSignLoss pureRigidityLoss sourceLocalLoss; positivity
  have hb : 0 ≤ b := cvqcPrivate3_adjacentSignLoss_nonneg bits ε η hε hη
  have hAnchor := sourceFirstCoordinateSign_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit anchor
  have hEdge := sourceAdjacentSign_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit anchor
  have h := sourceSignChain_error_le S κ L first prep q (sourceSignedDilation B anchor) U
    (fun j => ExactCoordinateAxes.axisSign_adjoint _) (fun j => ExactCoordinateAxes.axisSign_square _) a b hAnchor hEdge i
  have hPow : (2 : ℝ)^i.val ≤ 256 := by
    have hi := i.isLt
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i.val ≤ 8 by omega)
    norm_num at hp
    exact hp
  refine h.trans ?_
  have hA := mul_le_mul_of_nonneg_right hPow ha
  have hB : 2 * ((2 : ℝ)^i.val - 1) * b ≤ 510 * b := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hPow]) hb
  exact add_le_add hA hB

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNAxisSignRemoval


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

noncomputable def signedAxisWord {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits k) :
    Matrix (MinusBasis k A) (MinusBasis k A) ℂ :=
  axisSignWord (minusSectorRepresentation (n := k) (A := A)) (minusSectorAction_adjoint (n := k) (A := A))
    (minusSectorAction_centralTwo (n := k) (A := A)) a

theorem signedAxisWord_eq_list {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits k) :
    signedAxisWord (A := A) a =
      ((List.finRange k).map fun i => if a i then (signedCoordinateAxes A i).axisSign else 1).prod :=
  axisSignWord_eq_list _ _ _ a

theorem signedAxisWord_square {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits k) :
    signedAxisWord (A := A) a * signedAxisWord (A := A) a = 1 :=
  axisSignWord_square _ _ _ a

theorem signedAxisWord_adjoint {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits k) :
    (signedAxisWord (A := A) a)ᴴ = signedAxisWord (A := A) a := axisSignWord_adjoint _ _ _ a

theorem signedAxisWord_xor {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a b : Qubits k) :
    signedAxisWord (A := A) a * signedAxisWord (A := A) b = signedAxisWord (fun i => xor (a i) (b i)) :=
  axisSignWord_mul _ _ _ a b

theorem signedAxisWord_commutes {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (a : Qubits k) (g : ExtendedPauli k) : Commute (signedAxisWord (A := A) a) (minusSectorAction g) :=
  axisSignWord_commutes_rep (minusSectorRepresentation (n := k) (A := A))
    (minusSectorAction_adjoint (n := k) (A := A)) (minusSectorAction_centralTwo (n := k) (A := A)) a g

theorem signedAxisWords_commute {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a b : Qubits k) :
    Commute (signedAxisWord (A := A) a) (signedAxisWord (A := A) b) := by
  show signedAxisWord (A := A) a * signedAxisWord b = signedAxisWord b * signedAxisWord a
  rw [signedAxisWord_xor, signedAxisWord_xor]
  congr 1
  funext i
  exact Bool.xor_comm (a i) (b i)

private theorem cvqcPrivate4_signedCoordinateSign_isometry {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (i : Fin k) :
    ((signedCoordinateAxes A i).axisSign)ᴴ *ₘ (signedCoordinateAxes A i).axisSign = 1 := by
  rw [ExactCoordinateAxes.axisSign_adjoint]
  exact ExactCoordinateAxes.axisSign_square _

/-- Removing the represented signs on any mask has bounded error on the
same ensemble as the original test and preparation questions. -/
theorem sourceSignWord_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor : Fin 9) (a : Qubits 9) :
    refMass (sourceQuestionDensity S κ L first prep q)
      ((signedAxisWord a - 1) *ₘ sourceSignedDilation B anchor) ≤ 1022 * globalSignLoss bits ε η := by
  let V := sourceSignedDilation B anchor
  let U (i : Fin 9) := if a i then (signedCoordinateAxes (Qubits n) i).axisSign else 1
  let loss := globalSignLoss bits ε η
  have hIso (i : Fin 9) : (U i)ᴴ *ₘ U i = 1 := by
    unfold U
    cases hi : a i
    · simp only [Bool.false_eq_true, if_false, Matrix.conjTranspose_one]
      exact Matrix.one_mul _
    · simpa only [hi, if_true] using cvqcPrivate4_signedCoordinateSign_isometry (A := Qubits n) i
  have hNonneg : 0 ≤ loss := globalSignLoss_nonneg bits ε η hε hη
  have hOne (i : Fin 9) :
      refMass (sourceQuestionDensity S κ L first prep q) ((U i - 1) *ₘ V) ≤ loss := by
    cases hi : a i
    · unfold U
      simp only [hi, Bool.false_eq_true, if_false, sub_self, Matrix.zero_mul]
      rw [sourceQuestionDensity_mass]
      simpa [bornWeight] using hNonneg
    · have h := sourceCoordinateSign_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        hHide hComb wire hOut q hFit anchor i
      simpa only [U, hi, if_true] using h
  have h := sourceSignProduct_error_le S κ L first prep q V U hIso loss hOne (List.finRange 9)
  rw [List.length_finRange] at h
  rw [signedAxisWord_eq_list]
  exact h.trans (le_of_eq (by norm_num [loss]))

/-- Replacing a represented parity by the parity with its sign removed
costs only the accumulated sign loss and the original intertwining loss. -/
theorem sourceSignedParity_remove_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (q : Question 9) (anchor : Fin 9)
    (M : Matrix (Qubits n) (Qubits n) ℂ) (g : ExtendedPauli 9) (a : Qubits 9) (δ α : ℝ)
    (hRigidity : refMass (sourceQuestionDensity S κ L first prep q)
      (sourceSignedDilation B anchor *ₘ M - minusSectorAction g *ₘ sourceSignedDilation B anchor) ≤ δ)
    (hSign : refMass (sourceQuestionDensity S κ L first prep q)
      ((signedAxisWord a - 1) *ₘ sourceSignedDilation B anchor) ≤ α) :
    refMass (sourceQuestionDensity S κ L first prep q)
      (sourceSignedDilation B anchor *ₘ M - (minusSectorAction g *ₘ signedAxisWord a) *ₘ
        sourceSignedDilation B anchor) ≤ 2 * (δ + α) := by
  let V := sourceSignedDilation B anchor
  let T := minusSectorAction (A := Qubits n) g
  let U := signedAxisWord (A := Qubits n) a
  let D := V *ₘ M - T *ₘ V
  let A := (U - 1) *ₘ V
  have hEq : V *ₘ M - (T *ₘ U) *ₘ V = D - T *ₘ A := by
    have hDiff : (U - 1) *ₘ V = U *ₘ V - V := by
      have h := Matrix.sub_mul U (1 : Matrix (MinusBasis 9 (Qubits n)) _ ℂ) V
      rw [Matrix.one_mul] at h
      exact h
    rw [show A = U *ₘ V - V from hDiff]
    have hDist : T *ₘ (U *ₘ V - V) = T *ₘ (U *ₘ V) - T *ₘ V := Matrix.mul_sub _ _ _
    have hAssoc : (T *ₘ U) *ₘ V = T *ₘ (U *ₘ V) := Matrix.mul_assoc _ _ _
    rw [hDist, hAssoc]
    unfold D
    abel
  rw [hEq]
  have h := sourceDensity_operator_sub_le S κ L first prep q D (T *ₘ A)
  dsimp only at h
  have hLeft := sourceDensity_operator_left_isometry S κ L first prep q T A (signedSectorAction_isometry (A := Qubits n) g)
  rw [hLeft] at h
  change refMass (sourceQuestionDensity S κ L first prep q) (D - T *ₘ A) ≤ _
  linarith only [h, hRigidity, hSign]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCanonicalParity


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private theorem cvqcPrivate5_fWord_normal {k : ℕ} (a : Qubits k) :
    fWord a = central k (hammingWeight a) * gWord a * zWord a := by
  apply ExtendedPauli.ext
  · simp [fWord, ExtendedPauli.mul_phase, central, gWord, zWord, ExtendedPauliLetter.phaseTwist,
      ExtendedPauliLetter.identity]
  · funext i
    simp [fWord, central, gWord, zWord, ExtendedPauliLetter.product, ExtendedPauliLetter.identity]

theorem yWord_normal {k : ℕ} (a : Qubits k) :
    yWord a = central k (hammingWeight a) * (xWord a * zWord a) := by
  apply ExtendedPauli.ext
  · simp [yWord, ExtendedPauli.mul_phase, central, xWord, zWord, ExtendedPauliLetter.phaseTwist,
      ExtendedPauliLetter.identity]
  · funext i
    simp [yWord, central, xWord, zWord, ExtendedPauliLetter.product, ExtendedPauliLetter.identity]

private noncomputable abbrev cvqcPrivate5_canonicalRepresentation (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ := minusSectorRepresentation

private theorem cvqcPrivate5_canonicalAdjoint (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    ((cvqcPrivate5_canonicalRepresentation k A) g)ᴴ = (cvqcPrivate5_canonicalRepresentation k A) g⁻¹ := minusSectorAction_adjoint g

private theorem cvqcPrivate5_canonicalCentral (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (cvqcPrivate5_canonicalRepresentation k A) (central k 2) = -1 := minusSectorAction_centralTwo

/-- The sign correction is supported on the F and G coordinates. -/
def pureSignMask (w : Axis) (a : Qubits 9) : Qubits 9 :=
  if w = F ∨ w = G then a else fun _ => false

def mixedSignMask (axes : Fin 9 → Axis) (a : Qubits 9) : Qubits 9 :=
  fun i => a i && decide (axes i = F ∨ axes i = G)

noncomputable def canonicalAxisParity {A : Type*} [Fintype A] [DecidableEq A] (w : Axis) (a : Qubits 9) :
    Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  minusSectorAction (pauliAxisWord w a) * signedAxisWord (pureSignMask w a)

noncomputable def canonicalMixedParity {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (a : Qubits 9) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  minusSectorAction (mixedAxisWord axes a) * signedAxisWord (mixedSignMask axes a)

private theorem cvqcPrivate5_undo_sign {M : Type*} [Monoid M] (R C D : M) (h : R = C * D) (hD : D * D = 1) :
    R * D = C := by rw [h, mul_assoc, hD, mul_one]

private theorem cvqcPrivate5_correctedG_word {k : ℕ} (A : Type*) [Fintype A] [DecidableEq A] (a : Qubits k) :
    minusSectorAction (A := A) (gWord a) * signedAxisWord (A := A) a =
      canonicalGWord (cvqcPrivate5_canonicalRepresentation k A) (cvqcPrivate5_canonicalAdjoint k A) (cvqcPrivate5_canonicalCentral k A) a := by
  let ρ := cvqcPrivate5_canonicalRepresentation k A
  let C := canonicalGWord ρ (cvqcPrivate5_canonicalAdjoint k A) (cvqcPrivate5_canonicalCentral k A) a
  let D := signedAxisWord (A := A) a
  have h : ρ (gWord a) = C * D := gWord_factorization ρ (cvqcPrivate5_canonicalAdjoint k A) (cvqcPrivate5_canonicalCentral k A) a
  have hD : D * D = 1 := signedAxisWord_square (A := A) a
  exact cvqcPrivate5_undo_sign _ _ _ h hD

private theorem cvqcPrivate5_correctedF_word {k : ℕ} (A : Type*) [Fintype A] [DecidableEq A] (a : Qubits k) :
    minusSectorAction (A := A) (fWord a) * signedAxisWord (A := A) a =
      canonicalFWord (cvqcPrivate5_canonicalRepresentation k A) (cvqcPrivate5_canonicalAdjoint k A) (cvqcPrivate5_canonicalCentral k A) a := by
  let ρ := cvqcPrivate5_canonicalRepresentation k A
  let C := canonicalFWord ρ (cvqcPrivate5_canonicalAdjoint k A) (cvqcPrivate5_canonicalCentral k A) a
  let D := signedAxisWord (A := A) a
  have h : ρ (fWord a) = C * D := by
    rw [cvqcPrivate5_fWord_normal]
    exact fWord_factorization ρ (cvqcPrivate5_canonicalAdjoint k A) (cvqcPrivate5_canonicalCentral k A) a
  have hD : D * D = 1 := signedAxisWord_square (A := A) a
  exact cvqcPrivate5_undo_sign _ _ _ h hD

theorem canonicalAxisParity_G {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits 9) :
    canonicalAxisParity (A := A) G a =
      canonicalGWord (cvqcPrivate5_canonicalRepresentation 9 A) (cvqcPrivate5_canonicalAdjoint 9 A) (cvqcPrivate5_canonicalCentral 9 A) a := by
  have hMask : pureSignMask G a = a := if_pos (Or.inr rfl)
  have hWord : pauliAxisWord G a = gWord a := rfl
  unfold canonicalAxisParity
  rw [hMask, hWord]
  exact cvqcPrivate5_correctedG_word A a

theorem canonicalAxisParity_F {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits 9) :
    canonicalAxisParity (A := A) F a =
      canonicalFWord (cvqcPrivate5_canonicalRepresentation 9 A) (cvqcPrivate5_canonicalAdjoint 9 A) (cvqcPrivate5_canonicalCentral 9 A) a := by
  have hMask : pureSignMask F a = a := if_pos (Or.inl rfl)
  have hWord : pauliAxisWord F a = fWord a := rfl
  unfold canonicalAxisParity
  rw [hMask, hWord]
  exact cvqcPrivate5_correctedF_word A a

theorem canonicalAxisParity_pauli {A : Type*} [Fintype A] [DecidableEq A] (w : Axis) (a : Qubits 9)
    (h : w ≠ F ∧ w ≠ G) :
    canonicalAxisParity (A := A) w a = minusSectorAction (pauliAxisWord w a) := by
  have hMask : pureSignMask w a = fun _ => false := if_neg (not_or.mpr h)
  have hNoSigns : signedAxisWord (A := A) (fun _ : Fin 9 => false) = 1 :=
    axisSignWord_one (cvqcPrivate5_canonicalRepresentation 9 A) (cvqcPrivate5_canonicalAdjoint 9 A) (cvqcPrivate5_canonicalCentral 9 A)
  unfold canonicalAxisParity
  rw [hMask, hNoSigns, Matrix.mul_one]

theorem mixedAxisWord_eq_product (axes : Fin 9 → Axis) (a : Qubits 9) :
    let W (w : Axis) := pauliAxisWord w (axisRestriction axes a w)
    mixedAxisWord axes a = W X * (W Y * (W Z * (W F * W G))) := by
  simp only [mixedAxisWord, testedParityGroupProduct, mixedBasisTestedParities, List.map_cons, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one]
  rfl

private theorem cvqcPrivate5_mixedSignMask_eq_xor (axes : Fin 9 → Axis) (a : Qubits 9) :
    mixedSignMask axes a = fun i => xor (axisRestriction axes a F i) (axisRestriction axes a G i) := by
  funext i
  have hFG : (F : Axis) ≠ G := by decide
  by_cases hf : axes i = F
  · simp [mixedSignMask, axisRestriction, hf, hFG]
  · by_cases hg : axes i = G
    · simp [mixedSignMask, axisRestriction, hg, hFG.symm]
    · simp [mixedSignMask, axisRestriction, hf, hg]

/-- The mixed correction is the product of the physical canonical parities
on the five disjoint coordinate masks. -/
theorem canonicalMixedParity_eq_product {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (a : Qubits 9) :
    let C (w : Axis) := canonicalAxisParity (A := A) w (axisRestriction axes a w)
    canonicalMixedParity (A := A) axes a = C X * (C Y * (C Z * (C F * C G))) := by
  let R (w : Axis) := minusSectorAction (A := A) (pauliAxisWord w (axisRestriction axes a w))
  let C (w : Axis) := canonicalAxisParity (A := A) w (axisRestriction axes a w)
  let SF := signedAxisWord (A := A) (axisRestriction axes a F)
  let SG := signedAxisWord (A := A) (axisRestriction axes a G)
  have hx : C X = R X := canonicalAxisParity_pauli _ _ (by decide)
  have hy : C Y = R Y := canonicalAxisParity_pauli _ _ (by decide)
  have hz : C Z = R Z := canonicalAxisParity_pauli _ _ (by decide)
  have hf : C F = R F * SF := by rfl
  have hg : C G = R G * SG := by rfl
  have hRep : minusSectorAction (A := A) (mixedAxisWord axes a) = R X * (R Y * (R Z * (R F * R G))) := by
    rw [mixedAxisWord_eq_product]
    simp only [minusSectorAction_mul, R]
  have hComm : SF * R G = R G * SF :=
    (signedAxisWord_commutes (axisRestriction axes a F) (pauliAxisWord G (axisRestriction axes a G))).eq
  change canonicalMixedParity (A := A) axes a = C X * (C Y * (C Z * (C F * C G)))
  unfold canonicalMixedParity
  rw [hx, hy, hz, hf, hg, hRep, cvqcPrivate5_mixedSignMask_eq_xor, ← signedAxisWord_xor]
  change (R X * (R Y * (R Z * (R F * R G)))) * (SF * SG) =
    R X * (R Y * (R Z * ((R F * SF) * (R G * SG))))
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R G) SF, ← hComm, Matrix.mul_assoc]

/-- Pure and mixed original readouts intertwine the same signed dilation
with the canonical axes after removing the empirically small signs. -/
theorem sourceCanonicalParities_rigidity_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) :
    let V := sourceSignedDilation B j
    let ρ := sourceQuestionDensity S κ L first prep q
    let loss := 1022 * globalSignLoss bits ε η
    (∀ (w : Axis) (a : Qubits 9), refMass ρ (V *ₘ pauliBasisMatrix B w a - canonicalAxisParity w a *ₘ V) ≤
      2 * (pureRigidityLoss bits ε η + loss)) ∧
    (∀ (axes : Fin 9 → Axis) (a : Qubits 9), refMass ρ
      (V *ₘ mixedParityMatrix B axes a - canonicalMixedParity axes a *ₘ V) ≤ 2 * (mixedRigidityLoss bits ε η + loss)) := by
  have hSign := sourceSignWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j
  have hPure := sourcePureParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    (hHide.mono (by unfold mixedRigidityGateBudget; omega)) hComb wire hOut q hFit j
  have hMixed := sourceMixedParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j
  constructor
  · intro w a
    exact sourceSignedParity_remove_le S κ L first B prep q j _ _ (pureSignMask w a) _ _ (hPure w a) (hSign _)
  · intro axes a
    exact sourceSignedParity_remove_le S κ L first B prep q j _ _ (mixedSignMask axes a) _ _ (hMixed axes a) (hSign _)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCanonicalCoordinates


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

theorem coordinateMask_weight (i : Fin 9) : hammingWeight (coordinateMask i) = 1 := by
  unfold hammingWeight
  have h : (Finset.univ.filter fun j => coordinateMask i j = true) = {i} := by
    ext j
    simp [coordinateMask]
  rw [h, Finset.card_singleton]

private theorem cvqcPrivate6_pauliAxisWord_coordinate_outside (w : Axis) (i j : Fin 9) (h : j ≠ i) :
    (pauliAxisWord w (coordinateMask i)).word j = ExtendedPauliLetter.identity := by
  fin_cases w <;> simp [pauliAxisWord, xWord, yWord, zWord, fWord, gWord, coordinateMask, h,
    ExtendedPauliLetter.identity]

private theorem cvqcPrivate6_pauliAxisWord_zero (w : Axis) : pauliAxisWord w (fun _ => false) = 1 := by
  fin_cases w <;> apply ExtendedPauli.ext <;> rfl

private theorem cvqcPrivate6_pauliAxisWord_coordinate_square (w : Axis) (i : Fin 9) :
    pauliAxisWord w (coordinateMask i) * pauliAxisWord w (coordinateMask i) = 1 := by
  let W := pauliAxisWord w (coordinateMask i)
  have hW (j : Fin 9) (hj : j ≠ i) : W.word j = ExtendedPauliLetter.identity :=
    cvqcPrivate6_pauliAxisWord_coordinate_outside w i j hj
  have hSum : (∑ j, ExtendedPauliLetter.phaseTwist (W.word j) (W.word j)) =
      ExtendedPauliLetter.phaseTwist (W.word i) (W.word i) := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hW j hji, ExtendedPauliLetter.phaseTwist_identity]
    · simp
  apply ExtendedPauli.ext
  · change W.phase + W.phase + _ = 0
    rw [hSum]
    unfold W
    fin_cases w <;> simp [pauliAxisWord, xWord, yWord, zWord, fWord, gWord, coordinateMask, coordinateMask_weight,
      ExtendedPauliLetter.phaseTwist, show (1 : ZMod 4) + 1 + 2 = 0 by decide]
  · funext j
    change ExtendedPauliLetter.product (W.word j) (W.word j) = ExtendedPauliLetter.identity
    by_cases hji : j = i
    · subst j
      unfold W
      fin_cases w <;> simp [pauliAxisWord, xWord, yWord, zWord, fWord, gWord, coordinateMask,
        ExtendedPauliLetter.product, ExtendedPauliLetter.identity]
    · rw [hW j hji, ExtendedPauliLetter.identity_product]

private theorem cvqcPrivate6_axisRestriction_coordinate (axes : Fin 9 → Axis) (i : Fin 9) (w : Axis) :
    axisRestriction axes (coordinateMask i) w =
      (if axes i = w then coordinateMask i else fun _ => false) := by
  funext j
  by_cases h : j = i
  · subst j
    by_cases hw : axes i = w <;> simp [axisRestriction, coordinateMask, hw]
  · by_cases hw : axes i = w <;> simp [axisRestriction, coordinateMask, h, hw]

theorem mixedAxisWord_coordinate (axes : Fin 9 → Axis) (i : Fin 9) :
    mixedAxisWord axes (coordinateMask i) = pauliAxisWord (axes i) (coordinateMask i) := by
  let w := axes i
  have hw : w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G := by
    have h : ∀ a : Axis, a = X ∨ a = Y ∨ a = Z ∨ a = F ∨ a = G := by decide
    exact h w
  rw [mixedAxisWord_eq_product]
  simp only [cvqcPrivate6_axisRestriction_coordinate, show axes i = w from rfl]
  change _ = pauliAxisWord w (coordinateMask i)
  rcases hw with h | h | h | h | h <;> rw [h] <;>
    norm_num [X, Y, Z, F, G, Fin.ext_iff, cvqcPrivate6_pauliAxisWord_zero]

theorem mixedSignMask_coordinate (axes : Fin 9 → Axis) (i : Fin 9) :
    mixedSignMask axes (coordinateMask i) = pureSignMask (axes i) (coordinateMask i) := by
  funext j
  by_cases hj : j = i
  · subst j
    by_cases h : axes i = F ∨ axes i = G <;> simp [mixedSignMask, pureSignMask, h, coordinateMask]
  · by_cases h : axes i = F ∨ axes i = G <;> simp [mixedSignMask, pureSignMask, h, coordinateMask, hj]

theorem canonicalMixedParity_coordinate {A : Type*} [Fintype A] [DecidableEq A] (axes : Fin 9 → Axis) (i : Fin 9) :
    canonicalMixedParity (A := A) axes (coordinateMask i) = canonicalAxisParity (axes i) (coordinateMask i) := by
  unfold canonicalMixedParity canonicalAxisParity
  rw [mixedAxisWord_coordinate, mixedSignMask_coordinate]

private theorem cvqcPrivate6_canonicalCoordinate_involution {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (g : ExtendedPauli k) (a : Qubits k) (h : g * g = 1) :
    let T := minusSectorAction (A := A) g * signedAxisWord (A := A) a
    Tᴴ = T ∧ T * T = 1 := by
  let R := minusSectorAction (A := A) g
  let U := signedAxisWord (A := A) a
  have hc : Commute U R := signedAxisWord_commutes a g
  have hAdjR : Rᴴ = R := by
    unfold R
    rw [minusSectorAction_adjoint, inv_eq_of_mul_eq_one_right h]
  have hAdjU : Uᴴ = U := signedAxisWord_adjoint a
  have hSqR : R * R = 1 := by
    calc
      R * R = minusSectorAction (A := A) (g * g) := (minusSectorAction_mul g g).symm
      _ = _ := by rw [h, minusSectorAction_one]
  have hSqU : U * U = 1 := signedAxisWord_square a
  constructor
  · change (R * U)ᴴ = R * U
    rw [Matrix.conjTranspose_mul, hAdjR, hAdjU, hc.eq]
  · change (R * U) * (R * U) = 1
    rw [hc.mul_mul_mul_comm R U, hSqR, hSqU, Matrix.mul_one]

theorem canonicalMixedParity_coordinate_involution {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (i : Fin 9) :
    let T := canonicalMixedParity (A := A) axes (coordinateMask i)
    Tᴴ = T ∧ T * T = 1 := by
  dsimp only
  rw [canonicalMixedParity_coordinate]
  exact cvqcPrivate6_canonicalCoordinate_involution (pauliAxisWord (axes i) (coordinateMask i)) _ (cvqcPrivate6_pauliAxisWord_coordinate_square (axes i) i)

private theorem cvqcPrivate6_canonicalCoordinates_commute {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (a b : Qubits k) (g h : ExtendedPauli k) (hWord : Commute g h) :
    Commute (minusSectorAction (A := A) g * signedAxisWord (A := A) a)
      (minusSectorAction (A := A) h * signedAxisWord (A := A) b) := by
  have hR : Commute (minusSectorAction (A := A) g) (minusSectorAction (A := A) h) :=
    hWord.map (minusSectorRepresentation (n := k) (A := A))
  have hA : Commute (signedAxisWord (A := A) a) (signedAxisWord (A := A) b) := signedAxisWords_commute a b
  have hi := signedAxisWord_commutes (A := A) a h
  have hj := (signedAxisWord_commutes (A := A) b g).symm
  exact (hR.mul_right hj).mul_left (hi.mul_right hA)

theorem canonicalMixedParity_coordinates_commute {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (i j : Fin 9) :
    Commute (canonicalMixedParity (A := A) axes (coordinateMask i)) (canonicalMixedParity (A := A) axes (coordinateMask j)) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  simp only [canonicalMixedParity_coordinate, canonicalAxisParity]
  let g := pauliAxisWord (axes i) (coordinateMask i)
  let h' := pauliAxisWord (axes j) (coordinateMask j)
  let a := pureSignMask (axes i) (coordinateMask i)
  let b := pureSignMask (axes j) (coordinateMask j)
  have hWord : Commute g h' := by
    apply commute_of_disjoint_support
    intro t
    by_cases ht : t = i
    · exact Or.inr (cvqcPrivate6_pauliAxisWord_coordinate_outside (axes j) j t (ht.trans_ne h))
    · exact Or.inl (cvqcPrivate6_pauliAxisWord_coordinate_outside (axes i) i t ht)
  exact cvqcPrivate6_canonicalCoordinates_commute (A := A) a b g h' hWord

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceBankOperators


set_option autoImplicit false
set_option maxRecDepth 2000

namespace QSampVerif

open QAlgorithms HNTest
open scoped Matrix Kronecker

noncomputable def sourceTensor {k : ℕ} (U : Fin k → Matrix Bool Bool ℂ) : Matrix (Qubits k) (Qubits k) ℂ :=
  Matrix.of fun x y => ∏ i, U i (x i) (y i)

theorem sourceTensor_one (k : ℕ) : sourceTensor (fun _ : Fin k => 1) = 1 := by
  ext x y
  change (∏ i, (1 : Matrix Bool Bool ℂ) (x i) (y i)) = _
  by_cases h : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem sourceTensor_mul {k : ℕ} (U V : Fin k → Matrix Bool Bool ℂ) :
    sourceTensor U * sourceTensor V = sourceTensor (fun i => U i * V i) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, sourceTensor, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem sourceTensor_star {k : ℕ} (U : Fin k → Matrix Bool Bool ℂ) :
    (sourceTensor U).map star = sourceTensor (fun i => (U i).map star) := by
  ext x y
  simp only [sourceTensor, Matrix.of_apply, Matrix.map_apply, star_prod]

/-- The tensor acting only at one coordinate, on a data word. -/
noncomputable def sourceSite {k : ℕ} (i : Fin k) (U : Matrix Bool Bool ℂ) :
    Matrix (Qubits k) (Qubits k) ℂ :=
  sourceTensor (fun j => if j = i then U else 1)

theorem sourceSite_apply {k : ℕ} (i : Fin k) (U : Matrix Bool Bool ℂ) (x y : Qubits k) :
    sourceSite i U x y = if ∀ j ≠ i, x j = y j then U (x i) (y i) else 0 := by
  classical
  unfold sourceSite sourceTensor
  simp only [Matrix.of_apply]
  by_cases he : ∀ j ≠ i, x j = y j
  · rw [if_pos he, Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg hji, Matrix.one_apply, if_pos (he j hji)]
    · simp
  · rw [if_neg he]
    push Not at he
    obtain ⟨j, hji, hxy⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, Matrix.one_apply_ne hxy])

theorem sourceSite_one {k : ℕ} (i : Fin k) : sourceSite i 1 = 1 := by
  simpa only [sourceSite, ite_self] using sourceTensor_one k

theorem sourceSite_add {k : ℕ} (i : Fin k) (U V : Matrix Bool Bool ℂ) :
    sourceSite i (U + V) = sourceSite i U + sourceSite i V := by
  ext x y
  simp only [Matrix.add_apply, sourceSite_apply]
  split <;> simp_all

theorem sourceSite_smul {k : ℕ} (i : Fin k) (c : ℂ) (U : Matrix Bool Bool ℂ) :
    sourceSite i (c • U) = c • sourceSite i U := by
  ext x y
  simp only [Matrix.smul_apply, sourceSite_apply]
  split <;> simp_all

theorem sourceSite_mulVec {k : ℕ} (i : Fin k) (U : Matrix Bool Bool ℂ) (x : Qubits k) (ψ : Qubits k → ℂ) :
    (sourceSite i U).mulVec ψ x = ∑ b : Bool, U (x i) b * ψ (Function.update x i b) := by
  classical
  let el : Bool ↪ Qubits k := ⟨fun b => Function.update x i b, by
    intro a b h
    simpa only [Function.update_self] using congrFun h i⟩
  let f (y : Qubits k) := sourceSite i U x y * ψ y
  have hx (b : Bool) : f (el b) = U (x i) b * ψ (Function.update x i b) := by
    have h : ∀ j ≠ i, x j = el b j := fun j hji => (Function.update_of_ne hji b x).symm
    simp only [f, sourceSite_apply, if_pos h]
    change U (x i) (Function.update x i b i) * ψ (Function.update x i b) = _
    rw [Function.update_self]
  let s := Finset.univ.map el
  have hsum : (∑ y ∈ s, f y) = ∑ y, f y := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro y _ hy
    have he : ¬∀ j ≠ i, x j = y j := by
      intro h
      have hh : el (y i) = y := by
        funext j
        by_cases hj : j = i
        · subst j
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne hj _ _).trans (h j hj)
      exact hy (Finset.mem_map.mpr ⟨y i, Finset.mem_univ _, hh⟩)
    simp [f, sourceSite_apply, he]
  change (∑ y, f y) = _
  rw [← hsum, Finset.sum_map]
  exact Finset.sum_congr rfl fun b _ => hx b

private theorem cvqcPrivate7_sourceTensorPartial_mul {k : ℕ} (U : Fin k → Matrix Bool Bool ℂ)
    (l : List (Fin k)) (h : l.Nodup) :
    projectorProduct (fun i => sourceSite i (U i)) l =
      sourceTensor (fun i => if i ∈ l then U i else 1) := by
  induction l with
  | nil => simpa only [projectorProduct, List.not_mem_nil, if_false] using (sourceTensor_one k).symm
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    change sourceSite i (U i) * projectorProduct (fun j => sourceSite j (U j)) l = _
    rw [ih hl, sourceSite, sourceTensor_mul]
    apply congrArg sourceTensor
    funext j
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [hji]

theorem sourceTensor_eq_siteProduct {k : ℕ} (U : Fin k → Matrix Bool Bool ℂ) :
    projectorProduct (fun i => sourceSite i (U i)) (List.finRange k) = sourceTensor U := by
  simpa using cvqcPrivate7_sourceTensorPartial_mul U (List.finRange k) (List.nodup_finRange k)

/-- Apply a data operator conditionally on the conjugation flag while
retaining the flag and residual register. -/
noncomputable def sourceFlaggedOperator {k : ℕ} (M : Type*) [DecidableEq M]
    (U : Bool → Matrix (Qubits k) (Qubits k) ℂ) :
    Matrix (Qubits k × (Bool × M)) (Qubits k × (Bool × M)) ℂ :=
  U false ⊗ₖ flagProjector M false + U true ⊗ₖ flagProjector M true

theorem sourceFlaggedOperator_one {k : ℕ} (M : Type*) [DecidableEq M] :
    sourceFlaggedOperator M (fun _ => (1 : Matrix (Qubits k) (Qubits k) ℂ)) = 1 := by
  ext ⟨x, b, i⟩ ⟨y, c, j⟩
  cases b <;> cases c <;>
    by_cases h : i = j <;> by_cases hxy : x = y <;>
      simp [sourceFlaggedOperator, flagProjector, Matrix.one_apply, h, hxy]

theorem sourceFlaggedOperator_mul {k : ℕ} (M : Type*) [Fintype M] [DecidableEq M]
    (U V : Bool → Matrix (Qubits k) (Qubits k) ℂ) :
    sourceFlaggedOperator M U * sourceFlaggedOperator M V = sourceFlaggedOperator M (fun b => U b * V b) := by
  simp only [sourceFlaggedOperator, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, flagProjector_mul,
    Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, Matrix.kronecker_zero, zero_add, add_zero]

theorem sourceFlaggedOperator_add {k : ℕ} (M : Type*) [DecidableEq M]
    (U V : Bool → Matrix (Qubits k) (Qubits k) ℂ) :
    sourceFlaggedOperator M (fun b => U b + V b) = sourceFlaggedOperator M U + sourceFlaggedOperator M V := by
  simp only [sourceFlaggedOperator, Matrix.add_kronecker]
  abel

theorem sourceFlaggedOperator_smul {k : ℕ} (M : Type*) [DecidableEq M] (c : ℂ)
    (U : Bool → Matrix (Qubits k) (Qubits k) ℂ) :
    sourceFlaggedOperator M (fun b => c • U b) = c • sourceFlaggedOperator M U := by
  simp only [sourceFlaggedOperator, Matrix.smul_kronecker, smul_add]

theorem sourceFlaggedOperator_mulVec {k : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    (U : Bool → Matrix (Qubits k) (Qubits k) ℂ) (ψ : Qubits k × (Bool × M) → ℂ)
    (x : Qubits k) (b : Bool) (j : M) :
    (sourceFlaggedOperator M U).mulVec ψ (x, b, j) = (U b).mulVec (fun y => ψ (y, b, j)) x := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sourceFlaggedOperator, Matrix.add_apply,
    Matrix.kronecker_apply]
  apply Finset.sum_congr rfl
  intro y _
  cases b <;> simp [flagProjector, Matrix.diagonal_apply, Prod.mk.injEq]

theorem sourceExtractionProjector_eq_flaggedSites {k : ℕ} (W : Fin k → Fin 5) (v : Qubits k)
    (M : Type*) [Fintype M] [DecidableEq M] :
    sourceExtractionProjector W v M = projectorProduct (fun i =>
      sourceFlaggedOperator M (fun b =>
        sourceSite i (if b then (sourceTagState (W i, v i)).map star else sourceTagState (W i, v i)))) (List.finRange k) := by
  let A (b : Bool) (i : Fin k) := if b then (sourceTagState (W i, v i)).map star else sourceTagState (W i, v i)
  let U (b : Bool) := sourceTensor (A b)
  have hU : sourceExtractionProjector W v M = sourceFlaggedOperator M U := by
    unfold sourceExtractionProjector sourceFlaggedOperator
    have h₀ : U false = sourceBankState W v := rfl
    have h₁ : U true = (sourceBankState W v).map star := (sourceTensor_star _).symm
    rw [h₀, h₁]
  rw [hU]
  have hSite (l : List (Fin k)) :
      projectorProduct (fun i => sourceFlaggedOperator M (fun b => sourceSite i (A b i))) l =
        sourceFlaggedOperator M (fun b => projectorProduct (fun i => sourceSite i (A b i)) l) := by
    induction l with
    | nil => exact (sourceFlaggedOperator_one M).symm
    | cons i l ih =>
      simp only [projectorProduct, ih, sourceFlaggedOperator_mul]
  rw [hSite]
  apply congrArg (sourceFlaggedOperator M)
  funext b
  exact (sourceTensor_eq_siteProduct (A b)).symm

noncomputable def sourceExtractionComplement {k : ℕ} (W : Fin k → Fin 5) (v : Qubits k)
    (M : Type*) [DecidableEq M] : Matrix (Qubits k × (Bool × M)) (Qubits k × (Bool × M)) ℂ :=
  1 - sourceExtractionProjector W v M

/-- Rejection mass of the virtual source preparation check on one pure branch. -/
noncomputable def sourceExtractionBranchFailure {k : ℕ} (W : Fin k → Fin 5) (v : Qubits k)
    (M : Type*) [Fintype M] [DecidableEq M] (ψ : Qubits k × (Bool × M) → ℂ) : ℝ :=
  ((sourceExtractionComplement W v M * Matrix.vecMulVec ψ (star ψ)).trace).re

theorem sourceExtractionBranchFailure_bornWeight {k : ℕ} (W : Fin k → Fin 5) (v : Qubits k)
    (M : Type*) [Fintype M] [DecidableEq M] (ψ : Qubits k × (Bool × M) → ℂ) :
    sourceExtractionBranchFailure W v M ψ = bornWeight (sourceExtractionComplement W v M *ᵥ ψ) :=
  sourceExtraction_failure_eq_projectedBornWeight W v M ψ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNExtractionChart


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

open QAlgorithms ExtendedPauli PauliBinary
open scoped Matrix

abbrev ChartWord (k : ℕ) := Fin k → ZMod 2
abbrev ChartOutput (k : ℕ) (A : Type*) := Qubits k × (Bool × (ChartWord k × A))

def extractionChartIndex (k : ℕ) (A : Type*) :
    ChartOutput k A ≃ (ChartWord k × (Bool × (ChartWord k × A))) where
  toFun x := (x.2.2.1, x.2.1, (bitsEquiv k).symm x.1, x.2.2.2)
  invFun x := (bitsEquiv k x.2.2.1, x.2.1, x.1, x.2.2.2)
  left_inv := by
    rintro ⟨x, b, s, j⟩
    exact congrArg (fun y => (y, b, s, j)) ((bitsEquiv k).apply_symm_apply x)
  right_inv := by
    rintro ⟨s, b, x, j⟩
    exact congrArg (fun y => (s, b, y, j)) ((bitsEquiv k).symm_apply_apply x)

/-- Arrange the data, conjugation flag, and remaining registers of the
exact binary Pauli extraction in the paper's output order. -/
noncomputable def sourceChart {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : ExtendedPauli k →* Matrix A A ℂ) (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hCenter : ρ (central k 2) = -1) : Matrix (ChartOutput k A) A ℂ :=
  Matrix.of fun x j => signFlaggedExtract ρ hAdj hCenter (extractionChartIndex k A x) j

theorem sourceChart_isometry {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : ExtendedPauli k →* Matrix A A ℂ) (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hCenter : ρ (central k 2) = -1) :
    (sourceChart ρ hAdj hCenter)ᴴ *ₘ sourceChart ρ hAdj hCenter = 1 := by
  let E : Matrix (ChartWord k × (Bool × (ChartWord k × A))) A ℂ := signFlaggedExtract ρ hAdj hCenter
  ext i j
  let f (x : ChartWord k × (Bool × (ChartWord k × A))) := star (E x i) * E x j
  change (∑ x, f (extractionChartIndex k A x)) = _
  exact (Equiv.sum_comp (extractionChartIndex k A) f).trans
    (congrFun (congrFun (signFlaggedExtract_isometry ρ hAdj hCenter) i) j)

private theorem cvqcPrivate8_sourceChart_mulVec {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : ExtendedPauli k →* Matrix A A ℂ) (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hCenter : ρ (central k 2) = -1) (z : A → ℂ) (s y : ChartWord k) (b : Bool) (j : A) :
    (sourceChart ρ hAdj hCenter).mulVec z (bitsEquiv k y, b, s, j) =
      (signFlaggedExtract ρ hAdj hCenter).mulVec z (s, b, y, j) := by
  unfold Matrix.mulVec dotProduct
  simp only [sourceChart, Matrix.of_apply, extractionChartIndex, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

private theorem cvqcPrivate8_bitsEquiv_add_site {k : ℕ} (y : ChartWord k) (i : Fin k) :
    bitsEquiv k (y + Pi.single i 1) = Function.update (bitsEquiv k y) i (!(bitsEquiv k y i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    change decide ((y i + (Pi.single i 1 : ChartWord k) i) = 1) = !(decide (y i = 1))
    rw [Pi.single_eq_same]
    have h (u : ZMod 2) : u = 0 ∨ u = 1 := by decide +revert
    rcases h (y i) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  · simp [bitsEquiv_apply, bitsOfZMod, Pi.add_apply, hj]

noncomputable def localCanonicalAxis (w : Axis) : Matrix Bool Bool ℂ :=
  ![pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG] w

private theorem cvqcPrivate8_sourceBranchEntry_offDiag {w : Axis} (h : w = Z) (b z : Bool) :
    sourceBranchEntry b (localCanonicalAxis w) z (!z) = 0 := by
  subst w
  cases b <;> cases z <;> simp [sourceBranchEntry, localCanonicalAxis, Z, pauliZ]

private theorem cvqcPrivate8_sourceBranchEntry_diag {w : Axis} (h : w ≠ Z) (b z : Bool) :
    sourceBranchEntry b (localCanonicalAxis w) z z = 0 := by
  fin_cases w
  all_goals first | exact (h rfl).elim |
    (cases b <;> cases z <;> simp [sourceBranchEntry, localCanonicalAxis, sourceAxisF, sourceAxisG, pauliX, pauliY])

noncomputable def sourceAxisSite (k : ℕ) (A : Type*) [DecidableEq A] (i : Fin k) (w : Axis) :
    Matrix (ChartOutput k A) (ChartOutput k A) ℂ :=
  sourceFlaggedOperator (ChartWord k × A) (fun b =>
    sourceSite i (if b then (localCanonicalAxis w).map star else localCanonicalAxis w))

private theorem cvqcPrivate8_sourceAxisSite_mulVec {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (i : Fin k) (w : Axis) (ψ : ChartOutput k A → ℂ) (y : ChartWord k) (b : Bool) (s : ChartWord k) (j : A) :
    (sourceAxisSite k A i w).mulVec ψ (bitsEquiv k y, b, s, j) =
      let x := bitsEquiv k y
      if w = Z then sourceBranchEntry b (localCanonicalAxis w) (x i) (x i) * ψ (x, b, s, j)
      else sourceBranchEntry b (localCanonicalAxis w) (x i) (!(x i)) * ψ (bitsEquiv k (y + Pi.single i 1), b, s, j) := by
  let x := bitsEquiv k y
  unfold sourceAxisSite
  rw [sourceFlaggedOperator_mulVec, sourceSite_mulVec]
  change (∑ v : Bool, (if b then (localCanonicalAxis w).map star else localCanonicalAxis w) (x i) v *
      ψ (Function.update x i v, b, s, j)) =
    if w = Z then sourceBranchEntry b (localCanonicalAxis w) (x i) (x i) * ψ (x, b, s, j)
    else sourceBranchEntry b (localCanonicalAxis w) (x i) (!(x i)) * ψ (bitsEquiv k (y + Pi.single i 1), b, s, j)
  have hEntry (v : Bool) :
      (if b then (localCanonicalAxis w).map star else localCanonicalAxis w) (x i) v =
        sourceBranchEntry b (localCanonicalAxis w) (x i) v := by cases b <;> rfl
  simp only [hEntry]
  by_cases hw : w = Z
  · have hz : sourceBranchEntry b (localCanonicalAxis w) (x i) (!(x i)) = 0 :=
      cvqcPrivate8_sourceBranchEntry_offDiag hw b (x i)
    have hu : Function.update x i (x i) = x := Function.update_eq_self _ _
    rw [if_pos hw, Fintype.sum_bool]
    cases hx : x i <;>
      (try simp only [hx, Bool.not_false, Bool.not_true] at hz hu) <;>
      simp only [hz, hu, zero_mul, zero_add, add_zero]
  · have hz : sourceBranchEntry b (localCanonicalAxis w) (x i) (x i) = 0 :=
      cvqcPrivate8_sourceBranchEntry_diag hw b (x i)
    rw [if_neg hw, cvqcPrivate8_bitsEquiv_add_site, Fintype.sum_bool]
    change _ = sourceBranchEntry b (localCanonicalAxis w) (x i) (!(x i)) *
      ψ (Function.update x i (!(x i)), b, s, j)
    cases hx : x i <;>
      (try simp only [hx] at hz) <;>
      simp only [Bool.not_false, Bool.not_true, hz, zero_mul, zero_add, add_zero]

private noncomputable abbrev cvqcPrivate8_canonicalAxisRepresentation (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ := minusSectorRepresentation

private theorem cvqcPrivate8_canonicalAxisAdjoint (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    ((cvqcPrivate8_canonicalAxisRepresentation k A) g)ᴴ = (cvqcPrivate8_canonicalAxisRepresentation k A) g⁻¹ := minusSectorAction_adjoint g

private theorem cvqcPrivate8_canonicalAxisCentral (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (cvqcPrivate8_canonicalAxisRepresentation k A) (central k 2) = -1 := minusSectorAction_centralTwo

private theorem cvqcPrivate8_canonicalAxisRepresentation_apply (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    cvqcPrivate8_canonicalAxisRepresentation k A g = minusSectorAction g := rfl

noncomputable def sourceCanonicalChart (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    Matrix (ChartOutput k (MinusBasis k A)) (MinusBasis k A) ℂ :=
  sourceChart (cvqcPrivate8_canonicalAxisRepresentation k A) (cvqcPrivate8_canonicalAxisAdjoint k A) (cvqcPrivate8_canonicalAxisCentral k A)

theorem sourceCanonicalChart_isometry (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (sourceCanonicalChart k A)ᴴ *ₘ sourceCanonicalChart k A = 1 :=
  sourceChart_isometry _ _ _

/-- Each corrected represented coordinate is literally the corresponding
physical axis on the extracted data bit, in its conjugation sector. -/
theorem sourceCanonicalChart_coordinate {A : Type*} [Fintype A] [DecidableEq A] (w : Axis) (i : Fin 9) :
    sourceCanonicalChart 9 A *ₘ canonicalAxisParity w (coordinateMask i) =
      sourceAxisSite 9 (MinusBasis 9 A) i w *ₘ sourceCanonicalChart 9 A := by
  let ρ : ExtendedPauli 9 →* Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ := cvqcPrivate8_canonicalAxisRepresentation 9 A
  have hAdj (g : ExtendedPauli 9) : (ρ g)ᴴ = ρ g⁻¹ := cvqcPrivate8_canonicalAxisAdjoint 9 A g
  have hCenter : ρ (central 9 2) = -1 := cvqcPrivate8_canonicalAxisCentral 9 A
  have hr (g : ExtendedPauli 9) : minusSectorAction (A := A) g = ρ g := (cvqcPrivate8_canonicalAxisRepresentation_apply 9 A g).symm
  apply Matrix.mulVec_injective
  funext ψ r
  obtain ⟨x, b, s, j⟩ := r
  obtain ⟨y, rfl⟩ := (bitsEquiv 9).surjective x
  simp only [← Matrix.mulVec_mulVec, cvqcPrivate8_sourceAxisSite_mulVec, sourceCanonicalChart, cvqcPrivate8_sourceChart_mulVec]
  have hMask : coordinateMask i = axisMask i := rfl
  have hW : w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G := by
    have h : ∀ a : Axis, a = X ∨ a = Y ∨ a = Z ∨ a = F ∨ a = G := by decide
    exact h w
  have hBasic (u : Axis) (hu : u ≠ F ∧ u ≠ G) :
      canonicalAxisParity (A := A) u (coordinateMask i) = minusSectorAction (pauliAxisWord u (coordinateMask i)) :=
    canonicalAxisParity_pauli u (coordinateMask i) hu
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · rw [hBasic X (by decide), show pauliAxisWord X (coordinateMask i) = xWord (coordinateMask i) from rfl,
      if_neg (by decide : X ≠ Z), hMask, hr]
    exact @signFlaggedExtract_X_site 9 (MinusBasis 9 A) _ _ ρ hAdj hCenter i s y b j ψ
  · rw [hBasic Y (by decide), show pauliAxisWord Y (coordinateMask i) = yWord (coordinateMask i) from rfl,
      if_neg (by decide : Y ≠ Z), yWord_normal, coordinateMask_weight, hMask, hr]
    exact @signFlaggedExtract_Y_site 9 (MinusBasis 9 A) _ _ ρ hAdj hCenter i s y b j ψ
  · rw [hBasic Z (by decide), show pauliAxisWord Z (coordinateMask i) = zWord (coordinateMask i) from rfl,
      if_pos rfl, hMask, hr]
    exact @signFlaggedExtract_Z_site 9 (MinusBasis 9 A) _ _ ρ hAdj hCenter i s y b j ψ
  · rw [canonicalAxisParity_F, if_neg (by decide : F ≠ Z), hMask]
    exact signFlaggedExtract_F_site ρ hAdj hCenter i s y b j ψ
  · rw [canonicalAxisParity_G, if_neg (by decide : G ≠ Z), hMask]
    exact signFlaggedExtract_G_site ρ hAdj hCenter i s y b j ψ

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeCentralFlag


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket ExtendedPauli
open scoped Matrix

/-- The rest of the two regular-group tags after the first central exponent. -/
abbrev headTagTail (k : ℕ) : ℕ := 3 * k + (2 + 3 * k)

private def cvqcPrivate9_controlPairEquiv (n : ℕ) : Qubits (n + 2) ≃ Qubits 2 × Qubits n where
  toFun x := (![x 0, x 1], Fin.tail (Fin.tail x))
  invFun p := controlCons (p.1 0) (controlCons (p.1 1) p.2)
  left_inv x := by
    funext i
    refine Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  right_inv p := by
    rcases p with ⟨h, t⟩
    change (![h 0, h 1], t) = (h, t)
    congr 1
    funext i
    fin_cases i <;> rfl

/-- Lay out the first two selector bits as the central exponent of the
first group tag. All other group coordinates remain binary spectators. -/
def headedPauliLabels (k : ℕ) : Qubits (headTagTail k + 2) ≃ ExtendedPauli k × ExtendedPauli k :=
  (cvqcPrivate9_controlPairEquiv (headTagTail k)).trans
    (((Equiv.refl _).prodCongr (qubitsAppendEquiv (3 * k) (2 + 3 * k))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr
          ((Equiv.prodCongr phaseTag (wordTag k)).trans
            { toFun := fun p => ⟨p.1, p.2⟩
              invFun := fun g => (g.phase, g.word)
              left_inv := fun p => by cases p; rfl
              right_inv := fun g => by cases g; rfl })
          (normalTag k))))

private theorem cvqcPrivate9_headedPauliLabels_apply {k : ℕ} (lo hi : Bool) (r : Qubits (headTagTail k)) :
    headedPauliLabels k (controlCons lo (controlCons hi r)) =
      (⟨phaseTag ![lo, hi], wordTag k ((qubitsAppendEquiv (3 * k) (2 + 3 * k) r).1)⟩,
        normalTag k ((qubitsAppendEquiv (3 * k) (2 + 3 * k) r).2)) := rfl

private theorem cvqcPrivate9_headTag_count (k : ℕ) : headTagTail k + 2 = 2 * (2 + 3 * k) := by unfold headTagTail; omega

private theorem cvqcPrivate9_central_inv {k : ℕ} (p : ZMod 4) :
    (central k p)⁻¹ = central k (-p) := by
  apply inv_eq_of_mul_eq_one_left
  rw [central_mul, neg_add_cancel]
  rfl

private theorem cvqcPrivate9_headedPauliLabels_hi {k : ℕ} (lo hi : Bool) (r : Qubits (headTagTail k)) :
    headedPauliLabels k (controlCons lo (controlCons (!hi) r)) =
      (central k 2 * (headedPauliLabels k (controlCons lo (controlCons hi r))).1,
        (headedPauliLabels k (controlCons lo (controlCons hi r))).2) := by
  simp only [cvqcPrivate9_headedPauliLabels_apply, central_left_coords, Prod.mk.injEq, and_true]
  refine congrArg (fun p => ExtendedPauli.mk p _) ?_
  rw [add_comm]
  exact phaseTag_flip_high ![lo, hi]

private theorem cvqcPrivate9_headedPauliLabels_rotate {k : ℕ} (lo hi : Bool) (r : Qubits (headTagTail k)) :
    headedPauliLabels k (controlCons (!lo) (controlCons (xor hi (!lo)) r)) =
      ((central k 1)⁻¹ * (headedPauliLabels k (controlCons lo (controlCons hi r))).1,
        (headedPauliLabels k (controlCons lo (controlCons hi r))).2) := by
  simp only [cvqcPrivate9_headedPauliLabels_apply, cvqcPrivate9_central_inv, central_left_coords, Prod.mk.injEq, and_true]
  refine congrArg (fun p => ExtendedPauli.mk p _) ?_
  cases lo <;> cases hi <;> decide

private theorem cvqcPrivate9_regularTranslation {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (g : G) (ψ : (G × G) × A → ℂ) (p : (G × G) × A) :
    (groupDilationAction g *ᵥ ψ) p = ψ ((g⁻¹ * p.1.1, p.1.2), p.2) := by
  classical
  simp [Matrix.mulVec, dotProduct, groupDilationAction_entry]

/-- The compiled regular dilation before the three-gate conjugation flag change. -/
def headedPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    Layered (width (n + 1) (headTagTail k + 2)) :=
  uniformDilation (headTagTail k + 2) (fun y =>
    compiledPauliWord B j ((headedPauliLabels k y).2 * (headedPauliLabels k y).1⁻¹))

private theorem cvqcPrivate9_phaseAnchor_smul {n : ℕ} (c : ℂ) (ψ : QState n) :
    c • phaseAnchorInput ψ = phaseAnchorInput (c • ψ) := by
  funext z
  simp only [phaseAnchorInput, withPacket, Pi.smul_apply, smul_eq_mul]
  split <;> simp

/-- The original Gowers–Hatami isometry, placed on explicit binary phase
and word tracks with its phase anchor and fresh scratch. -/
noncomputable def headedRegularState {n k : ℕ} (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) :
    QState (width (n + 1) (headTagTail k + 2)) :=
  state (headTagTail k + 2) (fun y => phaseAnchorInput (fun a => v (headedPauliLabels k y, a)))

theorem run_headedPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    runLayered (headedPauliDilation B j)
      (state (headTagTail k + 2) (blankLabels (headTagTail k + 2) (phaseAnchorInput ψ))) =
        headedRegularState (groupDilation (compiledPauliMatrix B j) *ᵥ ψ) := by
  rw [headedPauliDilation, uniformDilation_run, headedRegularState]
  congr 1
  funext y
  rw [compiledPauliWord_run, cvqcPrivate9_phaseAnchor_smul]
  apply congrArg phaseAnchorInput
  funext a
  rw [Pi.smul_apply, groupDilation_mulVec_entry, extendedPauli_tag_card, Nat.cast_pow, Nat.cast_ofNat,
    show selectorScale ^ (headTagTail k + 2) = _ by
      calc
        _ = selectorScale ^ (2 * (2 + 3 * k)) := congrArg (selectorScale ^ ·) (cvqcPrivate9_headTag_count k)
        _ = _ := selectorScale_pow_twice (2 + 3 * k)]
  simp [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]

/-- Native three-gate conjugation-flag change of basis. -/
def centralFlagBasis (n k : ℕ) : Layered (width (n + 1) (headTagTail k + 2)) :=
  Steane.embedCircuit (headPhaseWires (width (n + 1) (headTagTail k))) headPhaseBasis

/-- Native reflection of the measured conjugation flag. -/
def centralFlagZ (n k : ℕ) : Layered (width (n + 1) (headTagTail k + 2)) :=
  Steane.embedCircuit (headPhaseWires (width (n + 1) (headTagTail k))) headPhaseZ

@[simp] theorem centralFlagBasis_numInstr (n k : ℕ) : numInstr (centralFlagBasis n k) = 3 := by
  exact NativeRoutedLookup.embedCircuit_numInstr _ _

@[simp] theorem centralFlagZ_numInstr (n k : ℕ) : numInstr (centralFlagZ n k) = 2 := by
  exact NativeRoutedLookup.embedCircuit_numInstr _ _

/-- The compiled extraction followed by its physical flag basis. -/
def flaggedPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    Layered (width (n + 1) (headTagTail k + 2)) :=
  headedPauliDilation B j ++ centralFlagBasis n k

theorem run_flaggedPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    runLayered (flaggedPauliDilation B j)
      (state (headTagTail k + 2) (blankLabels (headTagTail k + 2) (phaseAnchorInput ψ))) =
      runLayered (centralFlagBasis n k) (headedRegularState (groupDilation (compiledPauliMatrix B j) *ᵥ ψ)) := by
  unfold flaggedPauliDilation runLayered
  rw [List.foldl_append]
  change runLayered (centralFlagBasis n k) (runLayered (headedPauliDilation B j) _) = _
  rw [run_headedPauliDilation]
  rfl

theorem flaggedPauliDilation_numInstr_le {n k : ℕ} (B : RoundStep n) (j : Fin k)
    (size : ℕ) (hSize : ∀ g, numInstr (compiledPauliWord B j g) ≤ size) :
    numInstr (flaggedPauliDilation B j) ≤ (headTagTail k + 2) + 152 ^ (headTagTail k + 2) * (size + 1) + 3 := by
  have h : numInstr (flaggedPauliDilation B j) =
      numInstr (headedPauliDilation B j) + numInstr (centralFlagBasis n k) := by
    simp [flaggedPauliDilation, numInstr]
  rw [h, centralFlagBasis_numInstr]
  exact Nat.add_le_add_right (uniformDilation_numInstr_le _ _ size (fun _ => hSize _)) 3

private noncomputable def cvqcPrivate9_flagSlices {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) (b : Qubits 2) :
    QState (width (n + 1) (headTagTail k)) :=
  state (headTagTail k) (fun r => phaseAnchorInput (fun a =>
    v (headedPauliLabels k (controlCons (b 0) (controlCons (b 1) r)), a)))

private theorem cvqcPrivate9_regularState_eq_slices {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) :
    headedRegularState v = state 2 (cvqcPrivate9_flagSlices v) :=
  state_headPhase _ _

private theorem cvqcPrivate9_flagSlices_smul {n k : ℕ} (c : ℂ)
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) (b : Qubits 2) :
    cvqcPrivate9_flagSlices (c • v) b = c • cvqcPrivate9_flagSlices v b := by
  unfold cvqcPrivate9_flagSlices
  rw [← state_smul]
  congr 1
  funext r
  rw [cvqcPrivate9_phaseAnchor_smul]
  rfl

private theorem cvqcPrivate9_flagSlices_minus {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ)
    (hv : groupDilationAction (central k 2) *ᵥ v = -v) (lo : Bool) :
    cvqcPrivate9_flagSlices v ![lo, true] = (-1 : ℂ) • cvqcPrivate9_flagSlices v ![lo, false] := by
  unfold cvqcPrivate9_flagSlices
  rw [← state_smul]
  congr 1
  funext r
  rw [cvqcPrivate9_phaseAnchor_smul]
  apply congrArg phaseAnchorInput
  funext a
  have h := congrFun hv (headedPauliLabels k (controlCons lo (controlCons false r)), a)
  rw [cvqcPrivate9_regularTranslation, cvqcPrivate9_central_inv, show -(2 : ZMod 4) = 2 by decide] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
  have hLabels : headedPauliLabels k (controlCons lo (controlCons true r)) =
      (central k 2 * (headedPauliLabels k (controlCons lo (controlCons false r))).1,
        (headedPauliLabels k (controlCons lo (controlCons false r))).2) :=
    cvqcPrivate9_headedPauliLabels_hi lo false r
  rw [hLabels]
  exact h

private theorem cvqcPrivate9_flagSlices_rotate {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) (b : Qubits 2) :
    cvqcPrivate9_flagSlices (groupDilationAction (central k 1) *ᵥ v) b = cvqcPrivate9_flagSlices v ![!(b 0), xor (b 1) (!(b 0))] := by
  unfold cvqcPrivate9_flagSlices
  congr 1
  funext r
  apply congrArg phaseAnchorInput
  funext a
  rw [cvqcPrivate9_regularTranslation]
  change v (((central k 1)⁻¹ * _, _), a) =
    v (headedPauliLabels k (controlCons (!(b 0)) (controlCons (xor (b 1) (!(b 0))) r)), a)
  rw [cvqcPrivate9_headedPauliLabels_rotate]

private theorem cvqcPrivate9_centralFlagBasis_run {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) :
    runLayered (centralFlagBasis n k) (headedRegularState v) =
      state 2 (fun b x => runLayered headPhaseBasis (fun b' => cvqcPrivate9_flagSlices v b' x) b) := by
  rw [cvqcPrivate9_regularState_eq_slices]
  exact run_headPhaseWires _ _

/-- On the physical minus sector, the normalized order-four translation is
the actual native Z reflection on the first wire after the basis change. -/
theorem centralFlagBasis_intertwines {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ)
    (hv : groupDilationAction (central k 2) *ᵥ v = -v) :
    runLayered (centralFlagZ n k) (runLayered (centralFlagBasis n k) (headedRegularState v)) =
      runLayered (centralFlagBasis n k)
        (headedRegularState ((-Complex.I) • (groupDilationAction (central k 1) *ᵥ v))) := by
  rw [cvqcPrivate9_centralFlagBasis_run, cvqcPrivate9_centralFlagBasis_run]
  change runLayered (Steane.embedCircuit (headPhaseWires _) headPhaseZ) (state 2 _) = _
  rw [run_headPhaseWires]
  congr 1
  funext b a
  rw [run_headPhaseZ]
  have hSlices (b' : Qubits 2) :
      cvqcPrivate9_flagSlices ((-Complex.I) • (groupDilationAction (central k 1) *ᵥ v)) b' a =
        (-Complex.I) * phaseRotation (fun t => cvqcPrivate9_flagSlices v t a) b' := by
    rw [cvqcPrivate9_flagSlices_smul, cvqcPrivate9_flagSlices_rotate]
    rfl
  simp only [hSlices]
  change _ = runLayered headPhaseBasis ((-Complex.I) • phaseRotation (fun t => cvqcPrivate9_flagSlices v t a)) b
  rw [Steane.runLayered_smul]
  have hb : ![b 0, b 1] = b := by funext i; fin_cases i <;> rfl
  have hR := run_headPhaseBasis_rotation (fun t => cvqcPrivate9_flagSlices v t a)
    (fun lo => by simpa using congrFun (cvqcPrivate9_flagSlices_minus v hv lo) a) (b 0) (b 1)
  rw [hb] at hR
  rw [Pi.smul_apply, smul_eq_mul, hR, ← mul_assoc]
  cases b 0 <;> simp

private theorem cvqcPrivate9_compiledDilation_minus {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    groupDilationAction (central k 2) *ᵥ (groupDilation (compiledPauliMatrix B j) *ᵥ ψ) =
      -(groupDilation (compiledPauliMatrix B j) *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec]
  have h := groupDilation_central_sign (compiledPauliMatrix B j) (central k 2) (compiledPauliMatrix_sign B j)
  exact (congrArg (fun m => m *ᵥ ψ) h).trans (Matrix.neg_mulVec _ _)

/-- Two S gates on the output of the compiled extraction apply the exact
conjugation flag reflection needed by the dephasing test in HN Lemma 4.31. -/
theorem run_flaggedPauliDilation_reflection {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    let v := groupDilation (compiledPauliMatrix B j) *ᵥ ψ
    runLayered (centralFlagZ n k)
      (runLayered (flaggedPauliDilation B j)
        (state (headTagTail k + 2) (blankLabels (headTagTail k + 2) (phaseAnchorInput ψ)))) =
      runLayered (centralFlagBasis n k)
        (headedRegularState ((-Complex.I) • (groupDilationAction (central k 1) *ᵥ v))) := by
  rw [run_flaggedPauliDilation]
  exact centralFlagBasis_intertwines _ (cvqcPrivate9_compiledDilation_minus B j ψ)

/-- The signed source dilation and the extracted native state use the
same amplitudes, under the central-minus embedding and the flag chart. -/
theorem run_flaggedPauliDilation_signed {n : ℕ} (B : RoundStep n) (j : Fin 9) (ψ : QState n) :
    runLayered (flaggedPauliDilation B j)
      (state (headTagTail 9 + 2) (blankLabels (headTagTail 9 + 2) (phaseAnchorInput ψ))) =
      runLayered (centralFlagBasis n 9)
        (headedRegularState (minusBasisEmbedding *ᵥ (sourceSignedDilation B j *ᵥ ψ))) := by
  rw [run_flaggedPauliDilation, Matrix.mulVec_mulVec]
  have h := minusSectorDilation_embed (compiledPauliMatrix B j) (compiledPauliMatrix_sign B j)
  exact congrArg (fun M => runLayered (centralFlagBasis n 9) (headedRegularState (M *ᵥ ψ))) h.symm

/-- The physical flag reflection represents the same central operator
in the signed source space used by the rigidity estimates. -/
theorem run_flaggedPauliDilation_signed_reflection {n : ℕ} (B : RoundStep n) (j : Fin 9) (ψ : QState n) :
    runLayered (centralFlagZ n 9) (runLayered (flaggedPauliDilation B j)
      (state (headTagTail 9 + 2) (blankLabels (headTagTail 9 + 2) (phaseAnchorInput ψ)))) =
      runLayered (centralFlagBasis n 9) (headedRegularState (minusBasisEmbedding *ᵥ
        (((-Complex.I) • minusSectorAction (A := Qubits n) (central 9 1)) *ᵥ
          (sourceSignedDilation B j *ᵥ ψ)))) := by
  rw [run_flaggedPauliDilation_reflection]
  have hJ : minusBasisEmbedding *ₘ sourceSignedDilation B j = groupDilation (compiledPauliMatrix B j) :=
    minusSectorDilation_embed _ (compiledPauliMatrix_sign B j)
  let R := groupDilationAction (A := Qubits n) (central 9 1)
  let T := minusSectorAction (A := Qubits n) (central 9 1)
  let J := minusBasisEmbedding (n := 9) (A := Qubits n)
  let V := sourceSignedDilation B j
  have hAct : R *ₘ J = J *ₘ T := minusSectorAction_intertwine _
  have h : R *ᵥ (groupDilation (compiledPauliMatrix B j) *ᵥ ψ) = J *ᵥ (T *ᵥ (V *ᵥ ψ)) := by
    calc
      _ = R *ᵥ (J *ᵥ (V *ᵥ ψ)) := congrArg (fun w => R *ᵥ w)
        ((congrArg (fun M => M *ᵥ ψ) hJ.symm).trans (Matrix.mulVec_mulVec (v := ψ) J V).symm)
      _ = (R *ₘ J) *ᵥ (V *ᵥ ψ) := Matrix.mulVec_mulVec _ _ _
      _ = (J *ₘ T) *ᵥ (V *ᵥ ψ) := congrArg (fun M => M *ᵥ (V *ᵥ ψ)) hAct
      _ = _ := (Matrix.mulVec_mulVec _ _ _).symm
  apply congrArg (fun u => runLayered (centralFlagBasis n 9) (headedRegularState u))
  change (-Complex.I) • (R *ᵥ (groupDilation (compiledPauliMatrix B j) *ᵥ ψ)) =
    J *ᵥ (((-Complex.I) • T) *ᵥ (V *ᵥ ψ))
  rw [h, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- A full candidate group word uses at most six native parity reflections
and two anchor phase gates. -/
theorem compiledPauliWord_numInstr_le {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) :
    numInstr (compiledPauliWord B j g) ≤ 6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 2 := by
  let N := 8 * (n + numInstr B.circ) + 2 * B.outW.length
  have hAppend {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hNormal : numInstr (pauliNormalWord B g.word) ≤ 3 * N := by
    simp only [pauliNormalWord, hAppend]
    have hX := pauliBasisWord_numInstr_le B X (fun i => (g.word i).x)
    have hG := pauliBasisWord_numInstr_le B G (fun i => (g.word i).g)
    have hZ := pauliBasisWord_numInstr_le B Z (fun i => (g.word i).z)
    change _ ≤ N at hX hG hZ
    omega
  have hPhase : numInstr (pauliPhaseWord B j) ≤ 3 * N := by
    simp only [pauliPhaseWord, hAppend]
    have hX := pauliBasisWord_numInstr_le B X (coordinateMask j)
    have hZ := pauliBasisWord_numInstr_le B Z (coordinateMask j)
    have hY := pauliBasisWord_numInstr_le B Y (coordinateMask j)
    change _ ≤ N at hX hZ hY
    omega
  change numInstr (Steane.embedCircuit (coreWire n 1)
    (pauliNormalWord B g.word ++ (if g.phase.val.testBit 0 then pauliPhaseWord B j else [])) ++
    List.replicate (if g.phase.val.testBit 1 then 2 else 0) [.s (packetWire n 1 0)]) ≤ 6 * N + 2
  rw [hAppend, NativeRoutedLookup.embedCircuit_numInstr, hAppend]
  have hOptional : numInstr (if g.phase.val.testBit 0 then pauliPhaseWord B j else []) ≤ 3 * N := by
    cases g.phase.val.testBit 0
    · exact Nat.zero_le _
    · exact hPhase
  have hAnchor : numInstr (List.replicate (if g.phase.val.testBit 1 then 2 else 0)
      [.s (packetWire n 1 0)]) ≤ 2 := by
    cases g.phase.val.testBit 1
    · exact Nat.zero_le 2
    · exact Nat.le_refl 2
  omega

/-- For the source's fixed nine-coordinate test, the gate count is linear
in the prover width, response size, and number of output wires. -/
theorem flaggedPauliDilation_size {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    numInstr (flaggedPauliDilation B j) ≤
      58 + 152 ^ 58 * (6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 3) + 3 := by
  exact flaggedPauliDilation_numInstr_le B j _ (compiledPauliWord_numInstr_le B j)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSignedDephasing


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev sourceDephasingOrder : Fin 3 → Fin 3 := ![0, 2, 1]

def sourceDephasingAxis (i : Fin 3) : Axis := sourceAxes false (sourceDephasingOrder i)

/-- The ordinary central conjugation flag in the exact signed representation. -/
noncomputable def sourceConjugationFlag {A : Type*} [Fintype A] [DecidableEq A] :
    Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  (-Complex.I) • minusSectorAction (central 9 1)

private theorem cvqcPrivate10_minusAction_norm (A : Type*) [Fintype A] [DecidableEq A]
    (g : ExtendedPauli 9) (v : MinusBasis 9 A → ℂ) :
    bornWeight (minusSectorAction g *ᵥ v) = bornWeight v := by
  let U : Matrix (MinusBasis 9 A) _ ℂ := minusSectorAction g
  have hIso : Uᴴ * U = 1 := by
    calc
      _ = minusSectorAction (g⁻¹ * g) := by
        change (minusSectorAction (A := A) g)ᴴ * _ = _
        rw [minusSectorAction_adjoint]
        exact (minusSectorAction_mul (A := A) g⁻¹ g).symm
      _ = _ := by rw [inv_mul_cancel, minusSectorAction_one]
  exact bornWeight_isometry U hIso v

private theorem cvqcPrivate10_sourceConjugationFlag_norm (A : Type*) [Fintype A] [DecidableEq A]
    (v : MinusBasis 9 A → ℂ) : bornWeight (sourceConjugationFlag *ᵥ v) = bornWeight v := by
  unfold sourceConjugationFlag
  rw [Matrix.smul_mulVec]
  have hUnit : ‖-Complex.I‖ = 1 := by simp
  simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, hUnit, one_mul]
  exact cvqcPrivate10_minusAction_norm A (central 9 1) v

private theorem cvqcPrivate10_coordinateMask_weight (j : Fin 9) : hammingWeight (coordinateMask j) = 1 := by
  unfold hammingWeight
  have h : (Finset.univ.filter fun i => coordinateMask j i = true) = {j} := by
    ext i
    simp [coordinateMask]
  rw [h, Finset.card_singleton]

private theorem cvqcPrivate10_coordinateY_factor (j : Fin 9) :
    yWord (coordinateMask j) = central 9 1 * xWord (coordinateMask j) * zWord (coordinateMask j) := by
  rw [mul_assoc, central_left_coords]
  apply ExtendedPauli.ext
  · simp [yWord, cvqcPrivate10_coordinateMask_weight, xWord, zWord, ExtendedPauliLetter.phaseTwist]
  · funext i
    simp [yWord, xWord, zWord, ExtendedPauliLetter.product]

theorem sourceConjugationFlag_product (A : Type*) [Fintype A] [DecidableEq A] (j : Fin 9)
    (v : MinusBasis 9 A → ℂ) :
    sourceConjugationFlag *ᵥ
      (minusSectorAction (pauliAxisWord X (coordinateMask j)) *ᵥ
        (minusSectorAction (pauliAxisWord Z (coordinateMask j)) *ᵥ v)) =
      (-Complex.I) • (minusSectorAction (pauliAxisWord Y (coordinateMask j)) *ᵥ v) := by
  change ((-Complex.I) • minusSectorAction (central 9 1)) *ᵥ
      (minusSectorAction (xWord (coordinateMask j)) *ᵥ (minusSectorAction (zWord (coordinateMask j)) *ᵥ v)) =
    (-Complex.I) • (minusSectorAction (yWord (coordinateMask j)) *ᵥ v)
  rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  apply congrArg (fun T : Matrix (MinusBasis 9 A) _ ℂ => (-Complex.I) • (T *ᵥ v))
  calc
    _ = minusSectorAction (A := A) (central 9 1 * xWord (coordinateMask j)) *
        minusSectorAction (zWord (coordinateMask j)) :=
      congrArg (fun T : Matrix (MinusBasis 9 A) _ ℂ => T * minusSectorAction (zWord (coordinateMask j)))
        (minusSectorAction_mul (A := A) _ _).symm
    _ = minusSectorAction (A := A) (central 9 1 * xWord (coordinateMask j) * zWord (coordinateMask j)) :=
      (minusSectorAction_mul (A := A) _ _).symm
    _ = _ := congrArg (minusSectorAction (A := A)) (cvqcPrivate10_coordinateY_factor j).symm

private noncomputable abbrev cvqcPrivate10_sourceEnsemble {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) :=
  compiledCHSHFirstState S κ L (Question.frameWidth 9) first
    (q.fixedCode (Question.frameWidth 9)) (runLayered prep (zeroState n))

/-- Acceptance of a detector on the literal source ensemble, with all first
report, key-generation and encryption randomness summed out. -/
noncomputable def sourceDetectorValue {n : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (q : Question 9) : ℝ :=
  dephasingEnsembleWeight fun r => M (cvqcPrivate10_sourceEnsemble S κ L first prep q r)

def SourceDetectorHiding {n : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (η : ℝ) : Prop :=
  ∀ q p : Question 9, q.jointSize ≤ 3 → p.jointSize ≤ 3 →
    |sourceDetectorValue S κ L first prep M q - sourceDetectorValue S κ L first prep M p| ≤ η

private theorem cvqcPrivate10_sourceEnsemble_weight {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) : dephasingEnsembleWeight (cvqcPrivate10_sourceEnsemble S κ L first prep q) = 1 := by
  unfold dephasingEnsembleWeight
  rw [compiledCHSHFirstState_sum]
  exact (runLayered_preserves_born_weight prep (zeroState n)).trans (bornWeight_zeroState n)

private theorem cvqcPrivate10_sourceParity_detector_insert_of_score {n : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n) (prep : Layered n)
    (decode : RSPFirstDecoder) (ε η ηDet : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (i : Fin 3) (a : Qubits 9)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (hHide : SourceDetectorHiding S κ L first prep M ηDet)
    (hHideU : SourceDetectorHiding S κ L first prep
      (M.comp (pauliBasisMatrix B (sourceAxes false i) a).mulVecLin) ηDet) :
    |sourceDetectorValue S κ L first prep M q - sourceDetectorValue S κ L first prep
      (M.comp (pauliBasisMatrix B (sourceAxes false i) a).mulVecLin) q| ≤
      4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet := by
  let W := sourceAxes false i
  let Q : Question 9 := .basis (.pure W)
  let T := wrapConsistency (smallLarge (.pure W) a) true true
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  let U := pauliBasisMatrix B W a
  let φ := cvqcPrivate10_sourceEnsemble S κ L first prep Q
  have hQ : Q.jointSize ≤ 3 := by change 0 ≤ 3; decide
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hItem, hTrial⟩ :=
      sourceTrial_smallLarge (sampleSourceCoins 0 (fun j => j.elim0)) false i a true true
    exact ⟨coins, by rw [hItem]; decide, hTrial⟩
  let expected (record : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun j => (decodedLabel S κ L ℓ record (Q.fixedCode ℓ) decode).getD j.val false) a
  have hm := (pureParity_marginal_loss S κ L first B prep decode W a hOut).trans hLoss
  have hDefect : dephasingEnsembleWeight (fun r => U *ᵥ φ r - answerSign (expected r) • φ r) ≤ 4 * δ := by
    unfold dephasingEnsembleWeight
    have hPt (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :
        bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) =
          4 * bornWeight ((1 - B.responseEffect Q.code
            (fun z => decide (parityReport ((reportMask (w := B.outW.length) a).map Fin.val) z = expected r))) *ᵥ φ r) :=
      B.responseSign_bit_branch_defect _ _ _ _
    simp only [hPt, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  exact detector_insert_via_matched_question (cvqcPrivate10_sourceEnsemble S κ L first prep q) φ U.mulVecLin M
    (fun r => answerSign (expected r)) (fun r => by unfold answerSign; split <;> simp)
    (bornWeight_isometry U (pauliBasisMatrix_isometry B W a)) hM
    (cvqcPrivate10_sourceEnsemble_weight S κ L first prep Q).le δ ηDet hDefect (hHide q Q hFit hQ) (hHideU q Q hFit hQ)

/-- The three input effects whose ciphertext hiding certifies dephasing
for one uniformly chosen detector on the signed source space. -/
noncomputable def dephasingInputDetectors {n : ℕ} {C : Type*} (B : RoundStep n) (anchor j : Fin 9)
    (M : (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (C → ℂ)) : Fin 3 → QState n →ₗ[ℂ] (C → ℂ) :=
  let V := (sourceSignedDilation B anchor).mulVecLin
  let F : (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (MinusBasis 9 (Qubits n) → ℂ) :=
    (sourceConjugationFlag (A := Qubits n)).mulVecLin
  let P := (minusSectorAction (A := Qubits n) (pauliAxisWord X (coordinateMask j))).mulVecLin
  ![((M.comp F).comp V), (((M.comp F).comp P).comp V), M.comp V]

/-- Quantitative dephasing of the same signed source ensemble as the
rigidity theorem, with explicit effects for the six CPA comparisons. -/
theorem sourceSignedDephasing_of_score {n : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n) (prep : Layered n)
    (decode : RSPFirstDecoder) (ε η ηDet : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor j : Fin 9) (M : (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (C → ℂ))
    (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (hDetector : ∀ i, SourceDetectorHiding S κ L first prep (dephasingInputDetectors B anchor j M i) ηDet ∧
      SourceDetectorHiding S κ L first prep ((dephasingInputDetectors B anchor j M i).comp
        (pauliBasisMatrix B (sourceDephasingAxis i) (coordinateMask j)).mulVecLin) ηDet) :
    let D := dephasingInputDetectors B anchor j M
    |sourceDetectorValue S κ L first prep (D 0) q - sourceDetectorValue S κ L first prep (D 2) q| ≤
      3 * (4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet +
        2 * Real.sqrt (10 * parityWordLoss bits ε η 1)) := by
  let φ := cvqcPrivate10_sourceEnsemble S κ L first prep q
  let a := coordinateMask j
  let V := (sourceSignedDilation B anchor).mulVecLin
  let F : (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (MinusBasis 9 (Qubits n) → ℂ) :=
    (sourceConjugationFlag (A := Qubits n)).mulVecLin
  let P (i : Fin 3) := (minusSectorAction (A := Qubits n) (pauliAxisWord (sourceDephasingAxis i) a)).mulVecLin
  let U (i : Fin 3) := (pauliBasisMatrix B (sourceDephasingAxis i) a).mulVecLin
  let D := dephasingInputDetectors B anchor j M
  let δ := 10 * parityWordLoss bits ε η 1
  let τ := 4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet
  have hV : ∀ u, bornWeight (V u) = bornWeight u :=
    bornWeight_isometry _ (sourceSignedDilation_isometry B anchor)
  have hF (u : MinusBasis 9 (Qubits n) → ℂ) : bornWeight (F u) = bornWeight u := by
    simpa only [F, Matrix.mulVecLin_apply] using cvqcPrivate10_sourceConjugationFlag_norm (Qubits n) u
  have hU (i) : ∀ u, bornWeight (U i u) = bornWeight u :=
    bornWeight_isometry _ (pauliBasisMatrix_isometry B (sourceDephasingAxis i) a)
  have hP (i : Fin 3) (u : MinusBasis 9 (Qubits n) → ℂ) : bornWeight (P i u) = bornWeight u := by
    simpa only [P, Matrix.mulVecLin_apply] using cvqcPrivate10_minusAction_norm (Qubits n) (pauliAxisWord (sourceDephasingAxis i) a) u
  have hDefect (i) : dephasingEnsembleWeight (fun r => V (U i (φ r)) - P i (V (φ r))) ≤ δ := by
    let t : TestedParity := (false, sourceDephasingOrder i, a)
    have hRig := testedParityWord_rigidity_of_score S κ L bits first B prep decode ε η hε hη
      hChsh hScore hHide hComb wire hOut q hFit anchor [t] (by change 1 ≤ 5; decide)
    dsimp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, zero_add] at hRig
    simp only [largeParityProduct, testedParityGroupProduct, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at hRig
    rw [sourceQuestionDensity_mass] at hRig
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hRig
    exact hRig
  have hContract (i : Fin 3) (u : QState n) : bornWeight (D i u) ≤ bornWeight u := by
    fin_cases i
    · exact (hM _).trans (by exact Eq.le ((hF _).trans (hV _)))
    · exact (hM _).trans (by exact Eq.le ((hF _).trans ((hP 0 _).trans (hV _))))
    · exact (hM _).trans (hV _).le
  have hStep (i : Fin 3) :=
    cvqcPrivate10_sourceParity_detector_insert_of_score S κ L bits first B prep decode ε η ηDet hChsh hScore hOut q hFit
      (sourceDephasingOrder i) a (D i) (hContract i) (hDetector i).1 (hDetector i).2
  have hProd (u : MinusBasis 9 (Qubits n) → ℂ) : F (P 0 (P 1 u)) = (-Complex.I) • P 2 u := by
    simp only [F, P, Matrix.mulVecLin_apply]
    exact sourceConjugationFlag_product (Qubits n) j u
  have hY := hStep 2
  rw [abs_sub_comm] at hY
  have hBound := flag_dephasing_six_steps φ V U P F M hV hU hP hF hM (-Complex.I) (by simp) hProd
    (fun _ => τ) (fun _ => δ) hDefect (hStep 0) (hStep 1) hY
  rw [cvqcPrivate10_sourceEnsemble_weight] at hBound
  simp only [Real.sqrt_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hBound
  exact hBound

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNDephasingPacket


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

/-- A native continuation certifies the detector on every concrete encrypted
first response, aggregating the original measured report. -/
def RealizesSourceDetector {n m : ℕ} {C : Type*} [Fintype C]
    (first : RoundStep n) (prep : Layered n) (M : QState n →ₗ[ℂ] (C → ℂ))
    (T : FixedPacketTest m) : Prop :=
  ∀ ek ct : Str, T.packetValue ek ct =
    ∑ r : Qubits first.outW.length,
      bornWeight (M (project first.outW r (runLayered first.circ
        (loadX first.inW (padEnc (tup [ek, ct])) (runLayered prep (zeroState n))))))

theorem sourceDetectorValue_eq_packet {n m : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (T : FixedPacketTest m)
    (hT : RealizesSourceDetector first prep M T) (q : Question 9) :
    sourceDetectorValue S κ L first prep M q =
      T.encryptedPacketValue S κ L (Question.frameWidth 9) (q.fixedCode (Question.frameWidth 9)) := by
  let ℓ := Question.frameWidth 9
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  have hc : 0 ≤ c := by positivity
  simp only [sourceDetectorValue, dephasingEnsembleWeight, FixedPacketTest.encryptedPacketValue,
    Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => ?_
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 (q.fixedCode ℓ) (List.ofFn e)
  let φ := runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct]))
    (runLayered prep (zeroState n)))
  change (∑ r : Qubits first.outW.length,
      bornWeight (M (Complex.ofReal (Real.sqrt c) • project first.outW r φ))) = c * T.packetValue keys.2 ct
  rw [hT keys.2 ct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, bornWeight_scaleSqrt c hc]

/-- For a certified detector, the CPA adversary is the literal two-round
packet program, with the same ciphertext and key caps as the source test. -/
theorem sourceDetectorHiding_of_indcpa {n m : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L K N : ℕ) (first : RoundStep n) (prep : Layered n)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (T : FixedPacketTest m)
    (hT : RealizesSourceDetector first prep M T) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSize : ∀ q p : Question 9, q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      ((T.cpaProver K N (true :: q.fixedCode (Question.frameWidth 9) ++ p.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    SourceDetectorHiding S κ L first prep M η := by
  intro q p hq hp
  let ℓ := Question.frameWidth 9
  let s (b : Bool) := if b then p.fixedCode ℓ else q.fixedCode ℓ
  have hLen (b : Bool) : (s b).length = ℓ := by
    cases b
    · exact sourceQuestion_frame_length q hq
    · exact sourceQuestion_frame_length p hp
  have hPayload (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (s b) (List.ofFn e)).length ≤ N :=
    hCap g e (s b) (hLen b)
  rw [sourceDetectorValue_eq_packet S κ L first prep M T hT,
    sourceDetectorValue_eq_packet S κ L first prep M T hT]
  exact T.encryptedPacketValue_hiding S κ L ℓ K N s hLen hPayload σ η
    (hSize q p hq hp) hSecure


private def cvqcPrivate11_packetPaddedRound {n m : ℕ} (s : RoundStep n) (e : Fin n ↪ Fin m) : RoundStep m where
  inW := s.inW.map e
  circ := Steane.embedCircuit e s.circ
  outW := s.outW.map e

private def cvqcPrivate11_packetPaddedReport {n m : ℕ} (out : List (Fin n)) (e : Fin n ↪ Fin m) :
    Qubits out.length ≃ Qubits (out.map e).length :=
  Equiv.arrowCongr (finCongr (List.length_map (as := out) e).symm) (Equiv.refl Bool)

private theorem cvqcPrivate11_packetPadded_project {n m : ℕ} (e : Fin n ↪ Fin m) (out : List (Fin n))
    (r : Qubits out.length) (ψ : QState n) :
    project (out.map e) (cvqcPrivate11_packetPaddedReport out e r) (Steane.onRegister e ψ) =
      Steane.onRegister e (project out r ψ) := by
  funext x
  have hBits : (∀ j : Fin (out.map e).length, x ((out.map e).get j) = cvqcPrivate11_packetPaddedReport out e r j) ↔
      ∀ j : Fin out.length, (x ∘ e) (out.get j) = r j := by
    let f := finCongr (List.length_map (as := out) e)
    have hg j : (out.map e).get j = e (out.get (f j)) := by
      simp [f, List.get_eq_getElem, finCongr, Fin.cast]
    have hr j : cvqcPrivate11_packetPaddedReport out e r j = r (f j) := rfl
    simp only [hg, hr]
    constructor
    · intro h j
      simpa only [Function.comp_apply, f.apply_symm_apply] using h (f.symm j)
    · intro h j
      exact h (f j)
  unfold project Steane.onRegister
  by_cases hx : Steane.outsideZero e x <;> simp only [hBits, hx, if_true, if_false, ite_self]

private def cvqcPrivate11_detectorPaddedOut {n m : ℕ} (first : RoundStep n) (e : Fin n ↪ Fin m) := (cvqcPrivate11_packetPaddedRound first e).outW

/-- The packet distinguisher for a native continuation on the original prover
register and a fresh workspace. The first report is copied to a separate
register before the detector, whose readout ignores the report. -/
def nativeEventPacketTest {n m : ℕ} (first : RoundStep n) (prep : Layered n) (e : Fin n ↪ Fin m)
    (c : Layered m) (answer : Fin m) : FixedPacketTest (m + (cvqcPrivate11_detectorPaddedOut first e).length) where
  prepare := Steane.embedCircuit (coreWire m (cvqcPrivate11_detectorPaddedOut first e).length) (Steane.embedCircuit e prep)
  first := cvqcPrivate11_packetPaddedRound (cvqcPrivate11_packetPaddedRound first e) (coreWire m (cvqcPrivate11_detectorPaddedOut first e).length)
  effect := NativeForgottenReport.runWithForgottenReport (cvqcPrivate11_detectorPaddedOut first e) c
  answer := coreWire m (cvqcPrivate11_detectorPaddedOut first e).length answer

theorem nativeEventPacketTest_realizes {n m : ℕ} {C : Type*} [Fintype C]
    (first : RoundStep n) (prep : Layered n) (e : Fin n ↪ Fin m) (c : Layered m) (answer : Fin m)
    (M : QState n →ₗ[ℂ] (C → ℂ))
    (hM : ∀ ψ : QState n, bornWeight (M ψ) =
      ∑ x : Qubits m, if x answer then ‖runLayered c (Steane.onRegister e ψ) x‖ ^ 2 else 0) :
    RealizesSourceDetector first prep M (nativeEventPacketTest first prep e c answer) := by
  intro ek ct
  let out := cvqcPrivate11_detectorPaddedOut first e
  let φ := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) (runLayered prep (zeroState n)))
  let s : Qubits out.length := fun _ => false
  have hPrep : runLayered (nativeEventPacketTest first prep e c answer).prepare (zeroState _) =
      withPacket (Steane.onRegister e (runLayered prep (zeroState n))) s := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit e prep)) (zeroState _) = _
    rw [← withPacket_zero m out.length, withPacket_embed, ← Steane.onRegister_zero e, Steane.run_onRegister]
  have hResponse : runLayered (nativeEventPacketTest first prep e c answer).first.circ
      (loadX (nativeEventPacketTest first prep e c answer).first.inW (padEnc (tup [ek, ct]))
        (withPacket (Steane.onRegister e (runLayered prep (zeroState n))) s)) =
      withPacket (Steane.onRegister e φ) s := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit e first.circ))
      (loadX ((first.inW.map e).map (coreWire m out.length)) _
        (withPacket (Steane.onRegister e (runLayered prep (zeroState n))) s)) = _
    rw [withPacket_load_core, withPacket_embed, Steane.onRegister_loadX, Steane.run_onRegister]
  have hFresh : NativeForgottenReport.freshReport out (Steane.onRegister e φ) = withPacket (Steane.onRegister e φ) s := by
    funext x
    simp only [NativeForgottenReport.freshReport, withPacket, NativeForgottenReport.dataWire,
      NativeForgottenReport.reportWire, coreWire, packetWire, Function.comp_def, funext_iff, s]
    rfl
  unfold FixedPacketTest.packetValue
  rw [hPrep, hResponse, ← hFresh]
  change (∑ x : Qubits (m + out.length), if (x ∘ NativeForgottenReport.dataWire m out.length) answer
      then ‖runLayered (NativeForgottenReport.runWithForgottenReport out c)
        (NativeForgottenReport.freshReport out (Steane.onRegister e φ)) x‖ ^ 2 else 0) = _
  rw [NativeForgottenReport.runWithForgottenReport_event out c (Steane.onRegister e φ) (fun x => x answer)]
  let f := cvqcPrivate11_packetPaddedReport first.outW e
  let mass (r : Qubits out.length) : ℝ :=
    ∑ y, if y answer then ‖runLayered c (project out r (Steane.onRegister e φ)) y‖ ^ 2 else 0
  change (∑ r, mass r) = _
  refine (Equiv.sum_comp f mass).symm.trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold mass
  change (∑ y, if y answer then ‖runLayered c
    (project (first.outW.map e) (cvqcPrivate11_packetPaddedReport first.outW e r) (Steane.onRegister e φ)) y‖ ^ 2 else 0) =
    bornWeight (M (project first.outW r φ))
  rw [cvqcPrivate11_packetPadded_project, hM]

/-- The continuations before and after insertion of the measured X, Z
or Y reflection. -/
noncomputable def dephasingPacketDetector {n : ℕ} {C : Type*} (B : RoundStep n) (anchor j : Fin 9)
    (M : (ExtendedPauli.MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (C → ℂ))
    (i : Fin 3) (insert : Bool) : QState n →ₗ[ℂ] (C → ℂ) :=
  let D := dephasingInputDetectors B anchor j M i
  if insert then D.comp (pauliBasisMatrix B (sourceDephasingAxis i) (coordinateMask j)).mulVecLin else D

/-- The dephasing bound follows from the native IND-CPA guarantee at
the sizes of the six explicit acceptance experiments. Each detector's
realization certifies its complete acceptance probability before encryption. -/
theorem sourceSignedDephasing_of_indcpa {n m : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L bits K N : ℕ) (first B : RoundStep n) (prep : Layered n)
    (decode : RSPFirstDecoder) (ε η σ ηDet : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor j : Fin 9) (M : (ExtendedPauli.MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (C → ℂ))
    (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (e : Fin n ↪ Fin m) (c : Fin 3 → Bool → Layered m) (answer : Fin 3 → Bool → Fin m)
    (hRun : ∀ i b (ψ : QState n), bornWeight (dephasingPacketDetector B anchor j M i b ψ) =
      ∑ x : Qubits m, if x (answer i b) then
        ‖runLayered (c i b) (Steane.onRegister e ψ) x‖ ^ 2 else 0)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSize : ∀ i b (q p : Question 9), q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      (((nativeEventPacketTest first prep e (c i b) (answer i b)).cpaProver K N
        (true :: q.fixedCode (Question.frameWidth 9) ++ p.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ ηDet) :
    let D := dephasingInputDetectors B anchor j M
    |sourceDetectorValue S κ L first prep (D 0) q - sourceDetectorValue S κ L first prep (D 2) q| ≤
      3 * (4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet +
        2 * Real.sqrt (10 * parityWordLoss bits ε η 1)) := by
  have hPrivacy (i : Fin 3) (b : Bool) :
      SourceDetectorHiding S κ L first prep (dephasingPacketDetector B anchor j M i b) ηDet :=
    sourceDetectorHiding_of_indcpa S κ L K N first prep _ _
      (nativeEventPacketTest_realizes first prep e (c i b) (answer i b) _ (hRun i b))
      σ ηDet hCap (hSize i b) hSecure
  exact sourceSignedDephasing_of_score S κ L bits first B prep decode ε η ηDet hε hη hChsh hScore hHide hComb
    wire hOut q hFit anchor j M hM (fun i => ⟨hPrivacy i false, hPrivacy i true⟩)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeDephasingX


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

private def cvqcPrivate12_flipTagHead (r : Qubits (headTagTail 9)) : Qubits (headTagTail 9) :=
  controlCons (!(r 0)) (Fin.tail r)

private theorem cvqcPrivate12_flipTagHead_tail (r : Qubits (headTagTail 9)) (j : Fin (headTagTail 9))
    (hj : 0 < j.val) : cvqcPrivate12_flipTagHead r j = r j := by
  refine Fin.cases (fun h => ?_) (fun _ _ => rfl) (n := 55) j hj
  exact (Nat.lt_irrefl 0 h).elim

private theorem cvqcPrivate12_coordinateX_inverse :
    (xWord (coordinateMask (0 : Fin 9)))⁻¹ = xWord (coordinateMask (0 : Fin 9)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [xWord_mul]
  apply ExtendedPauli.ext
  · rfl
  · funext i
    change (⟨xor (coordinateMask 0 i) (coordinateMask 0 i), false, false⟩ : ExtendedPauliLetter) = _
    simp
    rfl

private theorem cvqcPrivate12_headedTag_flip_X (b : Qubits 2) (r : Qubits (headTagTail 9)) :
    let a := headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) r))
    let a' := headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) (cvqcPrivate12_flipTagHead r)))
    a' = (xWord (coordinateMask (0 : Fin 9)) * a.1, a.2) := by
  dsimp only
  apply Prod.ext
  · apply ExtendedPauli.ext
    · simp [headedPauliLabels, xWord, ExtendedPauliLetter.phaseTwist]
      rfl
    · funext i
      rw [ExtendedPauli.mul_word]
      change (⟨cvqcPrivate12_flipTagHead r ⟨i.val, by change _ < 56; omega⟩,
          cvqcPrivate12_flipTagHead r ⟨9 + i.val, by change _ < 56; omega⟩,
          cvqcPrivate12_flipTagHead r ⟨9 + (9 + i.val), by change _ < 56; omega⟩⟩ : ExtendedPauliLetter) =
        ExtendedPauliLetter.product ⟨coordinateMask (0 : Fin 9) i, false, false⟩
          ⟨r ⟨i.val, by change _ < 56; omega⟩, r ⟨9 + i.val, by change _ < 56; omega⟩,
            r ⟨9 + (9 + i.val), by change _ < 56; omega⟩⟩
      simp only [ExtendedPauliLetter.product, Bool.false_xor, Bool.false_and, Bool.xor_false]
      rw [cvqcPrivate12_flipTagHead_tail r ⟨9 + i.val, by change _ < 56; omega⟩ (by change 0 < 9 + i.val; omega),
        cvqcPrivate12_flipTagHead_tail r ⟨9 + (9 + i.val), by change _ < 56; omega⟩
          (by change 0 < 9 + (9 + i.val); omega)]
      by_cases h : i = 0
      · subst i
        change (⟨!(r 0), _, _⟩ : ExtendedPauliLetter) = ⟨xor true (r 0), _, _⟩
        cases r 0 <;> rfl
      · have hi : 0 < i.val := Fin.pos_iff_ne_zero.mpr h
        rw [cvqcPrivate12_flipTagHead_tail r ⟨i.val, by change _ < 56; omega⟩ hi]
        simp [coordinateMask, h]

  · change normalTag 9 (fun i => cvqcPrivate12_flipTagHead r ⟨27+i.val, by change _ < 56; omega⟩) =
      normalTag 9 (fun i => r ⟨27+i.val, by change _ < 56; omega⟩)
    apply congrArg (normalTag 9)
    funext i
    exact cvqcPrivate12_flipTagHead_tail _ ⟨27+i.val, by change _ < 56; omega⟩ (by change 0 < 27+i.val; omega)

/-- The regular-representation X on coordinate zero is one native X on
the first X track, with either central flag value retained. -/
def firstRegularX (n : ℕ) : Layered (width (n + 1) (headTagTail 9 + 2)) :=
  underSelector (underSelector (flipSelector (width (n + 1) 55)))

@[simp] theorem firstRegularX_numInstr (n : ℕ) : numInstr (firstRegularX n) = 1 :=
  (underSelector_numInstr _).trans ((underSelector_numInstr _).trans (flipSelector_numInstr _))

private noncomputable def cvqcPrivate12_xSlices {n : ℕ} (v : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ)
    (b : Qubits 2) : QState (width (n + 1) 55 + 2) :=
  state (headTagTail 9) (fun r => phaseAnchorInput (fun a =>
    v (headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) r)), a)))

private theorem cvqcPrivate12_regularState_xSlices {n : ℕ} (v : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) :
    headedRegularState v = state 2 (cvqcPrivate12_xSlices v) := state_headPhase _ _

theorem run_firstRegularX {n : ℕ} (v : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) :
    runLayered (firstRegularX n) (headedRegularState v) =
      headedRegularState (groupDilationAction (xWord (coordinateMask (0 : Fin 9))) *ᵥ v) := by
  rw [cvqcPrivate12_regularState_xSlices, cvqcPrivate12_regularState_xSlices]
  change runLayered (underSelector (underSelector (flipSelector (width (n + 1) 55)))) (state 2 (cvqcPrivate12_xSlices v)) =
    state 2 (cvqcPrivate12_xSlices (groupDilationAction (xWord (coordinateMask (0 : Fin 9))) *ᵥ v))
  rw [run_underSelector_pair]
  apply congrArg (state 2 (n := width (n + 1) 55 + 2))
  funext b
  let pack (w : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) (d : Bool) :=
    state 55 (fun r => phaseAnchorInput (fun a =>
      w (headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) (controlCons d r))), a)))
  let g := xWord (coordinateMask (0 : Fin 9))
  change runLayered (flipSelector (width (n + 1) 55)) (retainedSelector (pack v)) =
    retainedSelector (pack (groupDilationAction g *ᵥ v))
  rw [run_flipSelector]
  apply congrArg (retainedSelector (n := width (n + 1) 55))
  funext d
  apply congrArg (state 55 (n := n + 1))
  funext r
  apply congrArg phaseAnchorInput
  funext a
  let tag := headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) (controlCons d r)))
  have hTag := cvqcPrivate12_headedTag_flip_X b (controlCons d r)
  change v (_, a) = (groupDilationAction g *ᵥ v) (tag, a)
  have hEntry : (groupDilationAction g *ᵥ v) (tag, a) = v ((g⁻¹ * tag.1, tag.2), a) := by
    classical
    simp [Matrix.mulVec, dotProduct, groupDilationAction_entry]
  rw [hEntry, show g⁻¹ = g from cvqcPrivate12_coordinateX_inverse]
  exact congrArg (fun y => v (y, a)) hTag

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeDephasingReadout


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket ExtendedPauli
open scoped Matrix

abbrev regularTagWidth (n : ℕ) := NativeFiniteChoice.width (n + 1) (headTagTail 9 + 2)

private noncomputable def cvqcPrivate13_headedRegularLinear (n : ℕ) :
    (((ExtendedPauli 9 × ExtendedPauli 9) × Qubits n) → ℂ) →ₗ[ℂ] QState (regularTagWidth n) where
  toFun := headedRegularState
  map_add' u v := by
    unfold headedRegularState
    rw [← state_add]
    apply congrArg (state (headTagTail 9 + 2))
    funext r x
    simp only [phaseAnchorInput, withPacket, Pi.add_apply]
    split <;> simp
  map_smul' c v := by
    unfold headedRegularState
    rw [← state_smul]
    apply congrArg (state (headTagTail 9 + 2))
    funext r x
    simp only [phaseAnchorInput, withPacket, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> simp

private theorem cvqcPrivate13_headedRegularState_bornWeight {n : ℕ} (v : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) :
    bornWeight (headedRegularState v) = bornWeight v := by
  rw [headedRegularState, state_bornWeight]
  simp only [phaseAnchorInput, withPacket_bornWeight]
  simp only [bornWeight]
  let f (g : ExtendedPauli 9 × ExtendedPauli 9) : ℝ := ∑ a : Qubits n, ‖v (g, a)‖ ^ 2
  calc
    _ = ∑ g, f g := Fintype.sum_equiv (headedPauliLabels 9) _ f (fun _ => rfl)
    _ = _ := (Fintype.sum_prod_type
      (fun p : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n => ‖v p‖ ^ 2)).symm

/-- The signed representation on actual output wires, with its conjugation
flag in the post-H/S/H basis. -/
noncomputable def signedNativeChart (n : ℕ) :
    (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] QState (regularTagWidth n) :=
  (nativeCircuitLinear (centralFlagBasis n 9)).comp
    ((cvqcPrivate13_headedRegularLinear n).comp (minusBasisEmbedding (n := 9) (A := Qubits n)).mulVecLin)

theorem signedNativeChart_apply {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    signedNativeChart n v =
      runLayered (centralFlagBasis n 9) (headedRegularState (minusBasisEmbedding *ᵥ v)) := by
  simp only [signedNativeChart, LinearMap.comp_apply, nativeCircuitLinear_apply, Matrix.mulVecLin_apply]
  rfl

theorem signedNativeChart_bornWeight {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (signedNativeChart n v) = bornWeight v := by
  rw [signedNativeChart_apply]
  exact (runLayered_preserves_born_weight _ _).trans
    ((cvqcPrivate13_headedRegularState_bornWeight _).trans (bornWeight_isometry _ minusBasisEmbedding_isometry _))

private theorem cvqcPrivate13_regularSigned_translate {n : ℕ} (g : ExtendedPauli 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    groupDilationAction g *ᵥ (minusBasisEmbedding *ᵥ v) = minusBasisEmbedding *ᵥ (minusSectorAction g *ᵥ v) := by
  have h := congrArg (fun M => M *ᵥ v) (minusSectorAction_intertwine (A := Qubits n) g)
  exact (Matrix.mulVec_mulVec _ _ _).trans (h.trans (Matrix.mulVec_mulVec _ _ _).symm)

theorem signedNativeChart_flag {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    runLayered (centralFlagZ n 9) (signedNativeChart n v) =
      signedNativeChart n ((sourceConjugationFlag (A := Qubits n)) *ᵥ v) := by
  have h := cvqcPrivate13_regularSigned_translate (central 9 2) v
  have hMinus : groupDilationAction (central 9 2) *ᵥ (minusBasisEmbedding *ᵥ v) = -(minusBasisEmbedding *ᵥ v) :=
    h.trans (by rw [minusSectorAction_centralTwo, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg])
  rw [signedNativeChart_apply, signedNativeChart_apply, centralFlagBasis_intertwines _ hMinus]
  apply congrArg (fun w => runLayered (centralFlagBasis n 9) (headedRegularState w))
  rw [cvqcPrivate13_regularSigned_translate, sourceConjugationFlag, Matrix.smul_mulVec, Matrix.mulVec_smul]

private theorem cvqcPrivate13_run_firstRegularX_signed {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    runLayered (firstRegularX n) (headedRegularState (minusBasisEmbedding *ᵥ v)) =
      headedRegularState (minusBasisEmbedding *ᵥ (minusSectorAction (xWord (coordinateMask (0 : Fin 9))) *ᵥ v)) := by
  rw [run_firstRegularX, cvqcPrivate13_regularSigned_translate]

/-- The physical data wires of the native GH input. All other wires can
start at zero, including the phase anchor prior to its preparation. -/
def regularTagInputWire (n : ℕ) : Fin n ↪ Fin (regularTagWidth n) :=
  (coreWire n 1).trans (bodyWire (n + 1) (headTagTail 9 + 2))

private def cvqcPrivate13_initializeTagAnchor (n : ℕ) : Layered (regularTagWidth n) :=
  Steane.embedCircuit (bodyWire (n + 1) (headTagTail 9 + 2)) [[.x (packetWire n 1 0)]]

private theorem cvqcPrivate13_oneBitX_basis :
    runLayered ([[.x 0]] : Layered 1) (basisAmplitudes (fun _ => false)) =
      basisAmplitudes (fun _ => true) := by
  funext b
  have hUpdate (t : Bool) : Function.update b 0 t = fun _ => t := by
    funext i
    fin_cases i
    exact Function.update_self _ _ _
  have hBasis (t : Bool) : (b = fun _ => t) ↔ b 0 = t := by
    rw [funext_iff, Fin.forall_fin_one]
  cases hb : b 0
  all_goals
    have hNe : (fun _ : Fin 1 => true) ≠ (fun _ => false) := by
      intro h
      exact Bool.noConfusion (congrFun h 0)
    simp [runLayered, runLayer, Instr.apply, apply1, xMat, basisAmplitudes, hUpdate, hBasis, hb, hNe]

theorem run_initializeTagAnchor {n : ℕ} (ψ : QState n) :
    runLayered (cvqcPrivate13_initializeTagAnchor n) (Steane.onRegister (regularTagInputWire n) ψ) =
      state (headTagTail 9 + 2) (blankLabels (headTagTail 9 + 2) (phaseAnchorInput ψ)) := by
  rw [regularTagInputWire, ← Steane.onRegister_comp, ← Steane.withPacket_zero_onRegister,
    cvqcPrivate13_initializeTagAnchor, Steane.run_onRegister, blankLabels_onRegister]
  apply congrArg (Steane.onRegister _)
  change runLayered (Steane.embedCircuit (packetWire n 1) [[.x 0]]) _ = _
  exact withPacket_compute [[.x 0]] _ _ cvqcPrivate13_oneBitX_basis ψ

private noncomputable def cvqcPrivate13_acceptedAmplitude {m : ℕ} (answer : Fin m) : QState m →ₗ[ℂ] QState m where
  toFun v := fun x => if x answer then v x else 0
  map_add' u v := by funext x; cases h : x answer <;> simp [h]
  map_smul' c u := by funext x; cases h : x answer <;> simp [h]

/-- An arbitrary native continuation and one measured acceptance wire
define a contraction on the signed source output. -/
noncomputable def nativeSignedDetector {n : ℕ} (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) :
    (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] QState (regularTagWidth n) :=
  ((cvqcPrivate13_acceptedAmplitude answer).comp (nativeCircuitLinear c)).comp (signedNativeChart n)

private theorem cvqcPrivate13_nativeSignedDetector_bornWeight {n : ℕ} (c : Layered (regularTagWidth n))
    (answer : Fin (regularTagWidth n)) (v : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (nativeSignedDetector c answer v) =
      ∑ x : Qubits (regularTagWidth n), if x answer then ‖runLayered c (signedNativeChart n v) x‖ ^ 2 else 0 := by
  unfold bornWeight
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [nativeSignedDetector, LinearMap.comp_apply, nativeCircuitLinear_apply]
  have h : cvqcPrivate13_acceptedAmplitude answer (runLayered c (signedNativeChart n v)) x =
      if x answer then runLayered c (signedNativeChart n v) x else 0 := rfl
  rw [h]
  cases x answer <;> simp

theorem nativeSignedDetector_contracts {n : ℕ} (c : Layered (regularTagWidth n))
    (answer : Fin (regularTagWidth n)) (v : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (nativeSignedDetector c answer v) ≤ bornWeight v := by
  rw [cvqcPrivate13_nativeSignedDetector_bornWeight]
  calc
    _ ≤ bornWeight (runLayered c (signedNativeChart n v)) := by
      apply Finset.sum_le_sum
      intro x _
      split <;> simp
    _ = _ := (runLayered_preserves_born_weight _ _).trans (signedNativeChart_bornWeight v)

private def cvqcPrivate13_insertMeasuredDephasingAxis {n : ℕ} (B : RoundStep n) (i : Fin 3) (b : Bool) :
    Layered (regularTagWidth n) :=
  if b then Steane.embedCircuit (regularTagInputWire n) (pauliBasisWord B (sourceDephasingAxis i) (coordinateMask (0 : Fin 9)))
  else []

private theorem cvqcPrivate13_run_insertMeasuredDephasingAxis {n : ℕ} (B : RoundStep n) (i : Fin 3) (b : Bool) (ψ : QState n) :
    runLayered (cvqcPrivate13_insertMeasuredDephasingAxis B i b) (Steane.onRegister (regularTagInputWire n) ψ) =
      Steane.onRegister (regularTagInputWire n)
        (if b then pauliBasisMatrix B (sourceDephasingAxis i) (coordinateMask (0 : Fin 9)) *ᵥ ψ else ψ) := by
  cases b
  · rfl
  · simp only [cvqcPrivate13_insertMeasuredDephasingAxis, if_true, Steane.run_onRegister, pauliBasisWord_run]

private def cvqcPrivate13_placedRegularX (n : ℕ) (i : Fin 3) : Layered (regularTagWidth n) :=
  if i = 1 then firstRegularX n else []

private def cvqcPrivate13_placedCentralFlagZ (n : ℕ) (i : Fin 3) : Layered (regularTagWidth n) :=
  if i = 2 then [] else centralFlagZ n 9

private def cvqcPrivate13_dephasingReadoutCore {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (i : Fin 3) :
    Layered (regularTagWidth n) :=
  cvqcPrivate13_initializeTagAnchor n ++ headedPauliDilation B anchor ++ cvqcPrivate13_placedRegularX n i ++ centralFlagBasis n 9 ++
    cvqcPrivate13_placedCentralFlagZ n i

/-- Native continuation for any of the three dephasing comparisons,
with an optional input parity reflection and an arbitrary output readout. -/
def nativeDephasingReadoutWord {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (i : Fin 3) (b : Bool)
    (c : Layered (regularTagWidth n)) : Layered (regularTagWidth n) :=
  cvqcPrivate13_insertMeasuredDephasingAxis B i b ++ cvqcPrivate13_dephasingReadoutCore B anchor i ++ c

theorem nativeDephasingReadoutWord_tag {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) :
    nativeDephasingReadoutWord B anchor 2 false c =
      Steane.embedCircuit (bodyWire (n + 1) (headTagTail 9 + 2)) [[.x (packetWire n 1 0)]] ++
        headedPauliDilation B anchor ++ centralFlagBasis n 9 ++ c := by
  simp [nativeDephasingReadoutWord,cvqcPrivate13_insertMeasuredDephasingAxis,cvqcPrivate13_dephasingReadoutCore,
    cvqcPrivate13_initializeTagAnchor,cvqcPrivate13_placedRegularX,cvqcPrivate13_placedCentralFlagZ]


private theorem cvqcPrivate13_threeWay {A : Type*} (a b c : A) (i : Fin 3) :
    (![a, b, c] : Fin 3 → A) i = if i = 1 then b else if i = 2 then c else a := by
  fin_cases i <;> rfl

private noncomputable def cvqcPrivate13_regularXMatrix (n : ℕ) : Matrix (MinusBasis 9 (Qubits n)) (MinusBasis 9 (Qubits n)) ℂ :=
  minusSectorAction (xWord (coordinateMask (0 : Fin 9)))

private noncomputable def cvqcPrivate13_dephasingReadoutState {n : ℕ} (i : Fin 3) (v : MinusBasis 9 (Qubits n) → ℂ) :
    MinusBasis 9 (Qubits n) → ℂ :=
  let z := if i = 1 then cvqcPrivate13_regularXMatrix n *ᵥ v else v
  if i = 2 then z else (sourceConjugationFlag (A := Qubits n)) *ᵥ z

private theorem cvqcPrivate13_run_dephasingReadoutCore {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (i : Fin 3) (ψ : QState n) :
    runLayered (cvqcPrivate13_dephasingReadoutCore B anchor i) (Steane.onRegister (regularTagInputWire n) ψ) =
      signedNativeChart n (cvqcPrivate13_dephasingReadoutState i (sourceSignedDilation B anchor *ᵥ ψ)) := by
  let v := sourceSignedDilation B anchor *ᵥ ψ
  have hSigned : groupDilation (compiledPauliMatrix B anchor) *ᵥ ψ = minusBasisEmbedding *ᵥ v := by
    have h := minusSectorDilation_embed (compiledPauliMatrix B anchor) (compiledPauliMatrix_sign B anchor)
    exact (congrArg (fun M => M *ᵥ ψ) h.symm).trans (Matrix.mulVec_mulVec _ _ _).symm
  let z := if i = 1 then cvqcPrivate13_regularXMatrix n *ᵥ v else v
  have hX : runLayered (cvqcPrivate13_placedRegularX n i) (headedRegularState (minusBasisEmbedding *ᵥ v)) =
      headedRegularState (minusBasisEmbedding *ᵥ z) := by
    by_cases hi : i = 1
    · simp only [cvqcPrivate13_placedRegularX, hi, if_true, z]
      exact cvqcPrivate13_run_firstRegularX_signed v
    · simp only [cvqcPrivate13_placedRegularX, hi, if_false, z]
      rfl
  have hAppend (u w : Layered (regularTagWidth n)) (x : QState (regularTagWidth n)) :
      runLayered (u ++ w) x = runLayered w (runLayered u x) := List.foldl_append
  simp only [cvqcPrivate13_dephasingReadoutCore, hAppend, run_initializeTagAnchor, run_headedPauliDilation, hSigned, hX]
  rw [← signedNativeChart_apply]
  by_cases hi : i = 2
  · simp only [cvqcPrivate13_placedCentralFlagZ, hi, if_true, cvqcPrivate13_dephasingReadoutState,
      z, v, show (2 : Fin 3) ≠ 1 from by decide, if_false]
    rfl
  · simp only [cvqcPrivate13_placedCentralFlagZ, hi, if_false, cvqcPrivate13_dephasingReadoutState]
    exact signedNativeChart_flag z
/-- With neither auxiliary reflection selected, the native extraction
prepares the full retained signed state before any output measurement. -/
theorem run_nativeDephasingReadoutWord_source {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (ψ : QState n) :
    runLayered (nativeDephasingReadoutWord B anchor 2 false c) (Steane.onRegister (regularTagInputWire n) ψ) =
      runLayered c (signedNativeChart n (sourceSignedDilation B anchor *ᵥ ψ)) := by
  have hAppend (u v : Layered (regularTagWidth n)) (φ : QState (regularTagWidth n)) :
      runLayered (u ++ v) φ = runLayered v (runLayered u φ) := List.foldl_append
  rw [nativeDephasingReadoutWord, hAppend, hAppend, cvqcPrivate13_run_insertMeasuredDephasingAxis,
    cvqcPrivate13_run_dephasingReadoutCore, cvqcPrivate13_dephasingReadoutState]
  simp only [Bool.false_eq_true, if_false, if_true, show (2 : Fin 3) ≠ 1 by decide]

/-- Exact native realizations of all six acceptance detectors in the
single-coordinate proof of HN Lemma 4.31. -/
theorem nativeDephasingReadoutWord_value {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (i : Fin 3) (b : Bool) (ψ : QState n) :
    bornWeight (dephasingPacketDetector B anchor 0 (nativeSignedDetector c answer) i b ψ) =
      ∑ x : Qubits (regularTagWidth n), if x answer then
        ‖runLayered (nativeDephasingReadoutWord B anchor i b c)
          (Steane.onRegister (regularTagInputWire n) ψ) x‖ ^ 2 else 0 := by
  let φ := if b then pauliBasisMatrix B (sourceDephasingAxis i) (coordinateMask (0 : Fin 9)) *ᵥ ψ else ψ
  let v := sourceSignedDilation B anchor *ᵥ φ
  let u := cvqcPrivate13_dephasingReadoutState i v
  have hOpt : dephasingPacketDetector B anchor 0 (nativeSignedDetector c answer) i b ψ =
      dephasingInputDetectors B anchor 0 (nativeSignedDetector c answer) i φ := by
    cases b <;> simp only [dephasingPacketDetector, φ, Bool.false_eq_true, if_false, if_true,
      LinearMap.comp_apply, Matrix.mulVecLin_apply]
  have hD : dephasingPacketDetector B anchor 0 (nativeSignedDetector c answer) i b ψ =
      nativeSignedDetector c answer u := by
    rw [hOpt]
    simp only [dephasingInputDetectors, cvqcPrivate13_threeWay, u, v, cvqcPrivate13_dephasingReadoutState]
    have hAxis : pauliAxisWord X (coordinateMask (0 : Fin 9)) = xWord (coordinateMask (0 : Fin 9)) := rfl
    by_cases h₁ : i = 1
    · simp only [h₁, show (1 : Fin 3) ≠ 2 from by decide, if_true, if_false,
        LinearMap.comp_apply, Matrix.mulVecLin_apply, cvqcPrivate13_regularXMatrix, hAxis]
    · by_cases h₂ : i = 2
      · simp only [h₂, show (2 : Fin 3) ≠ 1 from by decide, if_true, if_false,
          LinearMap.comp_apply, Matrix.mulVecLin_apply]
      · simp only [h₁, h₂, if_false, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  rw [hD, cvqcPrivate13_nativeSignedDetector_bornWeight]
  have hAppend (p w : Layered (regularTagWidth n)) (x : QState (regularTagWidth n)) :
      runLayered (p ++ w) x = runLayered w (runLayered p x) := List.foldl_append
  simp only [nativeDephasingReadoutWord, hAppend, cvqcPrivate13_run_insertMeasuredDephasingAxis, cvqcPrivate13_run_dephasingReadoutCore, u, v, φ]

/-- Its gate count is that of the output readout, the native GH isometry,
one optional prover parity reflection, and at most four additional gates. -/
theorem nativeDephasingReadoutWord_size {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (i : Fin 3) (b : Bool) :
    numInstr (nativeDephasingReadoutWord B anchor i b c) ≤
      numInstr c + numInstr (flaggedPauliDilation B anchor) + parityFactorBudget B + 4 := by
  have hAppend (p w : Layered (regularTagWidth n)) : numInstr (p ++ w) = numInstr p + numInstr w := by simp [numInstr]
  have hStart : numInstr (cvqcPrivate13_initializeTagAnchor n) = 1 := NativeRoutedLookup.embedCircuit_numInstr _ _
  have hP : numInstr (cvqcPrivate13_insertMeasuredDephasingAxis B i b) ≤ parityFactorBudget B := by
    cases b
    · exact Nat.zero_le _
    · change numInstr (Steane.embedCircuit (regularTagInputWire n)
        (pauliBasisWord B (sourceDephasingAxis i) (coordinateMask (0 : Fin 9)))) ≤ _
      rw [NativeRoutedLookup.embedCircuit_numInstr]
      exact pauliBasisWord_numInstr_le _ _ _
  have hX : numInstr (cvqcPrivate13_placedRegularX n i) ≤ 1 := by
    unfold cvqcPrivate13_placedRegularX
    split
    · exact (firstRegularX_numInstr n).le
    · exact Nat.zero_le _
  have hZ : numInstr (cvqcPrivate13_placedCentralFlagZ n i) ≤ 2 := by
    unfold cvqcPrivate13_placedCentralFlagZ
    split
    · exact Nat.zero_le _
    · exact (centralFlagZ_numInstr n 9).le
  simp only [nativeDephasingReadoutWord, cvqcPrivate13_dephasingReadoutCore, flaggedPauliDilation, hAppend, hStart]
  omega

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPreparationProjection


set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The decoded preparation readout prescribes the parity of any selected
coordinates of the literal nine-bit outcome. -/
def preparationReportedParity (a : Qubits 9) (lab : Str) : Bool :=
  dotBits (fun i => lab.getD i.val false) a

private theorem cvqcPrivate14_preparationParity_of_accepted {w : ℕ} (axes : Fin 9 → Axis) (a : Qubits 9)
    (lab raw : Str) (hOut : 9 ≤ w)
    (h : (wrapConsistency (mixedBasis X axes) true true).acceptsReport lab raw = true) :
    parityReport ((reportMask (w := w) a).map Fin.val) raw = preparationReportedParity a lab := by
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  have he : raw.take 9 = lab.take 9 := (beq_iff_eq.mp h.2).symm
  have hc (i : Fin 9) : raw.getD i.val false = lab.getD i.val false :=
    (reportPrefix_getD raw i.val 9 i.isLt).symm.trans
      ((congrArg (fun r : Str => r.getD i.val false) he).trans (reportPrefix_getD lab i.val 9 i.isLt))
  rw [reportMask_parity_eq_dot a raw hOut, preparationReportedParity, funext hc]

/-- The final mixed-basis item's matching marginal certifies the prescribed
parities of the actual encrypted preparation answer. -/
theorem preparationParity_marginal_loss {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 9 ≤ B.outW.length) (axes : Fin 9 → Axis) (a : Qubits 9) :
    let ℓ := Question.frameWidth 9
    let q := preparationQuestion 9 axes
    let ψ := runLayered prep (zeroState n)
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
    let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
      preparationReportedParity a (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
    (∑ r, bornWeight ((1 - B.responseEffect q.code (fun z => decide (read z = label r))) *ᵥ φ r)) ≤
      sourceLocalLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let C := wrapConsistency (mixedBasis X axes) true true
  let q := preparationQuestion 9 axes
  let ψ := runLayered prep (zeroState n)
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  have hLoss : bornWeight ψ - (C.questionSet ℓ decode).testScore S κ L first B ψ ≤ sourceLocalLoss bits ε η := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    let seed := sampleSourceCoins 0 (fun i => i.elim0)
    let c : SourceTestCoins := { seed with
      item := 5, pureAxis := X, mixed := axes,
      consistent := true, secondMarginal := true }
    exact ⟨c, by change (5 : Fin 6) ≠ 4; decide, rfl⟩
  have hMiss := fixedTrial_mismatch_defect_le C S κ L ℓ first B ψ decode
    (fun lab raw => decide (read raw = preparationReportedParity a lab))
    (fun lab raw h => decide_eq_true (cvqcPrivate14_preparationParity_of_accepted axes a lab raw hOut h))
  have hLen : (C.first.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length q (Nat.zero_le _)
  dsimp only [fixedFirstState] at hMiss
  rw [hLen] at hMiss
  exact hMiss.trans hLoss

/-- Every prescribed preparation parity has small projection defect on its
original encrypted branch, in the canonical extracted axes. -/
theorem preparationParity_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (axes : Fin 9 → Axis) (a : Qubits 9) :
    let ℓ := Question.frameWidth 9
    let q := preparationQuestion 9 axes
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
    let T := canonicalMixedParity (A := Qubits n) axes a
    let V := sourceSignedDilation B j
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
      preparationReportedParity a (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
    (∑ r, bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r)) ≤
      mixedRigidityLoss bits ε η + 1022 * globalSignLoss bits ε η + 2 * sourceLocalLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let q := preparationQuestion 9 axes
  let T := canonicalMixedParity (A := Qubits n) axes a
  let V := sourceSignedDilation B j
  let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    preparationReportedParity a (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  let loss := mixedRigidityLoss bits ε η + 1022 * globalSignLoss bits ε η
  let δ := sourceLocalLoss bits ε η
  have hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign q.code read - T *ₘ V) ≤ 2 * loss :=
    (sourceCanonicalParities_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q (Nat.zero_le _) j).2 axes a
  have hDisagree := preparationParity_marginal_loss S κ L bits first B prep decode ε η hChsh hScore hOut axes a
  have h := sourceMeasuredProjection_missing_le S κ L first B prep q q.code read T V (sourceSignedDilation_isometry B j)
    label (2 * loss) δ hRigid hDisagree
  exact h.trans (le_of_eq (by change 2 * loss / 2 + 2 * δ = loss + 2 * δ; ring))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNJointPreparation


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

noncomputable def preparationCoordinateEffect (A : Type*) [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) (i : Fin 9) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  controlProjection (canonicalMixedParity axes (coordinateMask i)) (preparationReportedParity (coordinateMask i) lab)

noncomputable def canonicalPreparationProjector (A : Type*) [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  projectorProduct (preparationCoordinateEffect A axes lab) (List.ofFn id)

theorem preparationCoordinateEffect_projector (A : Type*) [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) (i : Fin 9) :
    (preparationCoordinateEffect A axes lab i)ᴴ = preparationCoordinateEffect A axes lab i ∧
      preparationCoordinateEffect A axes lab i * preparationCoordinateEffect A axes lab i =
        preparationCoordinateEffect A axes lab i := by
  have h := canonicalMixedParity_coordinate_involution (A := A) axes i
  exact controlProjection_projector _ h.1 h.2 _

theorem canonicalPreparationProjector_projector (A : Type*) [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) :
    (canonicalPreparationProjector A axes lab)ᴴ = canonicalPreparationProjector A axes lab ∧
      canonicalPreparationProjector A axes lab * canonicalPreparationProjector A axes lab =
        canonicalPreparationProjector A axes lab := by
  let P := preparationCoordinateEffect A axes lab
  have hElem (i : Fin 9) := preparationCoordinateEffect_projector A axes lab i
  have hComm (i j : Fin 9) : P i * P j = P j * P i := by
    have h := canonicalMixedParity_coordinates_commute (A := A) axes i j
    exact controlProjection_commutes _ _ h.eq _ _
  exact projectorProduct_projector P (fun i => (hElem i).1) (fun i => (hElem i).2) hComm (List.ofFn id)

noncomputable def canonicalPreparationLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  9 * (mixedRigidityLoss bits ε η + 1022 * globalSignLoss bits ε η + 2 * sourceLocalLoss bits ε η)

/-- The rejection mass of the full canonical preparation projector is
bounded on the literal encrypted preparation branch, including the label
decoded from each original first report. -/
theorem canonicalPreparation_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (axes : Fin 9 → Axis) :
    let ℓ := Question.frameWidth 9
    let q := (preparationQuestion 9 axes).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let V := sourceSignedDilation B j
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
    (∑ r, bornWeight (((1 - canonicalPreparationProjector (Qubits n) axes (label r)) *ₘ V) *ᵥ φ r)) ≤
      canonicalPreparationLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  let V := sourceSignedDilation B j
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let label (r : R) := decodedLabel S κ L ℓ r q decode
  let P (r : R) := preparationCoordinateEffect (Qubits n) axes (label r)
  let loss := mixedRigidityLoss bits ε η + 1022 * globalSignLoss bits ε η + 2 * sourceLocalLoss bits ε η
  let e (r : R) (i : Fin 9) := bornWeight (((1 - P r i) *ₘ V) *ᵥ φ r)
  let u (r : R) := bornWeight (((1 - canonicalPreparationProjector (Qubits n) axes (label r)) *ₘ V) *ᵥ φ r)
  have hLocal (r : R) : u r ≤ ∑ i, e r i := by
    have hProj (i : Fin 9) := preparationCoordinateEffect_projector (Qubits n) axes (label r) i
    exact projectorProduct_fin_missing_le_rect (P r) (fun i => (hProj i).1) (fun i => (hProj i).2) id V (φ r)
  have hCoordinate (i : Fin 9) : (∑ r, e r i) ≤ loss :=
    preparationParity_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut j axes (coordinateMask i)
  change (∑ r, u r) ≤ 9 * loss
  calc
    _ ≤ ∑ r, ∑ i, e r i := Finset.sum_le_sum fun r _ => hLocal r
    _ = ∑ i, ∑ r, e r i := Finset.sum_comm
    _ ≤ ∑ _ : Fin 9, loss := Finset.sum_le_sum fun i _ => hCoordinate i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNExtractedPreparation


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private abbrev cvqcPrivate16_chartMemoryDecidableEq (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) :=
  inferInstanceAs (DecidableEq ((Fin k → ZMod 2) × A))

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) := cvqcPrivate16_chartMemoryDecidableEq k A

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartOutput k A) :=
  inferInstanceAs (DecidableEq (Qubits k × (Bool × (ChartWord k × A))))

private theorem cvqcPrivate16_controlProjection_intertwines {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (V : Matrix J I ℂ) (X : Matrix I I ℂ) (Y : Matrix J J ℂ) (h : V *ₘ X = Y *ₘ V) (b : Bool) :
    V *ₘ controlProjection X b = controlProjection Y b *ₘ V := by
  change V * ((1 / 2 : ℂ) • (1 + answerSign b • X)) = ((1 / 2 : ℂ) • (1 + answerSign b • Y)) * V
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  exact congrArg (fun z => (1 / 2 : ℂ) • (V + answerSign b • z)) h

private theorem cvqcPrivate16_projectorProduct_intertwines {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (V : Matrix J I ℂ) (X : K → Matrix I I ℂ) (Y : K → Matrix J J ℂ) (h : ∀ i, V *ₘ X i = Y i *ₘ V)
    (l : List K) :
    V *ₘ projectorProduct X l = projectorProduct Y l *ₘ V := by
  induction l with
  | nil =>
    have hl : V *ₘ (1 : Matrix I I ℂ) = V := Matrix.mul_one V
    have hr : (1 : Matrix J J ℂ) *ₘ V = V := Matrix.one_mul V
    exact hl.trans hr.symm
  | cons i l ih =>
    change V *ₘ (X i *ₘ projectorProduct X l) = (Y i *ₘ projectorProduct Y l) *ₘ V
    have hL : V *ₘ (X i *ₘ projectorProduct X l) = (V *ₘ X i) *ₘ projectorProduct X l :=
      (Matrix.mul_assoc V (X i) (projectorProduct X l)).symm
    have hC : (Y i *ₘ V) *ₘ projectorProduct X l = Y i *ₘ (V *ₘ projectorProduct X l) :=
      Matrix.mul_assoc (Y i) V (projectorProduct X l)
    have hR : Y i *ₘ (projectorProduct Y l *ₘ V) = (Y i *ₘ projectorProduct Y l) *ₘ V :=
      (Matrix.mul_assoc (Y i) (projectorProduct Y l) V).symm
    rw [hL, h i, hC, ih, hR]

private theorem cvqcPrivate16_sourceSite_projector {k : ℕ} (w : Axis) (v b : Bool) (i : Fin k) :
    sourceSite i (if b then (sourceTagState (w, v)).map star else sourceTagState (w, v)) =
      controlProjection (sourceSite i (if b then (localCanonicalAxis w).map star else localCanonicalAxis w)) v := by
  have h₀ : sourceTagState (w, v) = controlProjection (localCanonicalAxis w) v :=
    sourceTagState_formula w v
  have h₁ : (controlProjection (localCanonicalAxis w) v).map star =
      controlProjection ((localCanonicalAxis w).map star) v := by
    have hTwo : star (2 : ℂ) = 2 := by simp [← Complex.ofReal_ofNat]
    ext x y
    cases x <;> cases y <;> cases v <;>
      norm_num [controlProjection, answerSign, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, hTwo, show (starRingEnd ℂ) 2 = 2 from hTwo] <;> ring
  have he (M : Matrix Bool Bool ℂ) : sourceSite i (controlProjection M v) = controlProjection (sourceSite i M) v := by
    simp only [controlProjection, sourceSite_smul, sourceSite_add, sourceSite_one]
  rw [h₀]
  cases b
  · exact he _
  · exact congrArg (sourceSite i) h₁ |>.trans (he _)

private theorem cvqcPrivate16_sourceAxisSite_projector {k : ℕ} (A : Type*) [DecidableEq A] (w : Axis) (v : Bool) (i : Fin k) :
    controlProjection (sourceAxisSite k A i w) v =
      sourceFlaggedOperator (ChartWord k × A) (fun b =>
        sourceSite i (if b then (sourceTagState (w, v)).map star else sourceTagState (w, v))) := by
  simp only [cvqcPrivate16_sourceSite_projector, controlProjection, sourceFlaggedOperator_smul, sourceFlaggedOperator_add,
    sourceFlaggedOperator_one, sourceAxisSite]

def preparationBits (lab : Str) : Qubits 9 := fun i => lab.getD i.val false

private theorem cvqcPrivate16_preparationReportedParity_coordinate (i : Fin 9) (lab : Str) :
    preparationReportedParity (coordinateMask i) lab = preparationBits lab i := by
  change dotBits (preparationBits lab) (coordinateMask i) = preparationBits lab i
  have h : dotBits (preparationBits lab) (coordinateMask i) = dotBits (coordinateMask i) (preparationBits lab) := by
    unfold dotBits
    exact Finset.sum_congr rfl fun j _ => Bool.and_comm _ _
  exact h.trans (dotBits_coordinate_left _ i)

/-- The abstract preparation projector becomes the paper's tensor product
of nine named one-site projectors, controlled by the conjugation flag. -/
theorem sourceCanonicalChart_preparation {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (lab : Str) :
    sourceCanonicalChart 9 A *ₘ canonicalPreparationProjector A axes lab =
      sourceExtractionProjector axes (preparationBits lab) (ChartWord 9 × MinusBasis 9 A) *ₘ
        sourceCanonicalChart 9 A := by
  let V := sourceCanonicalChart 9 A
  let X := preparationCoordinateEffect A axes lab
  let Y (i : Fin 9) := sourceFlaggedOperator (ChartWord 9 × MinusBasis 9 A) (fun b =>
    sourceSite i (if b then (sourceTagState (axes i, preparationBits lab i)).map star
      else sourceTagState (axes i, preparationBits lab i)))
  have hOne (i : Fin 9) : V *ₘ X i = Y i *ₘ V := by
    unfold X preparationCoordinateEffect Y
    rw [canonicalMixedParity_coordinate, cvqcPrivate16_preparationReportedParity_coordinate, ← cvqcPrivate16_sourceAxisSite_projector]
    have h := sourceCanonicalChart_coordinate (A := A) (axes i) i
    exact cvqcPrivate16_controlProjection_intertwines V _ _ h (preparationBits lab i)
  unfold canonicalPreparationProjector
  rw [sourceExtractionProjector_eq_flaggedSites]
  exact cvqcPrivate16_projectorProduct_intertwines V X Y hOne (List.ofFn id)

noncomputable def sourcePreparationIsometry {n : ℕ} (B : RoundStep n) (anchor : Fin 9) :
    Matrix (ChartOutput 9 (MinusBasis 9 (Qubits n))) (Qubits n) ℂ :=
  sourceCanonicalChart 9 (Qubits n) *ₘ sourceSignedDilation B anchor

private theorem cvqcPrivate16_compose_isometry {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    (A : Matrix K J ℂ) (B : Matrix J I ℂ) (hA : Aᴴ *ₘ A = 1) (hB : Bᴴ *ₘ B = 1) :
    (A *ₘ B)ᴴ *ₘ (A *ₘ B) = 1 := by
  change (A * B)ᴴ * (A * B) = 1
  rw [Matrix.conjTranspose_mul]
  have h : (Bᴴ *ₘ Aᴴ) *ₘ (A *ₘ B) = Bᴴ *ₘ ((Aᴴ *ₘ A) *ₘ B) := by
    change (Bᴴ * Aᴴ) * (A * B) = Bᴴ * ((Aᴴ * A) * B)
    rw [Matrix.mul_assoc, Matrix.mul_assoc Aᴴ]
  change (Bᴴ *ₘ Aᴴ) *ₘ (A *ₘ B) = 1
  rw [h, hA]
  exact (congrArg (Bᴴ *ₘ ·) (Matrix.one_mul B)).trans hB

theorem sourcePreparationIsometry_isometry {n : ℕ} (B : RoundStep n) (anchor : Fin 9) :
    (sourcePreparationIsometry B anchor)ᴴ *ₘ sourcePreparationIsometry B anchor = 1 :=
  cvqcPrivate16_compose_isometry _ _ (sourceCanonicalChart_isometry 9 (Qubits n)) (sourceSignedDilation_isometry B anchor)

private theorem cvqcPrivate16_extraction_complement_intertwines {k : ℕ} {I M : Type*}
    [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M] (W : Fin k → Axis) (v : Qubits k)
    (E : Matrix (Qubits k × (Bool × M)) I ℂ) (X : Matrix I I ℂ)
    (h : E *ₘ X = sourceExtractionProjector W v M *ₘ E) :
    sourceExtractionComplement W v M *ₘ E = E *ₘ (1 - X) := by
  change (1 - sourceExtractionProjector W v M) * E = E * (1 - X)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  exact congrArg (E - ·) h.symm

/-- The preparation guarantee in the physical data chart. The probability
of failing the flag-controlled tensor-product projection is linear in the
test deficit on the entire ensemble of literal encrypted first reports. -/
theorem sourceExtractedPreparation_failure_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (anchor : Fin 9) (axes : Fin 9 → Axis) :
    let ℓ := Question.frameWidth 9
    let q := (preparationQuestion 9 axes).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let V := sourcePreparationIsometry B anchor
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
    (∑ r, sourceExtractionBranchFailure axes (preparationBits (label r))
      (ChartWord 9 × MinusBasis 9 (Qubits n)) (V *ᵥ φ r)) ≤ canonicalPreparationLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let E := sourceCanonicalChart 9 (Qubits n)
  let V := sourceSignedDilation B anchor
  let label (r : R) := decodedLabel S κ L ℓ r q decode
  let M := ChartWord 9 × MinusBasis 9 (Qubits n)
  let P (r : R) := sourceExtractionComplement axes (preparationBits (label r)) M
  let Q (r : R) := canonicalPreparationProjector (Qubits n) axes (label r)
  have he := sourceCanonicalChart_isometry 9 (Qubits n)
  have hOne (r : R) : sourceExtractionBranchFailure axes (preparationBits (label r)) M ((E *ₘ V) *ᵥ φ r) =
        bornWeight (((1 - Q r) *ₘ V) *ᵥ φ r) := by
    have h : sourceExtractionBranchFailure axes (preparationBits (label r)) M ((E *ₘ V) *ᵥ φ r) =
        bornWeight (P r *ᵥ ((E *ₘ V) *ᵥ φ r)) :=
      sourceExtractionBranchFailure_bornWeight axes (preparationBits (label r)) M ((E *ₘ V) *ᵥ φ r)
    rw [h, Matrix.mulVec_mulVec]
    have hEq : P r *ₘ E = E *ₘ (1 - Q r) :=
      cvqcPrivate16_extraction_complement_intertwines axes (preparationBits (label r)) E (Q r) (sourceCanonicalChart_preparation axes (label r))
    have hAssoc : P r *ₘ (E *ₘ V) = (P r *ₘ E) *ₘ V := (Matrix.mul_assoc _ _ _).symm
    have hAssoc' : (E *ₘ (1 - Q r)) *ₘ V = E *ₘ ((1 - Q r) *ₘ V) := Matrix.mul_assoc _ _ _
    change bornWeight ((P r *ₘ (E *ₘ V)) *ᵥ φ r) = bornWeight (((1 - Q r) *ₘ V) *ᵥ φ r)
    rw [hAssoc, hEq, hAssoc', ← Matrix.mulVec_mulVec, bornWeight_isometry E he]
  change (∑ r : R, sourceExtractionBranchFailure axes (preparationBits (label r)) M ((E *ₘ V) *ᵥ φ r)) ≤ _
  simp only [hOne]
  exact canonicalPreparation_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut anchor axes

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeDephasingCpa


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFiniteChoice
open scoped Matrix

/-- The literal native CPA experiment for one step of the dephasing comparison. -/
def nativeDephasingPacket {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (i : Fin 3) (insert : Bool) :=
  nativeEventPacketTest first prep (regularTagInputWire n) (nativeDephasingReadoutWord B anchor i insert c) answer


/-- Explicit adversary bound for the fixed nine-coordinate source. -/
def nativeDephasingPacketSize {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (c : Layered (regularTagWidth n)) (K N replyLen : ℕ) : ℕ :=
  2 * (regularTagWidth n + first.outW.length + NativePacket.width K N first.inW.length + replyLen) +
    2 * (K + N) + replyLen + numInstr prep + first.outW.length +
    (numInstr c + (58 + 152 ^ 58 * (6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 3) + 3) +
      parityFactorBudget B + 4) +
    ((K + 1) * (N + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW + numInstr first.circ) + 1

theorem nativeDephasingPacket_size_le {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (i : Fin 3) (insert : Bool)
    (K N : ℕ) (reply : Str) :
    ((nativeDephasingPacket first B prep anchor c answer i insert).cpaProver K N reply).size ≤
      nativeDephasingPacketSize first B prep c K N reply.length := by
  let m := regularTagWidth n
  let e := regularTagInputWire n
  let out := first.outW.map e
  let C := nativeDephasingReadoutWord B anchor i insert c
  let T := nativeDephasingPacket first B prep anchor c answer i insert
  have hIn : T.first.inW.length = first.inW.length := by
    change ((first.inW.map e).map (coreWire m out.length)).length = _
    simp
  have hOut : out.length = first.outW.length := List.length_map _
  have hWidth : T.proverSize K N reply = m + first.outW.length + NativePacket.width K N first.inW.length + reply.length := by
    change m + out.length + NativePacket.width K N T.first.inW.length + reply.length = _
    rw [hOut, hIn]
  have hPrep : numInstr T.prepare = numInstr prep :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hCirc : numInstr T.first.circ = numInstr first.circ :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hLoad : responseLoadCost T.first.inW = responseLoadCost first.inW :=
    (responseLoadCost_map _ _).trans (responseLoadCost_map _ _)
  have hEffect : numInstr T.effect ≤ first.outW.length + numInstr C := by
    change numInstr (NativeForgottenReport.runWithForgottenReport out C) ≤ _
    have hApp {p : ℕ} (a b : Layered p) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
    rw [NativeForgottenReport.runWithForgottenReport, hApp, NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add_right ((NativeForgottenReport.copyReport_gate_count out).trans_eq hOut) _
  have hWord := nativeDephasingReadoutWord_size B anchor c i insert
  have hDilation := flaggedPauliDilation_size B anchor
  change numInstr C ≤ _ at hWord
  have hResp : numInstr (responseAny T.first K N) ≤
      (K + 1) * (N + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW + numInstr first.circ :=
    (responseAny_numInstr_le T.first K N).trans_eq (by rw [hIn, hCirc, hLoad])
  have h := T.cpaProver_size_le K N reply
  rw [hWidth, hPrep] at h
  change (T.cpaProver K N reply).size ≤ _
  unfold nativeDephasingPacketSize
  omega
/-- Native instance of HN Lemma 4.31 on the checked signed regular dilation.
The continuation may use all allocated wires and fixes just the acceptance bit.
The CPA bounds are requested at the actual sizes of the six compiled programs. -/
theorem nativeSourceFlagDephasing_of_indcpa {n : ℕ}
    (S : QFHEScheme) (κ L bits K N : ℕ) (first B : RoundStep n) (prep : Layered n)
    (decode : RSPFirstDecoder) (ε η σ ηDet : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor : Fin 9) (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hBudget : (nativeDephasingPacketSize first B prep c K N (2 * Question.frameWidth 9 + 1) : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ ηDet) :
    let D := dephasingInputDetectors B anchor 0 (nativeSignedDetector c answer)
    |sourceDetectorValue S κ L first prep (D 0) q - sourceDetectorValue S κ L first prep (D 2) q| ≤
      3 * (4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet +
        2 * Real.sqrt (10 * parityWordLoss bits ε η 1)) := by
  apply sourceSignedDephasing_of_indcpa S κ L bits K N first B prep decode ε η σ ηDet hε hη hChsh hScore hHide hComb
    wire hOut q hFit anchor 0 (nativeSignedDetector c answer) (nativeSignedDetector_contracts c answer)
    (regularTagInputWire n) (fun i b => nativeDephasingReadoutWord B anchor i b c) (fun _ _ => answer)
    (nativeDephasingReadoutWord_value B anchor c answer) hCap _ hSecure
  intro i b q₀ q₁ h₀ h₁
  let reply := true :: q₀.fixedCode (Question.frameWidth 9) ++ q₁.fixedCode (Question.frameWidth 9)
  have hLen : reply.length = 2 * Question.frameWidth 9 + 1 := by
    unfold reply
    simp only [List.length_cons, List.length_append, sourceQuestion_frame_length q₀ h₀, sourceQuestion_frame_length q₁ h₁]
    omega
  have h := nativeDephasingPacket_size_le first B prep anchor c answer i b K N reply
  rw [hLen] at h
  exact (show (((nativeDephasingPacket first B prep anchor c answer i b).cpaProver K N reply).size : ℝ) ≤
    (nativeDephasingPacketSize first B prep c K N (2 * Question.frameWidth 9 + 1) : ℝ) by exact_mod_cast h).trans hBudget

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceResourcePolynomial


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped BigOperators

/-- Local registers, gate counts, and continuation budgets entering the three CPA experiments. -/
def sourceLocalSize {n : ℕ} (first second : RoundStep n) (prep : Layered n)
    (differenceGates combinationGates : ℕ) : ℕ :=
  n + first.inW.length + first.outW.length + numInstr first.circ + numInstr second.circ +
    numInstr prep + differenceGates + combinationGates

private noncomputable def cvqcPrivate18_packetWidthPolynomial : Polynomial ℕ :=
  10 * Polynomial.X + 10

private noncomputable def cvqcPrivate18_packetResponsePolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  (x + 1) * (x + 1) * (x * 1902058) +
    x * (3 + 35 * (126 * (x + 1) + 92)) + x

private theorem cvqcPrivate18_packetWidth_le {K C k m : ℕ} (hK : K ≤ m) (hC : C ≤ m) (hk : k ≤ m) :
    NativePacket.width K C k ≤ cvqcPrivate18_packetWidthPolynomial.eval m := by
  simp only [NativePacket.width, NativePacket.inputs, NativeProgramInterpreter.width,
    cvqcPrivate18_packetWidthPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  omega

private theorem cvqcPrivate18_packetResponse_le {n : ℕ} (first : RoundStep n) {K C m : ℕ}
    (hK : K ≤ m) (hC : C ≤ m) (hk : first.inW.length ≤ m) (hg : numInstr first.circ ≤ m) :
    (K + 1) * (C + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW +
      numInstr first.circ ≤ cvqcPrivate18_packetResponsePolynomial.eval m := by
  have hLoad := responseLoadCost_le first.inW
  simp only [cvqcPrivate18_packetResponsePolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  calc
    _ ≤ (K + 1) * (C + 1) * (first.inW.length * 1902058) +
      first.inW.length * (3 + 35 * (126 * (first.inW.length + 1) + 92)) + numInstr first.circ := by
      omega
    _ ≤ _ := by gcongr

private theorem cvqcPrivate18_choiceWidth_eq (n k : ℕ) : NativeFiniteChoice.width n k = n + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [NativeFiniteChoice.width, ih]; omega

/-- A common polynomial in the local size and key/ciphertext caps bounds all three experiments.
The finite coherent selector's arity is bounded by the fixed parameter `selectorCap`. -/
noncomputable def sourceHidingResourcePolynomial (selectorCap : ℕ) : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let w := cvqcPrivate18_packetWidthPolynomial
  let r := cvqcPrivate18_packetResponsePolynomial
  let q := Polynomial.C (chshChallengeWidth)
  let m := Polynomial.C (2 * Question.frameWidth 9 + 1)
  let t := Polynomial.C (2 * selectorCap)
  let s := Polynomial.C (152 ^ selectorCap)
  let chsh := 2 * (2 * x + 1 + w + q) + 4 * x + q + x + r + x + 16 * (2 * x) + 10
  let difference := 2 * (2 * x + 2 + w + m) + 4 * x + m + x + 75 * (3 * x) + 5 + r
  let combination := 2 * (2 * x + 1 + t + w + m) + 4 * x + m + x +
    (t + s * (2 * x + 3)) + r + 1
  chsh + difference + combination

theorem sourceHidingSizeBound_le_polynomial {n : ℕ} (first second : RoundStep n)
    (prep : Layered n) (key cipher : Fin 3 → ℕ) {k selectorCap differenceGates combinationGates m : ℕ}
    (hLocal : sourceLocalSize first second prep differenceGates combinationGates ≤ m)
    (hKey : ∀ i, key i ≤ m) (hCipher : ∀ i, cipher i ≤ m) (hk : k ≤ selectorCap) :
    sourceHidingSizeBound first second prep key cipher k differenceGates combinationGates ≤
      (sourceHidingResourcePolynomial selectorCap).eval m := by
  have hn : n ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hIn : first.inW.length ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hOut : first.outW.length ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hFirst : numInstr first.circ ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hSecond : numInstr second.circ ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hPrep : numInstr prep ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hDifference : differenceGates ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hCombination : combinationGates ≤ m := by unfold sourceLocalSize at hLocal; omega
  have hW (i : Fin 3) : NativePacket.width (key i) (cipher i) first.inW.length ≤ cvqcPrivate18_packetWidthPolynomial.eval m :=
    cvqcPrivate18_packetWidth_le (hKey i) (hCipher i) hIn
  have hR (i : Fin 3) := cvqcPrivate18_packetResponse_le first (hKey i) (hCipher i) hIn hFirst
  have hPow : (152 : ℕ) ^ k ≤ 152 ^ selectorCap := Nat.pow_le_pow_right (by decide) hk
  have hWidth : (chshLiftFirst first).inW.length = first.inW.length := List.length_map _
  unfold sourceHidingSizeBound
  simp only [sourceHidingResourcePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · unfold chshAdversarySizeBound chshDetectorGateBound
    simp only [chshAdversaryWidth, chshDetectorWidth, chshAuxWidth, chshPacketWidth, hWidth, List.length_map]
    have hWidth' : n + 1 + first.outW.length + NativePacket.width (key 0) (cipher 0) first.inW.length +
        chshChallengeWidth ≤ 2 * m + 1 + cvqcPrivate18_packetWidthPolynomial.eval m + chshChallengeWidth := by
      have := hW 0
      omega
    have hPub := Nat.add_le_add (hKey 0) (hCipher 0)
    have hGate := hR 0
    have hCont := Nat.add_le_add hn hSecond
    omega
  · unfold forgottenDifferencePacketSizeBound
    have hWidth' : n + first.outW.length + 2 + NativePacket.width (key 1) (cipher 1) first.inW.length ≤
        2 * m + 2 + cvqcPrivate18_packetWidthPolynomial.eval m := by
      have := hW 1
      omega
    have hPub := Nat.add_le_add (hKey 1) (hCipher 1)
    have hGate := hR 1
    omega
  · unfold forgottenCombinationPacketSizeBound
    rw [cvqcPrivate18_choiceWidth_eq]
    have hWidth' : n + first.outW.length + 1 + 2 * k +
        NativePacket.width (key 2) (cipher 2) first.inW.length ≤
        2 * m + 1 + 2 * selectorCap + cvqcPrivate18_packetWidthPolynomial.eval m := by
      have := hW 2
      omega
    have hPub := Nat.add_le_add (hKey 2) (hCipher 2)
    have hGate := hR 2
    have hSel : 152 ^ k * (first.outW.length + combinationGates + 3) ≤ 152 ^ selectorCap * (2 * m + 3) :=
      Nat.mul_le_mul hPow (by omega)
    omega


private noncomputable def cvqcPrivate18_sourceInputCapPolynomial (key cipher : Fin 3 → Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + ∑ i, (key i + cipher i)

/-- The security size bound when the key and ciphertext caps are themselves polynomial
in the generation and depth parameters. -/
noncomputable def sourceHidingCapsPolynomial (key cipher : Fin 3 → Polynomial ℕ)
    (selectorCap : ℕ) : Polynomial ℕ :=
  (sourceHidingResourcePolynomial selectorCap).comp (cvqcPrivate18_sourceInputCapPolynomial key cipher)

theorem sourceHidingSizeBound_le_caps_polynomial {n : ℕ} (first second : RoundStep n)
    (prep : Layered n) (key cipher : Fin 3 → Polynomial ℕ)
    {k selectorCap differenceGates combinationGates κ L m : ℕ}
    (hLocal : sourceLocalSize first second prep differenceGates combinationGates ≤ m)
    (hScale : κ + L ≤ m) (hk : k ≤ selectorCap) :
    sourceHidingSizeBound first second prep (fun i => (key i).eval (κ + L))
      (fun i => (cipher i).eval (κ + L)) k differenceGates combinationGates ≤
      (sourceHidingCapsPolynomial key cipher selectorCap).eval m := by
  let t := (cvqcPrivate18_sourceInputCapPolynomial key cipher).eval m
  have ht : t = m + ∑ i, ((key i).eval m + (cipher i).eval m) := by
    simp only [t, cvqcPrivate18_sourceInputCapPolynomial, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_finsetSum]
  have hBudget : m ≤ t := by rw [ht]; omega
  have hTerms (i : Fin 3) : (key i).eval m + (cipher i).eval m ≤ t := by
    rw [ht]
    have hTerm : (key i).eval m + (cipher i).eval m ≤ ∑ j, ((key j).eval m + (cipher j).eval m) :=
      Finset.single_le_sum (f := fun j => (key j).eval m + (cipher j).eval m)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hKey (i : Fin 3) : (key i).eval (κ + L) ≤ t :=
    (evalNat_monotone (key i) hScale).trans ((Nat.le_add_right _ _).trans (hTerms i))
  have hCipher (i : Fin 3) : (cipher i).eval (κ + L) ≤ t :=
    (evalNat_monotone (cipher i) hScale).trans ((Nat.le_add_left _ _).trans (hTerms i))
  simp only [sourceHidingCapsPolynomial, Polynomial.eval_comp]
  exact sourceHidingSizeBound_le_polynomial first second prep _ _ (hLocal.trans hBudget) hKey hCipher hk

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPreparationDeficit


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- An absolute constant for the nine-qubit source. The intentionally
coarse bound keeps measurement rigidity and finite sampling in one scale. -/
noncomputable def canonicalPreparationConstant : ℝ :=
  10 ^ (31 : ℕ) * ((sourceCoinCount : ℝ) + 1)

theorem canonicalPreparationLoss_le (bits : ℕ) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    canonicalPreparationLoss bits ε η ≤
      canonicalPreparationConstant * (ε + ((2 : ℝ)^bits)⁻¹ + η) := by
  let δ := sourceLocalLoss bits ε η
  let e := ε + ((2 : ℝ)^bits)⁻¹
  let c : ℝ := sourceCoinCount
  let W := (c + 1) * (e + η)
  have he : 0 ≤ e := by unfold e; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hBoth : e + η ≤ W := by
    have h := mul_nonneg hc (add_nonneg he hη)
    unfold W
    linarith only [h]
  have hηW : η ≤ W := by linarith only [hBoth, he]
  have hSqrt : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg (2 : ℝ)]
  have hSqrt' : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg (2 : ℝ)]
  have hPhase : Real.sqrt 2 * e ≤ 2 * W := by
    exact (mul_le_mul_of_nonneg_right hSqrt' he).trans (mul_le_mul_of_nonneg_left (le_trans (by linarith) hBoth) (by norm_num))
  have hFrac : η / (4 * Real.sqrt 2) ≤ η := by
    apply (div_le_iff₀ (by positivity)).2
    have h : 1 ≤ 4 * Real.sqrt 2 := by linarith only [hSqrt]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hη
  have hδ : δ ≤ 6 * W := by
    change c * (6 * e + η / (4 * Real.sqrt 2)) ≤ 6 * W
    calc
      _ ≤ c * (6 * (e + η)) := mul_le_mul_of_nonneg_left (by linarith only [hFrac, hη]) hc
      _ ≤ (c + 1) * (6 * (e + η)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by unfold W; ring
  simp only [canonicalPreparationLoss, mixedRigidityLoss, parityWordLoss, mixedBasisDecompositionLoss,
    pureRigidityLoss, globalSignLoss, firstSignLoss, adjacentSignLoss, bellEdgeSignLoss, canonicalPreparationConstant]
  change _ ≤ 10 ^ (31 : ℕ) * (c + 1) * (e + η)
  have hExp : (10 : ℝ)^31 * (c + 1) * (e + η) = (10 : ℝ)^31 * W := by unfold W; ring
  rw [hExp]
  dsimp only [δ] at hδ
  dsimp only [e] at hPhase
  nlinarith only [hδ, hηW, hPhase, hW]

/-- The full source score cap and the canonical preparation failure bound
use the same actual encrypted experiment and security error. -/
theorem sourceScore_and_preparationDeficit {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) :
    let ω := (22 + Real.sqrt 2) / 24
    let ψ := runLayered prep (zeroState n)
    let w := sampledCliffordScore S κ L (bits + 120) first B ψ decode
    w ≤ ω + η / (24 * Real.sqrt 2) + ((2 : ℝ)^bits)⁻¹ ∧
    ∀ axes : Fin 9 → Axis,
      let ℓ := Question.frameWidth 9
      let q := (preparationQuestion 9 axes).fixedCode ℓ
      let φ := compiledCHSHFirstState S κ L ℓ first q ψ
      let V := sourceSignedDilation B j
      let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
      (∑ r, bornWeight (((1 - canonicalPreparationProjector (Qubits n) axes (label r)) *ₘ V) *ᵥ φ r)) ≤
        canonicalPreparationConstant * (max (ω - w) 0 + ((2 : ℝ)^bits)⁻¹ + η) := by
  let ω := (22 + Real.sqrt 2) / 24
  let ψ := runLayered prep (zeroState n)
  let w := sampledCliffordScore S κ L (bits + 120) first B ψ decode
  let ε := max (ω - w) 0
  have hε : 0 ≤ ε := le_max_right _ _
  have hScore : ω - ε ≤ w := by
    have h := le_max_left (ω - w) (0 : ℝ)
    change ω - w ≤ ε at h
    linarith only [h]
  have hNorm : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  constructor
  · exact sampledCliffordScore_le S κ L bits first B ψ hNorm η hChsh decode
  · intro axes
    exact (canonicalPreparation_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut j axes).trans (canonicalPreparationLoss_le bits ε η hε hη)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceSubexponential


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- A single polynomial security parameter supplies the three literal source
hiding estimates and leaves room for an exponential quadratic loss factor.
The simulation bound includes the local strategy and the public depth input. -/
def SourceHidingAtPower (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (selectorCap : ℕ) (simulation loss : ℝ), 0 ≤ simulation →
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ ^ b
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)) ∧
      (∀ L, S.CorrectWithin κ L (Real.exp (simulation * (μ : ℝ)^2)) (η μ)) ∧
      ∀ {n : ℕ} (L : ℕ) (first second : RoundStep n) (prep : Layered n)
        (k differenceGates combinationGates m : ℕ),
        sourceLocalSize first second prep differenceGates combinationGates ≤ m →
        κ + L ≤ m → k ≤ selectorCap →
        (m : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
        CliffordChshHiding S κ L first second (runLayered prep (zeroState n)) (η μ) ∧
          SourceDifferenceHiding S κ L first prep differenceGates (η μ) ∧
          SourceCombinationHiding S κ L first prep k combinationGates (η μ)

theorem sourceHiding_of_powerSecurity {S : QFHEScheme} (hS : S.Efficient) {b : ℕ} {η : ℕ → ℝ}
    (hSecure : QFHEPowerSecurity S b η) :
    SourceHidingAtPower S b η := by
  obtain ⟨keyCap, cipherCap, hHiding⟩ := sourceHiding_of_indcpa hS
  intro selectorCap simulation loss hSimulation
  let p := sourceHidingCapsPolynomial keyCap cipherCap selectorCap
  let a := ((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ) * (simulation + 1)
  let budget := max simulation a
  obtain ⟨μ₀, hThreshold⟩ := hSecure budget loss
  refine ⟨max 1 μ₀, fun μ hμ => ?_⟩
  have hPos : 1 ≤ μ := (le_max_left _ _).trans hμ
  obtain ⟨hAdversary, hCorrect, hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  have hSimBudget :
      Real.exp (simulation * (μ : ℝ)^2) ≤ Real.exp (budget * (μ : ℝ)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hPolynomialBudget :
      Real.exp (a * (μ : ℝ)^2) ≤ Real.exp (budget * (μ : ℝ)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine ⟨hLoss, ?_, ?_⟩
  · intro L C hValid hDepth hSize
    exact hCorrect L C hValid hDepth (hSize.trans hSimBudget)
  · intro n L first second prep k differenceGates combinationGates m hLocal hScale hk hm
    have hResource := sourceHidingSizeBound_le_caps_polynomial first second prep keyCap cipherCap
      hLocal hScale hk
    have hPoly := (natPolynomial_eval_le_exp p hPos hSimulation hm).trans hPolynomialBudget
    exact hHiding (μ ^ b) L first second prep k differenceGates combinationGates
      (Real.exp (budget * (μ : ℝ)^2)) (η μ) ((Nat.cast_le.mpr hResource).trans hPoly) (hAdversary L)

/-- Choose one eventual security parameter for the source hiding estimates. -/
theorem sourceHiding_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧ SourceHidingAtPower S b η := by
  obtain ⟨b, η, hb, hη, hSecure⟩ := hS.powerSecurityWithLoss
  exact ⟨b, η, hb, hη, sourceHiding_of_powerSecurity hS.1 hSecure⟩

end QSampVerif.HNTest

end


