-- Prove2me | Definitions.hex_71.hex_c8.Def_CVQC_StatePreparation_dc967fda0b
-- name    : CVQC_StatePreparation_dc967fda0b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T20:37:10.83664+00:00
-- url     : https://prove2.me/theorems/71c83800-6044-5919-828e-3faf92b31131
-- title:
--   Compiled Hadamard–nonlocality trial and CHSH circuit semantics
-- statement:
--   - **HN Compiled Trial.** The first question has a self-delimiting header followed by zero padding. A common width conceals whether the verifier chose a short or a long question.
--   - **HN Clifford CHSH.** The CHSH questions use the same encodings and first-message frame as the complete Clifford test.
--   - **HN Chsh Cpa Comparison.** The acceptance of the outcome-forgotten native effect on a single public packet.
--   - **HN Chsh Detector.** Reconstruct the public packet, use the physical first response, forget its report coherently, and compute the one-bit anticommutator test.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNCompiledTrial](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCompiledTrial.lean), [Lem_QSampVerif_HNCliffordCHSH](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCliffordCHSH.lean), [Lem_QSampVerif_HNChshCpaComparison](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshCpaComparison.lean), [Lem_QSampVerif_HNChshCircuitInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshCircuitInput.lean), [Lem_QSampVerif_HNChshDetector](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshDetector.lean), [Lem_QSampVerif_HNCompiledSampling](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCompiledSampling.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCompiledTrial.lean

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
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCompiledTrial


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- The first question has a self-delimiting header followed by zero padding.
A common width conceals whether the verifier chose a short or a long question. -/
def Question.fixedCode {n : ℕ} (width : ℕ) (q : Question n) : Str :=
  let body := selfDelim q.code
  body ++ List.replicate (width - body.length) false

theorem Question.fixedCode_length {n : ℕ} (q : Question n) (width : ℕ)
    (h : 2 * q.code.length + 1 ≤ width) :
    (q.fixedCode width).length = width := by
  simp only [Question.fixedCode, List.length_append, List.length_replicate, selfDelim_length]
  omega

/-- The sampling record and score rule stay with the verifier. The compiled
messages carry the measurement questions alone. -/
def Trial.questionSet (t : Trial 9) (width : ℕ) (decode : RSPFirstDecoder := rspDefaultDecoder) : RSPQuestionSet where
  testCoins := 0
  sampleTest := fun _ => (t.first.fixedCode width, t.second.code)
  preparationQuestion := fun w => (preparationQuestion 9 w).fixedCode width
  accepts := fun _ _ a b => t.acceptsReport a b
  decodeFirst := decode

def Trial.compiledTestParty (t : Trial 9) (S : QFHEScheme) (κ width : ℕ) (sk ek : Str)
    (decode : RSPFirstDecoder := rspDefaultDecoder) :
    ClassicalParty :=
  (t.questionSet width decode).testParty S κ sk ek (t.first.fixedCode width) t.second.code

/-- For every chosen HN subtest the encrypted first question has the shared
length. Key generation and encryption therefore use the same public input sizes
as any other first question within the frame. -/
theorem Trial.compiledTestParty_first_coins (t : Trial 9) (S : QFHEScheme) (κ width : ℕ) (sk ek : Str)
    (h : 2 * t.first.code.length + 1 ≤ width) :
    (t.compiledTestParty S κ width sk ek).coins [] = S.encCoins κ width := by
  simp [Trial.compiledTestParty, RSPQuestionSet.testParty, t.first.fixedCode_length width h]

theorem Trial.compiledTestParty_second_msg (t : Trial 9) (S : QFHEScheme) (κ width : ℕ) (sk ek a b : Str)
    (coins : Qubits ((t.compiledTestParty S κ width sk ek).coins [(a, b)])) :
    (t.compiledTestParty S κ width sk ek).msg [(a, b)] coins = t.second.code := rfl

theorem Trial.compiledTestParty_score (t : Trial 9) (S : QFHEScheme) (κ width : ℕ)
    (sk ek m a m' b : Str) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    (t.compiledTestParty S κ width sk ek decode).out [(m, a), (m', b)] =
      some [t.acceptsReport (decode S sk (t.first.fixedCode width) m a) b] := rfl

theorem Trial.compiledTestParty_prepare_first_coins (t : Trial 9) (S : QFHEScheme) (κ width : ℕ)
    (sk ek : Str) (w : Fin 9 → Axis) (h : t.first = preparationQuestion 9 w) :
    (t.compiledTestParty S κ width sk ek).coins [] =
      ((t.questionSet width).preparationParty S κ sk ek w).coins [] := by
  simp [Trial.compiledTestParty, Trial.questionSet, RSPQuestionSet.testParty,
    RSPQuestionSet.preparationParty, h]

theorem Trial.compiledTestParty_prepare_first_msg (t : Trial 9) (S : QFHEScheme) (κ width : ℕ)
    (sk ek : Str) (w : Fin 9 → Axis) (h : t.first = preparationQuestion 9 w)
    (coins : Qubits ((t.compiledTestParty S κ width sk ek).coins [])) :
    (t.compiledTestParty S κ width sk ek).msg [] coins =
      ((t.questionSet width).preparationParty S κ sk ek w).msg []
        (fun i => coins (Fin.cast (t.compiledTestParty_prepare_first_coins S κ width sk ek w h).symm i)) := by
  cases t with
  | mk first second check =>
    dsimp at h
    subst first
    rfl

theorem sourceTest_first_code_length (c : SourceTestCoins) :
    ((sourceTrial c).first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
  (sourceTrial c).first.fixedCode_length _ <|
    (sourceTrial c).first.code_fits_of_jointSize (cliffordTrial_withinFrame c).1

theorem sourcePrepare_code_length (w : Fin 9 → Axis) :
    ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
  (preparationQuestion 9 w).fixedCode_length _ <|
    (preparationQuestion 9 w).code_fits_of_jointSize (by change 0 ≤ 3; decide)

/-- The ideal question distribution is the exact uniform product of the
protocol choices. Every trial averages over its fresh keys and ciphertext coins. -/
noncomputable def idealCliffordScore {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  (Fintype.card SourceTestCoins : ℝ)⁻¹ * ∑ c : SourceTestCoins,
    ((sourceTrial c).questionSet width decode).testScore S κ L first second ψ

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCliffordCHSH


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The CHSH questions use the same encodings and first-message frame as the
complete Clifford test. -/
def chshFirstQuestion (x : Bool) : Str :=
  (chsh 9 x false).first.fixedCode (Question.frameWidth 9)

def chshSecondQuestion (y : Bool) : Str := (chsh 9 false y).second.code

def reportBit (s : Str) : Bool := s.getD 0 false

private theorem cvqcPrivate2_chshQuestion_first (x y : Bool) :
    (chsh 9 x y).first.fixedCode (Question.frameWidth 9) = chshFirstQuestion x := rfl

private theorem cvqcPrivate2_chshQuestion_second (x y : Bool) :
    (chsh 9 x y).second.code = chshSecondQuestion y := rfl

private theorem cvqcPrivate2_chshQuestion_first_length (x y : Bool) :
    ((chsh 9 x y).first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
  (chsh 9 x y).first.fixedCode_length _ ((chsh 9 x y).first.code_fits_of_jointSize (by change 0 ≤ 3; decide))

private theorem cvqcPrivate2_emptyCoins_card : (Fintype.card (Qubits 0) : ℝ) = 1 := by
  simp

private theorem cvqcPrivate2_emptyCoins_sum (c : ℝ) : (∑ _ : Qubits 0, c) = c := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cvqcPrivate2_emptyCoins_card, one_mul]

noncomputable def fixedTrialBranchScore {n : ℕ} (T : Trial 9) (S : QFHEScheme)
    (κ L width inputSize : ℕ) (first second : RoundStep n) (ψ : QState n)
    (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ inputSize)⁻¹ * ∑ e : Qubits (S.encCoins κ inputSize),
      let ct := S.enc κ sk (T.first.fixedCode width) (List.ofFn e)
      ∑ α : Qubits first.outW.length,
        let φ := project first.outW α
          (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ))
        ∑ β : Qubits second.outW.length,
          if T.acceptsReport (decode S sk (T.first.fixedCode width) (tup [ek, ct]) (List.ofFn α)) (List.ofFn β) then
            bornWeight (project second.outW β
              (runLayered second.circ (loadX second.inW (padEnc T.second.code) φ)))
            else 0

/-- A selected fixed subtest's exact two-round Born experiment, before
absorbing the key and encryption coin weights into the first-response states. -/
theorem fixedTrial_score_expand {n : ℕ} (T : Trial 9) (S : QFHEScheme)
    (κ L width : ℕ) (first second : RoundStep n) (ψ : QState n)
    (decode : RSPFirstDecoder := rspDefaultDecoder) :
    (T.questionSet width decode).testScore S κ L first second ψ =
      fixedTrialBranchScore T S κ L width (T.first.fixedCode width).length first second ψ decode := by
  unfold fixedTrialBranchScore
  change ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * (∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ 0)⁻¹ * ∑ _ : Qubits 0,
      runFrom (T.compiledTestParty S κ width sk ek decode) ⟨n, [first, second]⟩ (some [true]) 0 2 [] ψ) = _
  simp only [cvqcPrivate2_emptyCoins_sum, pow_zero, inv_one, one_mul]
  simp [Trial.compiledTestParty, Trial.questionSet, RSPQuestionSet.testParty, runFrom,
    bornWeight, mul_ite, Finset.sum_const, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro α _
  change (Fintype.card (Qubits 0) : ℝ) * _ = _
  rw [cvqcPrivate2_emptyCoins_card, one_mul]

/-- Any accepted well-formed pair of outputs in the literal CHSH test satisfies
the parity criterion used by the compiled Tsirelson inequality. -/
theorem chsh_accept_implies_correct_parity (x y : Bool) (a b : Str)
    (h : (chsh 9 x y).accepts a b = true) :
    reportBit b = xor (reportBit a) (x && !y) := by
  simp only [Trial.accepts, Bool.and_eq_true] at h
  have hParity := h.2
  change ((xor (reportBit a) (reportBit b) == (x && !y)) = true) at hParity
  generalize ha : reportBit a = u at hParity ⊢
  generalize hb : reportBit b = v at hParity ⊢
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

theorem chsh_acceptReport_implies_correct_parity (x y : Bool) (a raw : Str)
    (h : (chsh 9 x y).acceptsReport a raw = true) :
    reportBit raw = xor (reportBit a) (x && !y) := by
  have hBit := chsh_accept_implies_correct_parity x y (a.take 9) (raw.take 9) h
  unfold reportBit at hBit ⊢
  rwa [reportPrefix_getD raw 0 9 (by decide), reportPrefix_getD a 0 9 (by decide)] at hBit

theorem secondReport_smulSqrt {n : ℕ} (second : RoundStep n) (m : Str)
    (ψ : QState n) (β : Qubits second.outW.length) (c : ℝ) (hc : 0 ≤ c) :
    bornWeight (project second.outW β (runLayered second.circ
      (loadX second.inW (padEnc m) (Complex.ofReal (Real.sqrt c) • ψ)))) =
      c * bornWeight (project second.outW β (runLayered second.circ
        (loadX second.inW (padEnc m) ψ))) := by
  let a := Complex.ofReal (Real.sqrt c)
  have hLoad : loadX second.inW (padEnc m) (a • ψ) = a • loadX second.inW (padEnc m) ψ := rfl
  have hProject (φ : QState n) : project second.outW β (a • φ) = a • project second.outW β φ := by
    funext i
    unfold project
    by_cases hi : ∀ j : Fin second.outW.length, i (second.outW.get j) = β j
    · simp only [if_pos hi, Pi.smul_apply]
    · simp only [if_neg hi, Pi.smul_apply, smul_zero]
  rw [hLoad, Steane.runLayered_smul, hProject]
  exact bornWeight_scaleSqrt c hc _

/-- A literal CHSH test can only lose mass when the response length checks are
added to the parity experiment with the same first and second circuits. -/
theorem compiledChshTrial_le_parity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (x y : Bool) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    ((chsh 9 x y).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ ≤
      ∑ r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length,
        selectedReportWeight second (chshSecondQuestion y)
          (fun output => decide (reportBit output =
            xor (compiledCHSHFirstBit S κ L (Question.frameWidth 9) reportBit r (chshFirstQuestion x) decode) (x && !y)))
          (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (chshFirstQuestion x) ψ r) := by
  let C := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  have hC : 0 ≤ C := by positivity
  rw [fixedTrial_score_expand (decode := decode), cvqcPrivate2_chshQuestion_first_length]
  unfold fixedTrialBranchScore
  simp only [compiledCHSHFirstState, compiledCHSHFirstBit, compiledCHSHFirstLabel, Fintype.sum_prod_type, selectedReportWeight,
    cvqcPrivate2_chshQuestion_first, cvqcPrivate2_chshQuestion_second, Finset.mul_sum,
    ← mul_assoc]
  apply Finset.sum_le_sum
  intro g _
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro α _
  apply Finset.sum_le_sum
  intro β _
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 (chshFirstQuestion x) (List.ofFn e)
  let reply := decode S keys.1 (chshFirstQuestion x) (tup [keys.2, ct]) (List.ofFn α)
  let raw := List.ofFn β
  let φ := project first.outW α (runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct])) ψ))
  let mass (v : QState n) := bornWeight (project second.outW β
    (runLayered second.circ (loadX second.inW (padEnc (chshSecondQuestion y)) v)))
  change C * (if (chsh 9 x y).acceptsReport reply raw then mass φ else 0) ≤
    if decide (reportBit raw = xor (reportBit reply) (x && !y)) then mass (Complex.ofReal (Real.sqrt C) • φ) else 0
  by_cases hAccept : (chsh 9 x y).acceptsReport reply raw = true
  · have hBit := chsh_acceptReport_implies_correct_parity x y reply raw hAccept
    simp only [hAccept, hBit, decide_true, if_true]
    exact le_of_eq (secondReport_smulSqrt second (chshSecondQuestion y) φ β C hC).symm
  · rw [if_neg hAccept, mul_zero]
    exact ite_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) le_rfl

/-- The CHSH subtest as a uniform average of the four actual compiled
transcripts. The response lengths are checked in each transcript. -/
noncomputable def compiledCliffordChshScore {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool,
    ((chsh 9 x y).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ

/-- Outcome-forgotten indistinguishability for the specific compiled CHSH
effect that compares the two fixed-width first questions. -/
def CliffordChshHiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (η : ℝ) : Prop :=
  let F := second.responseSign (chshSecondQuestion false) reportBit
  let G := second.responseSign (chshSecondQuestion true) reportBit
  let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
  let ρ (x : Bool) := ∑ r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length,
    let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (chshFirstQuestion x) ψ r
    Matrix.vecMulVec φ (star φ)
  |chshExpect E (ρ false) - chshExpect E (ρ true)| ≤ η

/-- The literal CHSH item of the source inherits the compiled Tsirelson bound
under the same outcome-forgotten anticommutator indistinguishability premise. -/
theorem compiledCliffordChshScore_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (hψ : bornWeight ψ = 1) (η : ℝ)
    (hHide : CliffordChshHiding S κ L first second ψ η) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    compiledCliffordChshScore S κ L first second ψ decode ≤
      1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  refine le_trans ?_ (compiledCHSH_keyExperiment_le S κ L (Question.frameWidth 9) first second
    chshFirstQuestion chshSecondQuestion reportBit reportBit ψ hψ η hHide decode)
  unfold compiledCliffordChshScore compiledCHSHReportWin
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    compiledChshTrial_le_parity S κ L first second ψ x y decode

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshCpaComparison


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def chshEffect {n : ℕ} (second : RoundStep n) : Matrix (Qubits n) (Qubits n) ℂ :=
  let F := second.responseSign (chshSecondQuestion false) reportBit
  let G := second.responseSign (chshSecondQuestion true) reportBit
  (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))

/-- The acceptance of the outcome-forgotten native effect on a single public packet. -/
noncomputable def chshPacketValue {n : ℕ} (first second : RoundStep n) (ψ : QState n)
    (ek ct : Str) : ℝ :=
  ∑ a : Qubits first.outW.length,
    let φ := project first.outW a (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ))
    chshExpect (chshEffect second) (Matrix.vecMulVec φ (star φ))

private theorem cvqcPrivate3_chshExpect_dyad_scaleSqrt {A : Type*} [Fintype A] (E : Matrix A A ℂ)
    (c : ℝ) (hc : 0 ≤ c) (φ : A → ℂ) :
    let ξ := Complex.ofReal (Real.sqrt c) • φ
    chshExpect E (Matrix.vecMulVec ξ (star ξ)) = c * chshExpect E (Matrix.vecMulVec φ (star φ)) := by
  dsimp only
  have hDyad : Matrix.vecMulVec (Complex.ofReal (Real.sqrt c) • φ)
      (star (Complex.ofReal (Real.sqrt c) • φ)) = c • Matrix.vecMulVec φ (star φ) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
    have hRoot : (Complex.ofReal (Real.sqrt c)) ^ 2 = Complex.ofReal c := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hc]
    rw [← hRoot]
    ring
  rw [hDyad]
  simp [chshExpect, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

noncomputable def chshExperimentValue {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (b : Bool) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹ *
      ∑ e : Qubits (S.encCoins κ (Question.frameWidth 9)),
        chshPacketValue first second ψ keys.2 (S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e))

theorem chshExperimentValue_eq_trace {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (b : Bool) :
    chshExperimentValue S κ L first second ψ b =
      chshExpect (chshEffect second)
        (∑ r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length,
          let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (chshFirstQuestion b) ψ r
          Matrix.vecMulVec φ (star φ)) := by
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  have hc : 0 ≤ c := by positivity
  rw [chshExpect_sum]
  simp only [chshExperimentValue, chshPacketValue, compiledCHSHFirstState, Fintype.sum_prod_type,
    Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  exact (cvqcPrivate3_chshExpect_dyad_scaleSqrt _ c hc _).symm

theorem cliffordChshHiding_iff {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (η : ℝ) :
    CliffordChshHiding S κ L first second ψ η ↔
      |chshExperimentValue S κ L first second ψ false - chshExperimentValue S κ L first second ψ true| ≤ η := by
  rw [chshExperimentValue_eq_trace, chshExperimentValue_eq_trace]
  rfl

theorem chshPacketValue_eq_native {n : ℕ} (first second : RoundStep n) (ψ : QState n)
    (ek ct : Str) (wire : Fin n) (hHead : second.outW.head? = some wire) :
    let φ := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ)
    chshPacketValue first second ψ ek ct =
      (∑ x : Qubits (n + 1 + (first.outW.map Fin.succ).length),
        if !(x (NativeForgottenReport.dataWire (n + 1) (first.outW.map Fin.succ).length 0)) then
          ‖runLayered (forgottenCHSHCircuit first.outW second (chshSecondQuestion false)
            (chshSecondQuestion true) wire)
            (NativeForgottenReport.freshReport (first.outW.map Fin.succ)
              (fun y => if y 0 then 0 else φ (Fin.tail y))) x‖ ^ 2 else 0) :=
  (forgottenCHSHCircuit_value first.outW second _ _ wire hHead _).symm

theorem chshFirstQuestion_length (b : Bool) : (chshFirstQuestion b).length = Question.frameWidth 9 :=
  (chsh 9 b false).first.fixedCode_length _
    ((chsh 9 b false).first.code_fits_of_jointSize (by change 0 ≤ 3; decide))

/-- The chosen-question reduction preserves both original coin choices and
the physical acceptance on every generated public packet. -/
theorem cliffordChshHiding_of_challenge {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (prepare decide : RoundStep m)
    (hPrepare : SendsChosenQuestions prepare (fun _ => chshFirstQuestion))
    (hDecide : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (b : Bool),
      let keys := S.gen κ L (List.ofFn g)
      let ct := S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)
      (∑ a : Qubits prepare.outW.length, finalResponseOne decide ct
        (project prepare.outW a (runLayered prepare.circ (loadX prepare.inW (padEnc keys.2) (zeroState m))))) =
        chshPacketValue first second ψ keys.2 ct)
    (hValid : (⟨m, [prepare, decide]⟩ : Prover).Valid) (σ η : ℝ)
    (hSize : ((⟨m, [prepare, decide]⟩ : Prover).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    CliffordChshHiding S κ L first second ψ η := by
  have hEq (b : Bool) : chosenQuestionAccept S κ L (Question.frameWidth 9) prepare decide
      (fun _ => chshFirstQuestion) b = chshExperimentValue S κ L first second ψ b := by
    unfold chosenQuestionAccept chshExperimentValue
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    let keys := S.gen κ L (List.ofFn g)
    let initial := runLayered prepare.circ (loadX prepare.inW (padEnc keys.2) (zeroState m))
    let k : ℝ := ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
    let ct (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :=
      S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)
    change (∑ a : Qubits prepare.outW.length, k * ∑ e, finalResponseOne decide (ct e)
      (project prepare.outW a initial)) = k * ∑ e, chshPacketValue first second ψ keys.2 (ct e)
    simp only [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun e _ => hDecide g e b)
  rw [cliffordChshHiding_iff, ← hEq false, ← hEq true]
  exact chosenQuestion_hiding κ L (Question.frameWidth 9) prepare decide (fun _ => chshFirstQuestion)
    hPrepare (fun _ => chshFirstQuestion_length) hValid σ η hSize hSecure

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshCircuitInput


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeForgottenReport

abbrev chshAuxWidth {n : ℕ} (out : List (Fin n)) := n + 1 + (out.map Fin.succ).length

def chshOriginalWires {n : ℕ} (out : List (Fin n)) : Fin n ↪ Fin (chshAuxWidth out) :=
  (Fin.succEmb n).trans (dataWire (n + 1) (out.map Fin.succ).length)

noncomputable def chshFreshInput {n : ℕ} (out : List (Fin n)) (ψ : QState n) : QState (chshAuxWidth out) :=
  freshReport (out.map Fin.succ) (zeroControlInput ψ)

theorem chshFreshInput_zero {n : ℕ} (out : List (Fin n)) :
    chshFreshInput out (zeroState n) = zeroState (chshAuxWidth out) := by
  funext x
  let d := n + 1
  let p := (out.map Fin.succ).length
  let xD := x ∘ dataWire d p
  have hData : xD = (fun _ => false) ↔ xD 0 = false ∧ Fin.tail xD = (fun _ => false) := by
    constructor
    · intro he
      exact ⟨congrFun he 0, congrArg Fin.tail he⟩
    · rintro ⟨h0, hTail⟩
      funext i
      exact Fin.cases (motive := fun j => xD j = false) h0 (congrFun hTail) i
  have hX : x = (fun _ => false) ↔ xD = (fun _ => false) ∧ ∀ i : Fin p, x (reportWire d p i) = false := by
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨hD, hR⟩
      funext i
      exact Fin.addCases (motive := fun j => x j = false) (congrFun hD) hR i
  change (if ∀ i : Fin p, x (reportWire d p i) = false then
    if xD 0 then 0 else if Fin.tail xD = (fun _ => false) then 1 else 0 else (0 : ℂ)) = _
  simp only [zeroState, hX, hData]
  by_cases hp : ∀ i : Fin p, x (reportWire d p i) = false <;>
    by_cases ht : Fin.tail xD = (fun _ => false) <;> cases xD 0 <;> simp [hp, ht]

private theorem cvqcPrivate4_chshFreshInput_fiber {n : ℕ} (out : List (Fin n)) (ψ : QState n)
    (x : Qubits (chshAuxWidth out)) (y : Qubits n) :
    chshFreshInput out ψ (Steane.replaceBits (chshOriginalWires out) x y) =
      if (∀ i : Fin (out.map Fin.succ).length, x (reportWire (n + 1) (out.map Fin.succ).length i) = false) ∧
          x (dataWire (n + 1) (out.map Fin.succ).length 0) = false then ψ y else 0 := by
  let out' := out.map Fin.succ
  let e := chshOriginalWires out
  let data := dataWire (n + 1) out'.length
  let report := reportWire (n + 1) out'.length
  have hData : Fin.tail (Steane.replaceBits e x y ∘ data) = y := by
    funext i
    exact Steane.replaceBits_inside e x y i
  have hControl : Steane.replaceBits e x y (data 0) = x (data 0) := by
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have he : i.succ = 0 := data.injective hi
    exact Fin.succ_ne_zero _ he
  have hReport (j : Fin out'.length) : Steane.replaceBits e x y (report j) = x (report j) := by
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val + 1 = n + 1 + j.val at he
    have hn := i.isLt
    omega
  unfold chshFreshInput freshReport zeroControlInput
  change (if ∀ i : Fin out'.length, Steane.replaceBits e x y (report i) = false then
    if Steane.replaceBits e x y (data 0) then 0 else ψ (Fin.tail (Steane.replaceBits e x y ∘ data)) else 0) = _
  simp only [hReport, hControl, hData]
  by_cases ha : ∀ i : Fin out'.length, x (report i) = false <;> cases hc : x (data 0) <;> simp [ha, out', report]

theorem embed_chshFreshInput {n : ℕ} (out : List (Fin n)) (c : Layered n) (w : List (Fin n))
    (m : Str) (ψ : QState n) :
    runLayered (Steane.embedCircuit (chshOriginalWires out) c)
      (loadX (w.map (chshOriginalWires out)) m (chshFreshInput out ψ)) =
        chshFreshInput out (runLayered c (loadX w m ψ)) := by
  funext x
  rw [Steane.runEmbedded_apply, NativeRoundSerializer.loadX_embedded]
  let out' := out.map Fin.succ
  let e := chshOriginalWires out
  let hBlank := (∀ i : Fin out'.length, x (reportWire (n + 1) out'.length i) = false) ∧
    x (dataWire (n + 1) out'.length 0) = false
  have hFiber : (fun y => chshFreshInput out ψ (Steane.replaceBits e x y)) = if hBlank then ψ else 0 := by
    funext y
    rw [cvqcPrivate4_chshFreshInput_fiber]
    split <;> rfl
  have hPoint (φ : QState n) : chshFreshInput out φ x = if hBlank then φ (x ∘ e) else 0 := by
    have h := cvqcPrivate4_chshFreshInput_fiber out φ x (x ∘ e)
    rwa [Steane.replaceBits_restrict] at h
  rw [hFiber, hPoint]
  by_cases h : hBlank
  · simp only [if_pos h, e]
  · simp only [if_neg h]
    exact congrFun (Steane.runLayered_zero c) _

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshDetector


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeForgottenReport NativePacket

def chshLiftFirst {n : ℕ} (first : RoundStep n) : RoundStep (chshAuxWidth first.outW) where
  inW := first.inW.map (chshOriginalWires first.outW)
  circ := Steane.embedCircuit (chshOriginalWires first.outW) first.circ
  outW := []

theorem chshLiftFirst_nodup {n : ℕ} (first : RoundStep n) (h : first.inW.Nodup) :
    (chshLiftFirst first).inW.Nodup := h.map (chshOriginalWires first.outW).injective

abbrev chshPacketWidth {n : ℕ} (first : RoundStep n) (keyCap cipherCap : ℕ) :=
  width keyCap cipherCap (chshLiftFirst first).inW.length

abbrev chshDetectorWidth {n : ℕ} (first : RoundStep n) (keyCap cipherCap : ℕ) :=
  chshAuxWidth first.outW + chshPacketWidth first keyCap cipherCap

def chshControl {n : ℕ} (out : List (Fin n)) : Fin (chshAuxWidth out) :=
  dataWire (n + 1) (out.map Fin.succ).length 0

private theorem cvqcPrivate5_flip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Qubits n => Function.update x i (!x i)) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

private def cvqcPrivate5_flipped {n : ℕ} (i : Fin n) : Qubits n ≃ Qubits n where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv := cvqcPrivate5_flip_involutive i
  right_inv := cvqcPrivate5_flip_involutive i

private theorem cvqcPrivate5_flip_event {n : ℕ} (i : Fin n) (φ : QState n) :
    (∑ x : Qubits n, if x i then ‖runLayered [[Instr.x i]] φ x‖ ^ 2 else 0) =
      ∑ x : Qubits n, if !(x i) then ‖φ x‖ ^ 2 else 0 := by
  have h (x : Qubits n) : runLayered [[Instr.x i]] φ x = φ (cvqcPrivate5_flipped i x) := x_apply_update i φ x
  simp only [h]
  apply Fintype.sum_equiv (cvqcPrivate5_flipped i)
  intro x
  have hi : (cvqcPrivate5_flipped i x) i = !(x i) := Function.update_self _ _ _
  simp [hi]

/-- Reconstruct the public packet, use the physical first response, forget its
report coherently, and compute the one-bit anticommutator test. -/
def chshDetector {n : ℕ} (first second : RoundStep n)
    (wire : Fin n) (keyCap cipherCap : ℕ) : Layered (chshDetectorWidth first keyCap cipherCap) :=
  let core := coreWire (chshAuxWidth first.outW) (chshPacketWidth first keyCap cipherCap)
  let W := forgottenCHSHCircuit first.outW second (chshSecondQuestion false) (chshSecondQuestion true) wire
  responseAny (chshLiftFirst first) keyCap cipherCap ++
    Steane.embedCircuit core (W ++ [[.x (chshControl first.outW)]])

def chshDetectorGateBound {n : ℕ} (first second : RoundStep n) (keyCap cipherCap : ℕ) : ℕ :=
  (keyCap + 1) * (cipherCap + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW +
    numInstr first.circ + first.outW.length + 16 * (n + numInstr second.circ) + 9

theorem chshDetector_numInstr_le {n : ℕ} (first second : RoundStep n)
    (wire : Fin n) (keyCap cipherCap : ℕ) :
    numInstr (chshDetector first second wire keyCap cipherCap) ≤
      chshDetectorGateBound first second keyCap cipherCap := by
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hw : (chshLiftFirst first).inW.length = first.inW.length := List.length_map _
  have hLift : numInstr (chshLiftFirst first).circ = numInstr first.circ :=
    NativeRoutedLookup.embedCircuit_numInstr _ _
  have hCost : responseLoadCost (chshLiftFirst first).inW = responseLoadCost first.inW :=
    responseLoadCost_map first.inW _
  have hBound : numInstr (responseAny (chshLiftFirst first) keyCap cipherCap) ≤
      (keyCap + 1) * (cipherCap + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW +
        numInstr first.circ :=
    (responseAny_numInstr_le (chshLiftFirst first) keyCap cipherCap).trans_eq (by rw [hw, hLift, hCost])
  have hCopy : numInstr (copyReport (shiftedReportWires first.outW)) ≤ first.outW.length :=
    (copyReport_gate_count (shiftedReportWires first.outW)).trans_eq (List.length_map _)
  have hW := second.nativeCHSHInterference_numInstr_le (chshSecondQuestion false) (chshSecondQuestion true) wire
  have oneGate {m : ℕ} (i : Fin m) : numInstr [[Instr.x i]] = 1 := rfl
  simp only [chshDetector, hApp, forgottenCHSHCircuit, NativeForgottenReport.runWithForgottenReport,
    NativeRoutedLookup.embedCircuit_numInstr, oneGate, chshDetectorGateBound]
  omega

set_option maxHeartbeats 700000 in
theorem chshDetector_event {n : ℕ} (first second : RoundStep n)
    (wire : Fin n) (hHead : second.outW.head? = some wire) {keyCap cipherCap : ℕ}
    (ψ : QState n) (ek ct : Str) (hKey : ek.length ≤ keyCap) (hCT : ct.length ≤ cipherCap) :
    let w := (chshLiftFirst first).inW.length
    let p := chshPacketWidth first keyCap cipherCap
    let D := chshDetector first second wire keyCap cipherCap
    let i := coreWire (chshAuxWidth first.outW) p (chshControl first.outW)
    (∑ x : Qubits (chshDetectorWidth first keyCap cipherCap), if x i then
      ‖runLayered D (withPacket (chshFreshInput first.outW ψ) (initial keyCap cipherCap w ek ct)) x‖ ^ 2 else 0) =
      chshPacketValue first second ψ ek ct := by
  let w := (chshLiftFirst first).inW.length
  let p := chshPacketWidth first keyCap cipherCap
  let d := chshAuxWidth first.outW
  let R := responseAny (chshLiftFirst first) keyCap cipherCap
  let W : Layered d := forgottenCHSHCircuit first.outW second (chshSecondQuestion false) (chshSecondQuestion true) wire
  let j := chshControl first.outW
  let gate : Layered d := [[.x j]]
  let bank := initial keyCap cipherCap w ek ct
  let bank' := Steane.replaceBits (outputWire keyCap cipherCap w) bank
    (fun i => (padEnc (tup [ek, ct])).getD i.val false)
  let input := withPacket (chshFreshInput first.outW ψ) bank
  let φ := chshFreshInput first.outW (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ))
  have hStep := responseAny_run (chshLiftFirst first) (chshFreshInput first.outW ψ) ek ct hKey hCT
  change runLayered R input = withPacket
    (runLayered (chshLiftFirst first).circ (loadX (chshLiftFirst first).inW (padEnc (tup [ek, ct]))
      (chshFreshInput first.outW ψ))) bank' at hStep
  have hRun : runLayered (chshLiftFirst first).circ (loadX (chshLiftFirst first).inW (padEnc (tup [ek, ct]))
      (chshFreshInput first.outW ψ)) = φ :=
    embed_chshFreshInput first.outW first.circ first.inW (padEnc (tup [ek, ct])) ψ
  have hDetector : runLayered (chshDetector first second wire keyCap cipherCap) input =
      withPacket (runLayered (W ++ gate) φ) bank' := by
    let E := Steane.embedCircuit (coreWire d p) (W ++ gate)
    change runLayered (R ++ E) input = _
    calc
      _ = runLayered E (runLayered R input) := List.foldl_append
      _ = runLayered E (withPacket φ bank') := congrArg (runLayered E)
        (hStep.trans (congrArg (fun v => withPacket v bank') hRun))
      _ = _ := withPacket_embed _ _ _
  let measure (ζ : QState (d + p)) : ℝ :=
    ∑ x : Qubits (d + p), if (x ∘ coreWire d p) j then ‖ζ x‖ ^ 2 else 0
  have hFlip : runLayered (W ++ gate) φ = runLayered gate (runLayered W φ) := List.foldl_append
  change measure (runLayered (chshDetector first second wire keyCap cipherCap) input) = _
  calc
    _ = measure (withPacket (runLayered (W ++ gate) φ) bank') := congrArg measure hDetector
    _ = ∑ y : Qubits d, if y j then ‖runLayered (W ++ gate) φ y‖ ^ 2 else 0 :=
      withPacket_event (runLayered (W ++ gate) φ) bank' (fun y => y j)
    _ = ∑ y : Qubits d, if !(y j) then ‖runLayered W φ y‖ ^ 2 else 0 := by
      rw [hFlip]
      exact cvqcPrivate5_flip_event j _
    _ = _ := (chshPacketValue_eq_native first second ψ ek ct wire hHead).symm

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCompiledSampling


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Decode the header of the fixed-width first question. The parser stops at
the first delimiter in a tag position. -/
def decodeFixedQuestion : Str → Str
  | true :: b :: rest => b :: decodeFixedQuestion rest
  | _ => []

private theorem cvqcPrivate6_decodeSelfDelim_append (s tail : Str) :
    decodeFixedQuestion (selfDelim s ++ tail) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change b :: decodeFixedQuestion (selfDelim s ++ tail) = b :: s
    rw [ih]

theorem decodeFixedQuestion_fixedCode {n : ℕ} (width : ℕ) (q : Question n) :
    decodeFixedQuestion (q.fixedCode width) = q.code := by
  exact cvqcPrivate6_decodeSelfDelim_append _ _

/-- The executable finite-coin test uses the exact same private test record and
compiled interactions after sampling its question. -/
noncomputable def sampledCliffordScore {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ u : Qubits k,
    ((sourceTrial (sampleSourceCoins k u)).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ

/-- The use of a bounded fair-bit sampler contributes a separate exponentially
small error to the actual compiled score, for every incoming prover state. -/
theorem sampledCliffordScore_error {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    |sampledCliffordScore S κ L k first second ψ decode -
      idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode| ≤
      (sourceCoinCount : ℝ) / 2 ^ k * bornWeight ψ := by
  classical
  let score (c : SourceTestCoins) : ℝ :=
    ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  let weight (c : SourceTestCoins) : ℝ :=
    (Fintype.card {u : Qubits k // sampleSourceCoins k u = c} : ℝ) / (2 ^ k : ℕ)
  let idealWeight : ℝ := 1 / Fintype.card SourceTestCoins
  have hBound (c : SourceTestCoins) : |score c| ≤ bornWeight ψ := by
    have h := ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore_bounds S κ L first second ψ
    rw [abs_of_nonneg h.1]
    exact h.2
  have hFibers : (∑ u : Qubits k, score (sampleSourceCoins k u)) =
      ∑ c, (Fintype.card {u : Qubits k // sampleSourceCoins k u = c} : ℝ) * score c := by
    rw [← Fintype.sum_fiberwise (sampleSourceCoins k) (fun u => score (sampleSourceCoins k u))]
    apply Finset.sum_congr rfl
    intro c _
    calc
      _ = ∑ _i : {u : Qubits k // sampleSourceCoins k u = c}, score c :=
        Finset.sum_congr rfl fun i _ => congrArg score i.property
      _ = _ := by simp [nsmul_eq_mul]
  change |((2 : ℝ) ^ k)⁻¹ * (∑ u, score (sampleSourceCoins k u)) -
    (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c, score c)| ≤ _
  rw [hFibers, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hExact (c : SourceTestCoins) :
      ((2 : ℝ) ^ k)⁻¹ * ((Fintype.card {u : Qubits k // sampleSourceCoins k u = c} : ℝ) * score c) -
      (Fintype.card SourceTestCoins : ℝ)⁻¹ * score c = (weight c - idealWeight) * score c := by
    simp only [weight, idealWeight, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, one_mul]
    ring
  simp only [hExact]
  calc
    _ ≤ ∑ c, |(weight c - idealWeight) * score c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, |weight c - idealWeight| * bornWeight ψ := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hBound c) (abs_nonneg _)
    _ = (∑ c, |weight c - idealWeight|) * bornWeight ψ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by
      have hMass : 0 ≤ bornWeight ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      apply mul_le_mul_of_nonneg_right _ hMass
      have h := sampleSourceCoins_totalVariation_le k
      change (1 / 2 : ℝ) * (∑ c, |weight c - idealWeight|) ≤ _ at h
      have hh : (2 : ℝ) * ((sourceCoinCount : ℝ) / (2 * 2 ^ k)) = (sourceCoinCount : ℝ) / 2 ^ k := by
        ring
      rw [← hh]
      linarith

/-- A fixed overhead of 120 bits suffices for the nine-qubit source alphabet.
Each additional bit halves the worst-case score error. -/
theorem sampledCliffordScore_precision_error {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    |sampledCliffordScore S κ L (bits + 120) first second ψ decode -
      idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode| ≤
      ((2 : ℝ) ^ bits)⁻¹ * bornWeight ψ := by
  refine (sampledCliffordScore_error S κ L _ first second ψ decode).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h : (sourceCoinCount : ℝ) ≤ 2 ^ 120 := by exact_mod_cast sourceCoinCount_le
  calc
    _ ≤ (2 : ℝ) ^ 120 / 2 ^ (bits + 120) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp

end QSampVerif.HNTest

end


