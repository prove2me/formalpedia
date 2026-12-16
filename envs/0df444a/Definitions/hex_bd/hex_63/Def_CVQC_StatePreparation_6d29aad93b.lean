-- Prove2me | Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
-- name    : CVQC_StatePreparation_6d29aad93b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T22:07:17.890598+00:00
-- url     : https://prove2.me/theorems/bd63bc4c-5dd2-5fcd-8dc0-6a6df2166f88
-- title:
--   Hadamard–nonlocality magic-square trials and hiding
-- statement:
--   - **HN Magic Square Trials.** All three literal comparisons on one encrypted line bound the signed word constraint in every order, with the original decrypted report weights.
--   - **HN Question Interference.** A single polynomial-size threshold suffices for switching any source test question with any other source question, for all continuations within the specified gate budget.
--   - **Honest Source Eval Round.** Public bounds and the fixed honest first-response circuit. The encrypted question remains the literal two-field packet supplied by the verifier.
--   - **HN Magic Square Hiding.** Sum a matrix defect over the actual key, ciphertext, and first raw report of a fixed source question.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNMagicSquareTrials](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMagicSquareTrials.lean), [Lem_QSampVerif_HNQuestionInterference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNQuestionInterference.lean), [Lem_QSampVerif_HonestSourceEvalRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalRound.lean), [Lem_QSampVerif_HNMagicSquareHiding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMagicSquareHiding.lean), [Lem_QSampVerif_HonestSourceEvalCorrectness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalCorrectness.lean), [Lem_QSampVerif_HNCommutationSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCommutationSoundness.lean), [Lem_QSampVerif_HNMagicSquareSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMagicSquareSoundness.lean), [Lem_QSampVerif_HonestSourceEPRInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEPRInput.lean), [Lem_QSampVerif_HNCompiledPauliWord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCompiledPauliWord.lean), [Lem_QSampVerif_HNHonestSecondRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestSecondRound.lean), [Lem_QSampVerif_HNNativeEPROverlap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeEPROverlap.lean), [Lem_QSampVerif_HNSmallParitySoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSmallParitySoundness.lean), [Lem_QSampVerif_HNHonestFirstCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestFirstCircuit.lean), [Lem_QSampVerif_HNNativeSeedEffects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeSeedEffects.lean), [Lem_QSampVerif_HNSmallLargeSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSmallLargeSoundness.lean), [Lem_QSampVerif_HNHonestFirstRun](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestFirstRun.lean), [Lem_QSampVerif_HNIdealReportMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNIdealReportMass.lean), [Lem_QSampVerif_HNSourceSwitching](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceSwitching.lean), [Lem_QSampVerif_HNIdealSourceTest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNIdealSourceTest.lean), [Lem_QSampVerif_HNLargeParitySoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNLargeParitySoundness.lean), [Lem_QSampVerif_HNNativeBasisKernel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeBasisKernel.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMagicSquareTrials.lean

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

import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_0a.hex_6d.Def_QSampVerif_CorrectWithin
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_65.hex_76.Def_CVQC_StatePreparation_51987a302f
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_71.hex_c8.Def_CVQC_StatePreparation_dc967fda0b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMagicSquareTrials


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def magicLineParity (r : Str) : Bool :=
  xor (xor (r.getD 0 false) (r.getD 1 false)) (r.getD 2 false)

noncomputable def smallAnswerMatrix {n : ℕ} (B : RoundStep n) (q : Question 9) :
    Matrix (Qubits n) (Qubits n) ℂ := B.responseSign q.code reportBit

theorem smallAnswerMatrix_isometry {n : ℕ} (B : RoundStep n) (q : Question 9) :
    (smallAnswerMatrix B q)ᴴ * smallAnswerMatrix B q = 1 := by
  unfold smallAnswerMatrix
  rw [B.responseSign_hermitian, B.responseSign_square]

def smallAnswerWord {n : ℕ} (B : RoundStep n) (q : Question 9) (h : 0 < B.outW.length) : Layered n :=
  B.nativeParityReflection q.code [⟨0, h⟩]

theorem parityReport_head {w : ℕ} (h : 0 < w) :
    parityReport (([⟨0, h⟩] : List (Fin w)).map Fin.val) = reportBit := by
  funext r
  simp [parityReport, reportBit]

theorem smallAnswerWord_run {n : ℕ} (B : RoundStep n) (q : Question 9) (h : 0 < B.outW.length) (ψ : QState n) :
    runLayered (smallAnswerWord B q h) ψ = smallAnswerMatrix B q *ᵥ ψ := by
  rw [smallAnswerWord, B.nativeParityReflection_run, smallAnswerMatrix, parityReport_head]

theorem smallAnswerWord_numInstr_le {n : ℕ} (B : RoundStep n) (q : Question 9) (h : 0 < B.outW.length) :
    numInstr (smallAnswerWord B q h) ≤ 8 * (n + numInstr B.circ) + 2 :=
  B.nativeParityReflection_numInstr_le q.code [⟨0, h⟩]

def magicConstraintWords {n : ℕ} (B : RoundStep n) (Q : Fin 3 → Question 9) (e : Equiv.Perm (Fin 3))
    (d : Bool) (i : Fin n) (h : 0 < B.outW.length) : Layered n × Layered n :=
  (smallAnswerWord B (Q (e 1)) h ++ smallAnswerWord B (Q (e 0)) h,
    smallAnswerWord B (Q (e 2)) h ++ if d then nativeNegation i else [])

theorem magicConstraintWords_run {n : ℕ} (B : RoundStep n) (Q : Fin 3 → Question 9) (e : Equiv.Perm (Fin 3))
    (d : Bool) (i : Fin n) (h : 0 < B.outW.length) (ψ : QState n) :
    let u := magicConstraintWords B Q e d i h
    runLayered u.1 ψ - runLayered u.2 ψ =
      (smallAnswerMatrix B (Q (e 0)) * smallAnswerMatrix B (Q (e 1)) -
        answerSign d • smallAnswerMatrix B (Q (e 2))) *ᵥ ψ := by
  have hApp (a b : Layered n) (φ : QState n) : runLayered (a ++ b) φ = runLayered b (runLayered a φ) :=
    List.foldl_append
  simp only [magicConstraintWords, hApp, smallAnswerWord_run, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
  cases d
  · simp [answerSign, runLayered]
  · simp [nativeNegation_run, answerSign]

theorem magicConstraintWords_numInstr_le {n : ℕ} (B : RoundStep n) (Q : Fin 3 → Question 9)
    (e : Equiv.Perm (Fin 3)) (d : Bool) (i : Fin n) (h : 0 < B.outW.length) :
    let u := magicConstraintWords B Q e d i h
    numInstr u.1 + numInstr u.2 ≤ 3 * (8 * (n + numInstr B.circ) + 2) + 6 := by
  have hApp (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have h0 := smallAnswerWord_numInstr_le B (Q (e 0)) h
  have h1 := smallAnswerWord_numInstr_le B (Q (e 1)) h
  have h2 := smallAnswerWord_numInstr_le B (Q (e 2)) h
  have hd : numInstr (if d then nativeNegation i else []) ≤ 6 := by
    cases d <;> simp [nativeNegation, numInstr]
  simp only [magicConstraintWords, hApp]
  omega

private theorem cvqcPrivate1_constant_mismatch {n : ℕ} (B : RoundStep n) (m : Str) (agrees : Bool) (ψ : QState n) :
    bornWeight ((1 - B.responseEffect m (fun _ => agrees)) *ᵥ ψ) =
      if agrees then 0 else bornWeight ψ := by
  rw [B.responseConsistency_sq]
  cases agrees
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [bornWeight_sum_project]
    exact (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)
  · simp

private theorem cvqcPrivate1_magicLineParity_perm (e : Equiv.Perm (Fin 3)) (x : Fin 3 → Bool) :
    xor (xor (x (e 0)) (x (e 1))) (x (e 2)) = xor (xor (x 0) (x 1)) (x 2) := by decide +revert

theorem magicLine_cell_mismatch_le {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (a b : Small 9) (column : Bool) (line slot : Fin 3) (decode : RSPFirstDecoder) :
    let T := magicLineTrial a b column line
    let ℓ := ((T 0).first.fixedCode width).length
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - second.responseEffect (T slot).second.code (fun v =>
        decide (reportBit v = (decodedLabel S κ L ℓ r ((T 0).first.fixedCode width) decode).getD slot.val false))) *ᵥ
        fixedFirstState (T 0) S κ L width first ψ r)) ≤
      bornWeight ψ - ((T slot).questionSet width decode).testScore S κ L first second ψ := by
  let T := magicLineTrial a b column line
  let err (q : Question 9) : ℝ :=
    let ℓ := (q.fixedCode width).length
    ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - second.responseEffect (T slot).second.code
        (fun v => decide (reportBit v = (decodedLabel S κ L ℓ r (q.fixedCode width) decode).getD slot.val false))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first (q.fixedCode width) ψ r)
  have h := fixedTrial_mismatch_defect_le (T slot) S κ L width first second ψ decode
    (fun u v => decide (reportBit v = u.getD slot.val false))
    (fun u v h => decide_eq_true (magicLineTrial_reportChecks a b column line slot u v h).1)
  change err (T slot).first ≤ _ at h
  rw [show (T slot).first = (T 0).first from magicLineTrial_first a b column line slot] at h
  exact h

/-- All three literal comparisons on one encrypted line bound the signed
word constraint in every order, with the original decrypted report weights. -/
theorem magicLine_constraint_le {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (a b : Small 9) (column : Bool) (line : Fin 3)
    (e : Equiv.Perm (Fin 3)) (decode : RSPFirstDecoder) :
    let T := magicLineTrial a b column line
    let d := column && (line == 2)
    let U (j : Fin 3) := smallAnswerMatrix second (T j).second
    let φ := fixedFirstState (T 0) S κ L width first ψ
    (∑ r, bornWeight ((U (e 0) * U (e 1) - answerSign d • U (e 2)) *ᵥ φ r)) ≤
      16 * (∑ j, (bornWeight ψ - ((T j).questionSet width decode).testScore S κ L first second ψ)) +
      4 * (bornWeight ψ - ((T 0).questionSet width decode).testScore S κ L first second ψ) := by
  let T := magicLineTrial a b column line
  let d := column && (line == 2)
  let U (j : Fin 3) := smallAnswerMatrix second (T j).second
  let ℓ := ((T 0).first.fixedCode width).length
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := fixedFirstState (T 0) S κ L width first ψ
  let lab (r : R) : Str := decodedLabel S κ L ℓ r ((T 0).first.fixedCode width) decode
  let bit (r : R) (j : Fin 3) := (lab r).getD j.val false
  let miss (j : Fin 3) (r : R) := bornWeight ((1 - second.responseEffect (T j).second.code
    (fun out => decide (reportBit out = bit r j))) *ᵥ φ r)
  let loss (j : Fin 3) := bornWeight ψ - ((T j).questionSet width decode).testScore S κ L first second ψ
  let wrong (r : R) := if magicLineParity (lab r) = d then 0 else bornWeight (φ r)
  have hMiss (j : Fin 3) : (∑ r, miss j r) ≤ loss j :=
    magicLine_cell_mismatch_le S κ L width first second ψ a b column line j decode
  have hWrong : (∑ r, wrong r) ≤ loss 0 := by
    have h := fixedTrial_mismatch_defect_le (T 0) S κ L width first second ψ decode
      (fun u _ => decide (magicLineParity u = d))
      (fun u v h => decide_eq_true (magicLineTrial_reportChecks a b column line 0 u v h).2)
    simpa only [cvqcPrivate1_constant_mismatch, decide_eq_true_eq] using h
  have hIso (j : Fin 3) : (U j)ᴴ * U j = 1 := smallAnswerMatrix_isometry _ _
  have hEigen (j : Fin 3) (r : R) : bornWeight (U j *ᵥ φ r - answerSign (bit r j) • φ r) =
      4 * miss j r := second.responseSign_bit_branch_defect _ _ _ _
  have hLocal (r : R) :
      bornWeight ((U (e 0) * U (e 1) - answerSign d • U (e 2)) *ᵥ φ r) ≤
      16 * (∑ j, miss j r) + 4 * wrong r := by
    by_cases hr : magicLineParity (lab r) = d
    · have hp : xor (xor (bit r (e 0)) (bit r (e 1))) (bit r (e 2)) = d :=
        (cvqcPrivate1_magicLineParity_perm e (bit r)).trans hr
      have h := signedConstraint_branch (U (e 0)) (U (e 1)) (U (e 2)) (hIso (e 0)) _ _ _ _ hp (φ r)
      rw [hEigen, hEigen, hEigen] at h
      have hs : (∑ j, miss j r) = miss (e 0) r + miss (e 1) r + miss (e 2) r := by
        rw [← Equiv.sum_comp e (fun j => miss j r), Fin.sum_univ_three]
      simp only [wrong, hr, if_true, mul_zero, add_zero, hs]
      linarith
    · have h := bornWeight_sub_le ((U (e 0) * U (e 1)) *ᵥ φ r) ((answerSign d • U (e 2)) *ᵥ φ r)
      rw [← Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, bornWeight_isometry _ (hIso (e 0)),
        bornWeight_isometry _ (hIso (e 1)), Matrix.smul_mulVec, bornWeight_answerSign,
        bornWeight_isometry _ (hIso (e 2))] at h
      have hNonneg : 0 ≤ ∑ j, miss j r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [wrong, hr, if_false]
      linarith
  calc
    _ ≤ ∑ r, (16 * (∑ j, miss j r) + 4 * wrong r) := Finset.sum_le_sum fun r _ => hLocal r
    _ = 16 * (∑ j, ∑ r, miss j r) + 4 * ∑ r, wrong r := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := R))]
    _ ≤ 16 * (∑ j, loss j) + 4 * loss 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hMiss j) (by norm_num))
        (mul_le_mul_of_nonneg_left hWrong (by norm_num))

theorem magicLine_native_constraint_le {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (prep : Layered n) (a b : Small 9) (column : Bool) (line : Fin 3)
    (e : Equiv.Perm (Fin 3)) (i : Fin n) (h : 0 < second.outW.length) (decode : RSPFirstDecoder) :
    let T := magicLineTrial a b column line
    let d := column && (line == 2)
    let u := magicConstraintWords second (fun j => (T j).second) e d i h
    let q := (T 0).first.fixedCode width
    let ψ := runLayered prep (zeroState n)
    encryptedDifferenceMass S κ L q.length first prep u.1 u.2 q ≤
      16 * (∑ j, (bornWeight ψ - ((T j).questionSet width decode).testScore S κ L first second ψ)) +
      4 * (bornWeight ψ - ((T 0).questionSet width decode).testScore S κ L first second ψ) := by
  simp only [framedDifferenceMass_eq, magicConstraintWords_run]
  exact magicLine_constraint_le S κ L width first second _ a b column line e decode

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNQuestionInterference


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

theorem sourceQuestion_frame_length (q : Question 9) (h : q.jointSize ≤ 3) :
    (q.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
  q.fixedCode_length _ (q.code_fits_of_jointSize h)

def SourceDifferenceHiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (gateBudget : ℕ) (η : ℝ) : Prop :=
  let ℓ := Question.frameWidth 9
  ∀ (q : Bool → Question 9), (∀ b, (q b).jointSize ≤ 3) → ∀ u v : Layered n,
    numInstr u + numInstr v ≤ gateBudget →
    |encryptedDifferenceMass S κ L ℓ first prep u v ((q false).fixedCode ℓ) -
      encryptedDifferenceMass S κ L ℓ first prep u v ((q true).fixedCode ℓ)| ≤ 4 * η

/-- A single polynomial-size threshold suffices for switching any source
test question with any other source question, for all continuations within
the specified gate budget. -/
theorem nativeSourceQuestion_hiding {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L : ℕ) (first : RoundStep n)
        (prep : Layered n) (gateBudget : ℕ) (σ η : ℝ),
        let ℓ := Question.frameWidth 9
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (forgottenDifferencePacketSizeBound first K C (2 * ℓ + 1) (numInstr prep) gateBudget : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        SourceDifferenceHiding S κ L first prep gateBudget η := by
  obtain ⟨keyCap, cipherCap, hCap⟩ := sourcePacketLengths_polynomial hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L first prep gateBudget σ η
  dsimp only [SourceDifferenceHiding]
  intro hBudget hSecure q hFit u v hWord
  let ℓ := Question.frameWidth 9
  let K := keyCap.eval (κ + L)
  let C := cipherCap.eval (κ + L)
  let m (b : Bool) := (q b).fixedCode ℓ
  have hLen (b : Bool) : (m b).length = ℓ := sourceQuestion_frame_length (q b) (hFit b)
  have hReply : (true :: m false ++ m true).length ≤ 2 * ℓ + 1 := by
    simp only [List.length_cons, List.length_append, hLen]
    omega
  have hSize := forgottenDifferencePacketTest_size_le_of_le first prep u v K C
    (true :: m false ++ m true) (2 * ℓ + 1) gateBudget hReply hWord
  have hSizeR : (((forgottenDifferencePacketTest first prep u v).cpaProver K C
      (true :: m false ++ m true)).size : ℝ) ≤
      (forgottenDifferencePacketSizeBound first K C (2 * ℓ + 1) (numInstr prep) gateBudget : ℝ) := by
    exact_mod_cast hSize
  exact encryptedDifferenceMass_hiding S κ L ℓ K C first prep u v m hLen
    (fun b g e => hCap κ L g e (m b) (hLen b)) σ η (hSizeR.trans hBudget) hSecure

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalRound


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeEvalProgram NativeRoundSerializer

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Public bounds and the fixed honest first-response circuit. The encrypted
question remains the literal two-field packet supplied by the verifier. -/
structure RoundBounds where
  pipeline : PipelineBounds
  source : COCircuit
  packetLength : ℕ
  packetFits : (header pipeline.data pipeline.gates pipeline.reports source).length + packetLength ≤ pipeline.cap
  inputFits : source.k ≤ pipeline.data

def RoundBounds.headerCode (d : RoundBounds) : Str :=
  header d.pipeline.data d.pipeline.gates d.pipeline.reports d.source

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev RoundBounds.width (d : RoundBounds) := d.pipeline.width A + d.source.k

def RoundBounds.evalBank (d : RoundBounds) : Fin (d.pipeline.width A) ↪ Fin (d.width A) :=
  Fin.castAddEmb d.source.k

/-- The reference halves are live on the persistent core after reporting
the encrypted outcome. They are the inputs of the second-response tests. -/
def RoundBounds.reference (d : RoundBounds) : Fin d.source.k ↪ Fin (d.width A) :=
  Fin.natAddEmb (d.pipeline.width A)

def RoundBounds.quantumInput (d : RoundBounds) : Fin d.source.k ↪ Fin (d.width A) :=
  (Fin.castLEEmb d.inputFits).trans ((dataWire (d.pipeline.layout A)).trans (d.evalBank A))

theorem RoundBounds.reference_off_eval (d : RoundBounds) (i : Fin d.source.k) (j : Fin (d.pipeline.width A)) :
    d.reference A i ≠ d.evalBank A j := by
  intro h
  have he := congrArg Fin.val h
  change d.pipeline.width A + i.val = j.val at he
  have hj := j.isLt
  omega

def RoundBounds.eprWires (d : RoundBounds) : NativeEPR.Wires (d.width A) d.source.k where
  input := d.quantumInput A
  reference := d.reference A
  disjoint _i j := fun h => d.reference_off_eval A j _ h.symm

def RoundBounds.compilerInputBank (d : RoundBounds) : Fin (2 * d.pipeline.cap) ↪ Fin (d.width A) :=
  (d.pipeline.inputWire A).trans (d.evalBank A)

def RoundBounds.headerWires (d : RoundBounds) : Fin (2 * d.headerCode.length) ↪ Fin (d.width A) :=
  (Fin.castLEEmb (Nat.mul_le_mul_left 2 (by
    have h := d.packetFits
    change d.headerCode.length + d.packetLength ≤ d.pipeline.cap at h
    omega))).trans (d.compilerInputBank A)

/-- The incoming message begins immediately after the hardwired public fields. -/
def RoundBounds.packetWires (d : RoundBounds) : Fin (2 * d.packetLength) ↪ Fin (d.width A) :=
  (wireOffset (2 * d.headerCode.length) (by
    have h := d.packetFits
    change d.headerCode.length + d.packetLength ≤ d.pipeline.cap at h
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ h)).trans (d.compilerInputBank A)

def RoundBounds.reportWires (d : RoundBounds) : Fin d.pipeline.reports ↪ Fin (d.width A) :=
  (reportWire (d.pipeline.layout A)).trans (d.evalBank A)

theorem RoundBounds.header_off_packet (d : RoundBounds) (i : Fin (2 * d.headerCode.length))
    (j : Fin (2 * d.packetLength)) : d.headerWires A i ≠ d.packetWires A j := by
  intro h
  have he := congrArg Fin.val ((d.compilerInputBank A).injective h)
  change i.val = 2 * d.headerCode.length + j.val at he
  have hi := i.isLt
  omega

theorem RoundBounds.report_off_reference (d : RoundBounds) (i : Fin d.pipeline.reports) (j : Fin d.source.k) :
    d.reportWires A i ≠ d.reference A j := fun h => d.reference_off_eval A j _ h.symm

private theorem cvqcPrivate3_joined_input_mask {cap pre post n : ℕ} (e : Fin cap ↪ Fin n) (hFit : pre + post ≤ cap)
    (a b : Str) (ha : a.length = pre) (hb : b.length ≤ post) (x : Fin n) :
    xor (xmask (List.ofFn ((Fin.castLEEmb (le_trans (Nat.le_add_right pre post) hFit)).trans e)) a x)
      (xmask (List.ofFn ((wireOffset pre hFit).trans e)) b x) =
    xmask (List.ofFn e) (a ++ b) x := by
  let left : Fin pre ↪ Fin cap := Fin.castLEEmb (le_trans (Nat.le_add_right pre post) hFit)
  let right : Fin post ↪ Fin cap := wireOffset pre hFit
  simp only [Padded.xmask_ofFn]
  change xor (Steane.replaceBits (left.trans e) (fun _ => false) (fun i => a.getD i.val false) x)
    (Steane.replaceBits (right.trans e) (fun _ => false) (fun i => b.getD i.val false) x) = _
  by_cases he : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := he
    rw [Steane.replaceBits_inside]
    by_cases hi : i.val < pre
    · let j : Fin pre := ⟨i.val, hi⟩
      have hj : left j = i := Fin.ext rfl
      have hr : ¬∃ q, (right.trans e) q = e i := by
        rintro ⟨q, hq⟩
        have hh := congrArg Fin.val (e.injective hq)
        change pre + q.val = i.val at hh
        omega
      rw [Steane.replaceBits_outside _ _ _ _ hr, ← hj]
      change xor (Steane.replaceBits (left.trans e) (fun _ => false) (fun j => a.getD j.val false)
        ((left.trans e) j)) false = (a ++ b).getD i.val false
      rw [Steane.replaceBits_inside, Bool.xor_false, List.getD_append _ _ _ _ (by omega)]
    · have hl : ¬∃ q, (left.trans e) q = e i := by
        rintro ⟨q, hq⟩
        have hh := congrArg Fin.val (e.injective hq)
        change q.val = i.val at hh
        have hqLt := q.isLt
        omega
      rw [Steane.replaceBits_outside _ _ _ _ hl, Bool.false_xor,
        List.getD_append_right _ _ _ _ (by omega), ha]
      by_cases hMid : i.val - pre < post
      · let j : Fin post := ⟨i.val - pre, hMid⟩
        have hj : right j = i := by
          apply Fin.ext
          change pre + (i.val - pre) = i.val
          omega
        conv_lhs => rw [← hj]
        exact Steane.replaceBits_inside _ _ _ _
      · have hr : ¬∃ q, (right.trans e) q = e i := by
          rintro ⟨q, hq⟩
          have hh := congrArg Fin.val (e.injective hq)
          change pre + q.val = i.val at hh
          have hqLt := q.isLt
          omega
        rw [Steane.replaceBits_outside _ _ _ _ hr, List.getD_eq_default _ _ (by omega)]
  · have hl : ¬∃ q, (left.trans e) q = x := fun ⟨q, hq⟩ => he ⟨left q, hq⟩
    have hr : ¬∃ q, (right.trans e) q = x := fun ⟨q, hq⟩ => he ⟨right q, hq⟩
    rw [Steane.replaceBits_outside _ _ _ _ hl, Steane.replaceBits_outside _ _ _ _ hr,
      Steane.replaceBits_outside _ _ _ _ he]
    rfl

private theorem cvqcPrivate3_padded_length (a : Str) : (padEnc a).length = 2 * a.length := by
  induction a with
  | nil => rfl
  | cons b rest ih =>
    change ([true, b] ++ padEnc rest).length = 2 * (b :: rest).length
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem loadX_joined {m cap len : ℕ} (e : Fin (2 * cap) ↪ Fin m) (header packet : Str)
    (hPacket : packet.length ≤ len) (hFit : header.length + len ≤ cap) (ψ : QState m) :
    loadX (List.ofFn ((Fin.castLEEmb (Nat.mul_le_mul_left 2 ((Nat.le_add_right header.length len).trans hFit))).trans e))
      (padEnc header)
      (loadX (List.ofFn ((wireOffset (2 * header.length) (by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 2 hFit)).trans e)) (padEnc packet) ψ) =
    loadX (List.ofFn e) (padEnc (header ++ packet)) ψ := by
  have hMask := cvqcPrivate3_joined_input_mask e (by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left 2 hFit) (padEnc header) (padEnc packet) (cvqcPrivate3_padded_length _)
    (by rw [cvqcPrivate3_padded_length]; exact Nat.mul_le_mul_left 2 hPacket)
  funext x
  unfold loadX
  congr 1
  funext j
  rw [Bool.xor_assoc, show padEnc (header ++ packet) = padEnc header ++ padEnc packet from
    List.flatMap_append ..]
  exact congrArg (xor (x j)) (hMask j)

/-- The hardwired header and the incoming packet occupy the same compiler input
as their concatenation. Wires after the packet remain at their initial value. -/
theorem RoundBounds.load_input (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (ψ : QState (d.width A)) :
    loadX (List.ofFn (d.headerWires A)) (padEnc d.headerCode)
      (loadX (List.ofFn (d.packetWires A)) (padEnc packet) ψ) =
    loadX (List.ofFn (d.compilerInputBank A)) (padEnc (d.headerCode ++ packet)) ψ :=
  loadX_joined (d.compilerInputBank A) d.headerCode packet hPacket d.packetFits ψ

private theorem cvqcPrivate3_load_zero {m : ℕ} (w : List (Fin m)) (code : Str) :
    loadX w code (zeroState m) = NativeEPR.basis (xmask w code) := by
  funext y
  have h : (fun i => xor (y i) (xmask w code i)) = (fun _ => false) ↔ y = xmask w code := by
    constructor
    · intro he
      funext i
      have hi := congrFun he i
      cases hY : y i <;> cases hM : xmask w code i <;> simp_all
    · rintro rfl
      funext i
      cases xmask w code i <;> rfl
  simp only [loadX, zeroState, NativeEPR.basis, h]

def RoundBounds.loadedBasis (d : RoundBounds) (packet : Str) : Qubits (d.width A) :=
  xmask (List.ofFn (d.compilerInputBank A)) (padEnc (d.headerCode ++ packet))

theorem RoundBounds.loadedBasis_outside (d : RoundBounds) (packet : Str) (j : Fin (d.width A))
    (hj : ¬∃ i, d.compilerInputBank A i = j) : d.loadedBasis A packet j = false := by
  rw [RoundBounds.loadedBasis, Padded.xmask_ofFn, Steane.replaceBits_outside _ _ _ _ hj]

theorem RoundBounds.loadedBasis_input (d : RoundBounds) (packet : Str) (j : Fin d.source.k) :
    d.loadedBasis A packet (d.quantumInput A j) = false := by
  apply d.loadedBasis_outside A packet
  rintro ⟨i, h⟩
  have he := congrArg Fin.val h
  change (Padded.inputWire A d.pipeline.cap d.pipeline.time i).val = d.pipeline.compilerWidth A + j.val at he
  have hi := (Padded.inputWire A d.pipeline.cap d.pipeline.time i).isLt
  change (Padded.inputWire A d.pipeline.cap d.pipeline.time i).val < d.pipeline.compilerWidth A at hi
  omega

theorem RoundBounds.loadedBasis_reference (d : RoundBounds) (packet : Str) (j : Fin d.source.k) :
    d.loadedBasis A packet (d.reference A j) = false := by
  apply d.loadedBasis_outside A packet
  rintro ⟨i, h⟩
  exact d.reference_off_eval A j _ h.symm

theorem RoundBounds.loadedBasis_eq_initial (d : RoundBounds) (packet : Str) :
    d.loadedBasis A packet ∘ ((d.pipeline.compilerWires A).localBank.trans (d.evalBank A)) =
      Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet) := by
  rw [RoundBounds.loadedBasis, Padded.xmask_ofFn]
  funext j
  let w := Padded.inputWire A d.pipeline.cap d.pipeline.time
  let bank := (d.pipeline.compilerWires A).localBank.trans (d.evalBank A)
  change Steane.replaceBits (w.trans bank) (fun _ => false)
    (paddedBank d.pipeline.cap (d.headerCode ++ packet)) (bank j) = _
  by_cases h : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := h
    exact (Steane.replaceBits_inside (w.trans bank) _ _ i).trans (Steane.replaceBits_inside w _ _ i).symm
  · have h' : ¬∃ i, (w.trans bank) i = bank j := fun ⟨i, hi⟩ => h ⟨i, bank.injective hi⟩
    change Steane.replaceBits (w.trans bank) (fun _ => false)
      (paddedBank d.pipeline.cap (d.headerCode ++ packet)) (bank j) =
      Steane.replaceBits w (fun _ => false) (paddedBank d.pipeline.cap (d.headerCode ++ packet)) j
    rw [Steane.replaceBits_outside _ _ _ _ h', Steane.replaceBits_outside _ _ _ _ h]

/-- Load the fixed public prefix in the fresh bank, prepare the EPR input and
reference, and execute the coherent Eval pipeline. -/
def RoundBounds.prepare (d : RoundBounds) : Layered (d.width A) :=
  fixedReportCircuit (List.ofFn (d.headerWires A)) (padEnc d.headerCode) ++
    NativeEPR.circuit (d.eprWires A)

def RoundBounds.firstStep (d : RoundBounds) : RoundStep (d.width A) where
  inW := List.ofFn (d.packetWires A)
  circ := singletonLayers (d.prepare A ++ Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A))
  outW := List.ofFn (d.reportWires A)

theorem RoundBounds.firstStep_valid (d : RoundBounds) :
    (d.firstStep A).inW.Nodup ∧ (d.firstStep A).outW.Nodup ∧ ∀ l ∈ (d.firstStep A).circ, LayerOk l := by
  exact ⟨List.nodup_ofFn_ofInjective (d.packetWires A).injective,
    List.nodup_ofFn_ofInjective (d.reportWires A).injective, singletonLayers_layerOk _⟩

theorem RoundBounds.firstStep_run (d : RoundBounds) (packet : Str) (ψ : QState (d.width A)) :
    runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) ψ) =
      runLayered (Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A))
        (runLayered (NativeEPR.circuit (d.eprWires A))
          (loadX (List.ofFn (d.headerWires A)) (padEnc d.headerCode)
            (loadX (List.ofFn (d.packetWires A)) (padEnc packet) ψ))) := by
  have hAppend (a b : Layered (d.width A)) (v : QState (d.width A)) :
      runLayered (a ++ b) v = runLayered b (runLayered a v) := List.foldl_append ..
  simp only [RoundBounds.firstStep, singletonLayers_run, RoundBounds.prepare, hAppend, fixedReportCircuit_run]

/-- Immediately before Eval, the physical data and reference wires have one
EPR pair per source auxiliary qubit, and the compiler input is a basis word. -/
theorem RoundBounds.run_beforeEval (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (x : Qubits (d.width A)) :
    runLayered (d.prepare A)
      (loadX (List.ofFn (d.packetWires A)) (padEnc packet) (zeroState (d.width A))) x =
      if (∀ i, x (d.quantumInput A i) = x (d.reference A i)) ∧
          (∀ j, (¬∃ i, d.quantumInput A i = j) → (¬∃ i, d.reference A i = j) → x j = d.loadedBasis A packet j)
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d.source.k else 0 := by
  classical
  have hAppend (a b : Layered (d.width A)) (v : QState (d.width A)) :
      runLayered (a ++ b) v = runLayered b (runLayered a v) := List.foldl_append ..
  rw [RoundBounds.prepare, hAppend, fixedReportCircuit_run, d.load_input A packet hPacket, cvqcPrivate3_load_zero]
  exact NativeEPR.run_on_basis (d.eprWires A) (d.loadedBasis A packet) x
    (d.loadedBasis_input A packet) (d.loadedBasis_reference A packet)

/-- The first response relays the exact variable ciphertext prefix, while its
public measured wire list always has the same size. -/
theorem RoundBounds.reportWidth (d : RoundBounds) : (d.firstStep A).outW.length = d.pipeline.reports :=
  List.length_ofFn

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMagicSquareHiding


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Sum a matrix defect over the actual key, ciphertext, and first raw
report of a fixed source question. -/
noncomputable def sourceQuestionError {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (D : Matrix (Qubits n) (Qubits n) ℂ) : ℝ :=
  let ℓ := Question.frameWidth 9
  ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length, bornWeight
    (D *ᵥ compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n)) r)

def magicSquareGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  5 * (8 * (n + numInstr B.circ) + 2) + 6

noncomputable def magicLineMatrix {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (column : Bool) (line : Fin 3) (e : Equiv.Perm (Fin 3)) : Matrix (Qubits n) (Qubits n) ℂ :=
  let u (j : Fin 3) := smallAnswerMatrix B (magicLineTrial a b column line j).second
  u (e 0) * u (e 1) - answerSign (column && (line == 2)) • u (e 2)

private def cvqcPrivate4_lineWords {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (column : Bool) (line : Fin 3) (e : Equiv.Perm (Fin 3)) (i : Fin n)
    (hOut : 0 < B.outW.length) : Layered n × Layered n :=
  magicConstraintWords B (fun j => (magicLineTrial a b column line j).second)
    e (column && (line == 2)) i hOut

private theorem cvqcPrivate4_run_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

private theorem cvqcPrivate4_lineWords_run {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (column : Bool) (line : Fin 3) (e : Equiv.Perm (Fin 3)) (i : Fin n) (hOut : 0 < B.outW.length)
    (ψ : QState n) :
    let w := cvqcPrivate4_lineWords B a b column line e i hOut
    runLayered w.1 ψ - runLayered w.2 ψ = magicLineMatrix B a b column line e *ᵥ ψ :=
  magicConstraintWords_run B _ e _ i hOut ψ

private theorem cvqcPrivate4_lineWords_numInstr_le {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (column : Bool) (line : Fin 3) (e : Equiv.Perm (Fin 3)) (i : Fin n) (hOut : 0 < B.outW.length) :
    let w := cvqcPrivate4_lineWords B a b column line e i hOut
    numInstr w.1 + numInstr w.2 ≤ 3 * (8 * (n + numInstr B.circ) + 2) + 6 :=
  magicConstraintWords_numInstr_le B _ e _ i hOut

noncomputable abbrev magicTrialLoss {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (prep : Layered n) (a b : Small 9) (column : Bool) (line slot : Fin 3) (decode : RSPFirstDecoder) : ℝ :=
  let ψ := runLayered prep (zeroState n)
  bornWeight ψ - ((magicLineTrial a b column line slot).questionSet (Question.frameWidth 9) decode).testScore
    S κ L first second ψ

/-- A literal row or column constrains its signed product on every framed
first question, using the native interference adversary. -/
theorem magicLine_error_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (a b : Small 9) (column : Bool) (line : Fin 3)
    (e : Equiv.Perm (Fin 3)) (i : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (decode : RSPFirstDecoder) (ε η : ℝ) (hLoss : ∀ j, magicTrialLoss S κ L first B prep a b column line j decode ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η) :
    sourceQuestionError S κ L first prep q (magicLineMatrix B a b column line e) ≤ 52 * ε + 4 * η := by
  let ℓ := Question.frameWidth 9
  let w := cvqcPrivate4_lineWords B a b column line e i hOut
  let eqn := (magicLineTrial a b column line 0).first
  let pair : Bool → Question 9 := fun j => if j then eqn else q
  have hFits (j : Bool) : (pair j).jointSize ≤ 3 := by
    cases j
    · exact hFit
    · exact le_of_eq (magicLineTrial_first_jointSize a b column line 0)
  have hWord : numInstr w.1 + numInstr w.2 ≤ magicSquareGateBudget B := by
    have h := cvqcPrivate4_lineWords_numInstr_le B a b column line e i hOut
    change numInstr w.1 + numInstr w.2 ≤ _ at h
    unfold magicSquareGateBudget
    omega
  have hSwitch := hHide pair hFits w.1 w.2 hWord
  have hNative := magicLine_native_constraint_le S κ L ℓ first B prep a b column line e i hOut decode
  change encryptedDifferenceMass S κ L (eqn.fixedCode ℓ).length first prep w.1 w.2 (eqn.fixedCode ℓ) ≤
    16 * (∑ j, magicTrialLoss S κ L first B prep a b column line j decode) +
    4 * magicTrialLoss S κ L first B prep a b column line 0 decode at hNative
  rw [sourceQuestion_frame_length eqn (hFits true)] at hNative
  have hTotal : (∑ j, magicTrialLoss S κ L first B prep a b column line j decode) ≤ 3 * ε := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ (α := Fin 3)) fun j _ => hLoss j)
  have hTarget : encryptedDifferenceMass S κ L ℓ first prep w.1 w.2 (q.fixedCode ℓ) =
      sourceQuestionError S κ L first prep q (magicLineMatrix B a b column line e) := by
    have h (ψ : QState n) : runLayered w.1 ψ - runLayered w.2 ψ =
        magicLineMatrix B a b column line e *ᵥ ψ := cvqcPrivate4_lineWords_run B a b column line e i hOut ψ
    simp only [framedDifferenceMass_eq, sourceQuestionError, h]
    rfl
  rw [← hTarget]
  change |encryptedDifferenceMass S κ L ℓ first prep w.1 w.2 (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep w.1 w.2 (eqn.fixedCode ℓ)| ≤ 4 * η at hSwitch
  linarith [(abs_le.mp hSwitch).2, hLoss 0]

/-- Insert the measured cell on the right of any signed row or column
constraint, using the recorded agreement from a line containing that cell. -/
theorem magicLine_error_insert_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (a b : Small 9) (column otherColumn : Bool) (line otherLine slot : Fin 3)
    (e : Equiv.Perm (Fin 3)) (i : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (decode : RSPFirstDecoder) (ε η : ℝ) (hLoss : ∀ j, magicTrialLoss S κ L first B prep a b column line j decode ≤ ε)
    (hCell : magicTrialLoss S κ L first B prep a b otherColumn otherLine slot decode ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η) :
    sourceQuestionError S κ L first prep q (magicLineMatrix B a b column line e *
      smallAnswerMatrix B (magicLineTrial a b otherColumn otherLine slot).second) ≤ 136 * ε + 20 * η := by
  let ℓ := Question.frameWidth 9
  let w := cvqcPrivate4_lineWords B a b column line e i hOut
  let t := magicLineTrial a b otherColumn otherLine
  let msg := (t slot).second
  let pair : Bool → Question 9 := fun b => if b then (t 0).first else q
  let u := smallAnswerWord B msg hOut
  let expected (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    (decodedLabel S κ L ℓ r ((t 0).first.fixedCode ℓ) decode).getD slot.val false
  have hFits (j : Bool) : (pair j).jointSize ≤ 3 := by
    cases j
    · exact hFit
    · exact le_of_eq (magicLineTrial_first_jointSize a b otherColumn otherLine 0)
  have hWord := cvqcPrivate4_lineWords_numInstr_le B a b column line e i hOut
  have hU := smallAnswerWord_numInstr_le B msg hOut
  change numInstr w.1 + numInstr w.2 ≤ _ at hWord
  change numInstr u ≤ _ at hU
  have hApp (x y : Layered n) : numInstr (x ++ y) = numInstr x + numInstr y := by simp [numInstr]
  have hSized : numInstr (u ++ w.1) + numInstr (u ++ w.2) ≤ magicSquareGateBudget B := by
    rw [hApp, hApp]
    unfold magicSquareGateBudget
    omega
  have hSized₀ : numInstr w.1 + numInstr w.2 ≤ magicSquareGateBudget B := by
    unfold magicSquareGateBudget
    omega
  have hMatch := magicLine_cell_mismatch_le S κ L ℓ first B (runLayered prep (zeroState n))
    a b otherColumn otherLine slot decode
  dsimp only [fixedFirstState] at hMatch
  rw [sourceQuestion_frame_length (t 0).first (hFits true)] at hMatch
  have hSwitch := encryptedDifferenceMass_switching_of_hiding S κ L ℓ first B prep w.1 w.2
    (q.fixedCode ℓ) ((t 0).first.fixedCode ℓ) msg.code [⟨0, hOut⟩] expected ε η
    (by rw [parityReport_head]; exact hMatch.trans hCell)
    (hHide pair hFits w.1 w.2 hSized₀) (hHide pair hFits (u ++ w.1) (u ++ w.2) hSized)
  have hBare := magicLine_error_le S κ L first B prep a b column line e i hOut q hFit decode ε η hLoss hHide
  change encryptedDifferenceMass S κ L ℓ first prep (u ++ w.1) (u ++ w.2) (q.fixedCode ℓ) ≤
    2 * encryptedDifferenceMass S κ L ℓ first prep w.1 w.2 (q.fixedCode ℓ) + 32 * ε + 12 * η at hSwitch
  have hRunU (ψ : QState n) : runLayered u ψ = smallAnswerMatrix B msg *ᵥ ψ := smallAnswerWord_run _ _ _ _
  have hRunW (ψ : QState n) : runLayered w.1 ψ - runLayered w.2 ψ =
      magicLineMatrix B a b column line e *ᵥ ψ := cvqcPrivate4_lineWords_run B a b column line e i hOut ψ
  simp only [framedDifferenceMass_eq, cvqcPrivate4_run_append, hRunU, hRunW, Matrix.mulVec_mulVec] at hSwitch
  change sourceQuestionError S κ L first prep q (magicLineMatrix B a b column line e *
      smallAnswerMatrix B msg) ≤ 2 * sourceQuestionError S κ L first prep q
        (magicLineMatrix B a b column line e) + 32 * ε + 12 * η at hSwitch
  linarith

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalCorrectness


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram NativeProgramEncoding NativeProgramInterpreter

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The state after loading the first verifier message and preparing the shared
EPR pairs, before running the classical-to-quantum Eval pipeline. -/
def RoundBounds.initialState (d : RoundBounds) (packet : Str) : QState (d.width A) :=
  runLayered (d.prepare A)
    (loadX (List.ofFn (d.packetWires A)) (padEnc packet) (zeroState (d.width A)))

private theorem cvqcPrivate5_compiler_outside_input (d : RoundBounds) (i : Fin (d.pipeline.compilerWidth A))
    (j : Fin d.source.k) : d.quantumInput A j ≠ d.evalBank A ((d.pipeline.compilerWires A).localBank i) := by
  intro h
  have he := congrArg Fin.val h
  change d.pipeline.compilerWidth A + j.val = i.val at he
  have hi := i.isLt
  omega

private theorem cvqcPrivate5_gate_after_data (d : RoundBounds) (j : Fin (NativeProgramCode.width d.pipeline.data d.pipeline.gates))
    (hj : d.pipeline.data ≤ j.val) :
    d.pipeline.compilerWidth A + d.pipeline.data ≤ ((d.pipeline.layout A).program j).val := by
  change d.pipeline.compilerWidth A + d.pipeline.data ≤ d.pipeline.compilerWidth A + j.val
  omega

private theorem cvqcPrivate5_readout_after_data (d : RoundBounds)
    (j : Fin (NativeProgrammableReadout.width d.pipeline.data d.pipeline.reports))
    (hj : d.pipeline.data ≤ j.val) :
    d.pipeline.compilerWidth A + d.pipeline.data ≤ ((d.pipeline.layout A).readout j).val := by
  change d.pipeline.compilerWidth A + d.pipeline.data ≤ d.pipeline.compilerWidth A +
    (if j.val < d.pipeline.data then j.val else j.val + (NativeProgramCode.width d.pipeline.data d.pipeline.gates - d.pipeline.data))
  rw [if_neg (by omega)]
  omega

private theorem cvqcPrivate5_clean_after_data {n slots bits : ℕ} (x : Qubits (NativeProgramInterpreter.width n slots bits))
    (hz : ∀ j, n ≤ j.val → x j = false) : ¬NativeProgramInterpreter.dirty x := by
  rintro ((h | ⟨i, h⟩) | h)
  · have hZero : n ≤ (zeroWire n slots bits).val := by
      change n ≤ n + slots * bits + bits + 3
      omega
    exact Bool.false_ne_true ((hz _ hZero).symm.trans h)
  · have hCarry : n ≤ (carryWire n slots bits i).val := by
      change n ≤ n + slots * bits + 1 + i.val
      omega
    exact Bool.false_ne_true ((hz _ hCarry).symm.trans h)
  · have hSelect : n ≤ (selectionWire n slots bits).val := by
      change n ≤ n + slots * bits
      omega
    exact Bool.false_ne_true ((hz _ hSelect).symm.trans h)

/-- All classical compiler input bits and every Eval workspace have their
required initial values on the support of the prepared state. -/
theorem RoundBounds.initialState_ready (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (x : Qubits (d.width A)) (hx : d.initialState A packet x ≠ 0) :
    let y := x ∘ d.evalBank A
    let L := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    y ∘ W.localBank = Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet) ∧
      ¬gateDirty L y ∧ ¬readoutDirty L y ∧ ¬reportDirty L y ∧
      (∀ i, y (gateProgramWires L i) = false) ∧ (∀ i, y (readoutProgramWires L i) = false) := by
  classical
  let y := x ∘ d.evalBank A
  let L := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  have hEpr :
      (∀ i, x (d.quantumInput A i) = x (d.reference A i)) ∧
      (∀ j, (¬∃ i, d.quantumInput A i = j) → (¬∃ i, d.reference A i = j) → x j = d.loadedBasis A packet j) := by
    have hRun := d.run_beforeEval A packet hPacket x
    change d.initialState A packet x = _ at hRun
    by_contra h
    rw [hRun, if_neg h] at hx
    exact hx rfl
  have hTail (j : Fin (d.pipeline.width A)) (hj : d.pipeline.compilerWidth A + d.pipeline.data ≤ j.val) :
      y j = false := by
    change x (d.evalBank A j) = false
    rw [hEpr.2 _ (fun ⟨i, hi⟩ => ?_) (fun ⟨i, hi⟩ => d.reference_off_eval A i j hi)]
    · apply d.loadedBasis_outside A packet
      rintro ⟨i, hi⟩
      have he := congrArg Fin.val hi
      change (Padded.inputWire A d.pipeline.cap d.pipeline.time i).val = j.val at he
      have hI := (Padded.inputWire A d.pipeline.cap d.pipeline.time i).isLt
      change (Padded.inputWire A d.pipeline.cap d.pipeline.time i).val < d.pipeline.compilerWidth A at hI
      omega
    · have he := congrArg Fin.val hi
      change d.pipeline.compilerWidth A + i.val = j.val at he
      have hFit := d.inputFits
      have hIL := i.isLt
      omega
  have hGate (j : Fin (NativeProgramCode.width d.pipeline.data d.pipeline.gates)) (hj : d.pipeline.data ≤ j.val) :
      y (L.program j) = false := hTail _ (cvqcPrivate5_gate_after_data A d j hj)
  have hRead (j : Fin (NativeProgrammableReadout.width d.pipeline.data d.pipeline.reports))
      (hj : d.pipeline.data ≤ j.val) : y (L.readout j) = false := hTail _ (cvqcPrivate5_readout_after_data A d j hj)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← d.loadedBasis_eq_initial A packet]
    funext i
    change x (d.evalBank A (W.localBank i)) = d.loadedBasis A packet (d.evalBank A (W.localBank i))
    exact hEpr.2 _ (fun ⟨j, hj⟩ => cvqcPrivate5_compiler_outside_input A d i j hj)
      (fun ⟨j, hj⟩ => d.reference_off_eval A j _ hj)
  · change ¬NativeProgramInterpreter.dirty (y ∘ L.program)
    exact cvqcPrivate5_clean_after_data _ hGate
  · change ¬NativeProgramInterpreter.dirty (y ∘ L.readout)
    exact cvqcPrivate5_clean_after_data _ (fun j hj => hRead j (by omega))
  · rintro ⟨i, hi⟩
    have hz := hRead (NativeProgrammableReadout.report d.pipeline.data d.pipeline.reports i) (by
      change d.pipeline.data ≤ d.pipeline.data + i.val
      omega)
    exact Bool.false_ne_true (hz.symm.trans hi)
  · intro i
    apply hGate
    change d.pipeline.data ≤ d.pipeline.data +
      (finProdFinEquiv.symm i).1.val * NativeProgramCode.recordWidth d.pipeline.data +
      (finProdFinEquiv.symm i).2.val
    omega
  · intro i
    apply hRead
    change d.pipeline.data ≤ d.pipeline.data + d.pipeline.reports +
      (finProdFinEquiv.symm i).1.val * d.pipeline.data + (finProdFinEquiv.symm i).2.val
    omega

section Compiled

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- On each retained reference sector, the actual fixed first step loads the
program and executes the input Eval circuit. The reported block is its ordered
classical outcome followed by false padding. The equation also applies to the
empty fallback Eval program. -/
theorem firstStep_eval_amplitude (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) :
    let A := M.toTM2ComputableAux
    let L := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    let p := Padded.circuit A d.pipeline.cap d.pipeline.time
    let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet)
    let P := d.firstStep A
    let e := (Fin.castLEEmb hFit).trans (dataWire L)
    ∃ b, runLayered p (basisAmplitudes a) = basisAmplitudes b ∧
      (∀ x : Qubits (d.width A),
        let ψ := fun y => d.initialState A packet (Steane.replaceBits (d.evalBank A) x y)
        ∀ y, runLayered (W.preparation d.pipeline.fits p) ψ y ≠ 0 →
          ¬gateDirty L y ∧ ¬readoutDirty L y ∧ ¬reportDirty L y ∧
            hasGateCode L (evalWord E hFit) y ∧ hasReadout L (evalRoute d.pipeline.reports E hFit) y) ∧
      (∀ x : Qubits (d.width A),
        let y := x ∘ d.evalBank A
        let ψ := fun z => d.initialState A packet (Steane.replaceBits (d.evalBank A) x z)
        let loader := W.loader d.pipeline.fits
        let compiled (z : Qubits (d.pipeline.width A)) :=
          if (loader.before z) ∘ W.localBank = b then ψ (Steane.replaceBits W.localBank (loader.before z) a) else 0
        ¬gateDirty L y → ¬readoutDirty L y → hasGateCode L (evalWord E hFit) y →
        hasReadout L (evalRoute d.pipeline.reports E hFit) y →
        runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x =
          if y ∘ reportWire L = fun s => ((E.outW[s.val]?).map (y ∘ e)).getD false then
            runLayered E.circ (fun z => compiled (Steane.replaceBits e
              (Steane.replaceBits (reportWire L) y (fun _ => false)) z)) (y ∘ e)
          else 0) := by
  classical
  let A := M.toTM2ComputableAux
  let L := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet)
  obtain ⟨b, hb, hOut⟩ := Padded.circuit_padded_correct M (d.headerCode ++ packet)
    d.pipeline.time d.pipeline.cap hTime hCap
  let ψ (x : Qubits (d.width A)) (y : Qubits (d.pipeline.width A)) :=
    d.initialState A packet (Steane.replaceBits (d.evalBank A) x y)
  have hReady (x : Qubits (d.width A)) (y : Qubits (d.pipeline.width A)) (hy : ψ x y ≠ 0) :
      y ∘ W.localBank = a ∧ ¬gateDirty L y ∧ ¬readoutDirty L y ∧ ¬reportDirty L y ∧
        (∀ i, y (gateProgramWires L i) = false) ∧ (∀ i, y (readoutProgramWires L i) = false) := by
    have h := d.initialState_ready A packet hPacket (Steane.replaceBits (d.evalBank A) x y) hy
    have hReplace : Steane.replaceBits (d.evalBank A) x y ∘ d.evalBank A = y := by
      funext j
      exact Steane.replaceBits_inside _ _ _ _
    simpa only [hReplace] using h
  have hRawOut : b ∘ W.paddedOutput =
      paddedBank d.pipeline.cap (rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) := by
    change b ∘ Padded.outputWire A d.pipeline.cap d.pipeline.time = _
    exact hOut.trans (congrArg (paddedBank d.pipeline.cap) hRaw)
  refine ⟨b, hb, fun x y hy => ?_, fun x hxG hxR hxP hxW => ?_⟩
  · exact W.preparation_support d.pipeline.fits E hFit p a b hb hRawOut (ψ x) (hReady x) y hy
  · have hRun := d.firstStep_run A packet (zeroState (d.width A))
    have hInitial : runLayered (NativeEPR.circuit (d.eprWires A))
        (loadX (List.ofFn (d.headerWires A)) (padEnc d.headerCode)
          (loadX (List.ofFn (d.packetWires A)) (padEnc packet) (zeroState (d.width A)))) =
        d.initialState A packet := by
      have hAppend (a b : Layered (d.width A)) (v : QState (d.width A)) :
          runLayered (a ++ b) v = runLayered b (runLayered a v) := List.foldl_append ..
      simp only [RoundBounds.initialState, RoundBounds.prepare, hAppend, fixedReportCircuit_run]
    rw [hInitial] at hRun
    rw [hRun, Steane.runEmbedded_apply]
    exact W.run_eval d.pipeline.fits E hFit hG p a b hb (ψ x)
      (fun y hy => ⟨(hReady x y hy).1, (hReady x y hy).2.1, (hReady x y hy).2.2.1,
        (hReady x y hy).2.2.2.1⟩) (x ∘ d.evalBank A) hxG hxR hxP hxW

end Compiled

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCommutationSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The two literal Protocol 2 comparisons bound the source commutator on
any framed first question through the same native IND-CPA experiments. -/
theorem commutation_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (a b : Small 9) (hOut : 0 < B.outW.length) (q : Question 9)
    (hFit : q.jointSize ≤ 3) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hLoss : ∀ j : Bool, let T := commutation a b j
      let ψ := runLayered prep (zeroState n)
      bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η) :
    let U := smallAnswerMatrix B (.small (.small a))
    let V := smallAnswerMatrix B (.small (.small b))
    sourceQuestionError S κ L first prep q (U * V - V * U) ≤ 128 * ε + 4 * η := by
  let ℓ := Question.frameWidth 9
  let T := commutation a b
  let c := (T false).first
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first (c.fixedCode ℓ) ψ
  let d (r : R) (j : Bool) := (decodedLabel S κ L ℓ r (c.fixedCode ℓ) decode).getD j.toNat false
  let U (j : Bool) := smallAnswerMatrix B (T j).second
  let miss (j : Bool) (r : R) := bornWeight ((1 - B.responseEffect (T j).second.code
    (fun v => decide (reportBit v = d r j))) *ᵥ φ r)
  have hFitsC : c.jointSize ≤ 3 := by change 2 ≤ 3; decide
  have hLen : (c.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length c hFitsC
  have hMiss (j : Bool) : (∑ r, miss j r) ≤ ε := by
    have h := fixedTrial_mismatch_defect_le (T j) S κ L ℓ first B ψ decode
      (fun u v => decide (reportBit v = u.getD j.toNat false))
      (fun u v h => decide_eq_true (commutation_report_check a b j u v h))
    change (∑ r : CompiledCHSHRecord S κ L (c.fixedCode ℓ).length first.outW.length,
      bornWeight ((1 - B.responseEffect (T j).second.code (fun v =>
        decide (reportBit v = (decodedLabel S κ L (c.fixedCode ℓ).length r (c.fixedCode ℓ) decode).getD j.toNat false))) *ᵥ
        compiledCHSHFirstState S κ L (c.fixedCode ℓ).length first (c.fixedCode ℓ) ψ r)) ≤ _ at h
    rw [hLen] at h
    exact h.trans (hLoss j)
  have hEigen (j : Bool) (r : R) :
      bornWeight (U j *ᵥ φ r - answerSign (d r j) • φ r) = 4 * miss j r :=
    B.responseSign_bit_branch_defect _ _ _ _
  have hIso (j : Bool) : (U j)ᴴ * U j = 1 := smallAnswerMatrix_isometry _ _
  have hLocal (r : R) : bornWeight ((U false * U true - U true * U false) *ᵥ φ r) ≤
      64 * (miss false r + miss true r) := by
    have h := commutation_branch (U false) (U true) (hIso false) (hIso true) (d r false) (d r true) (φ r)
    rw [hEigen, hEigen] at h
    linarith
  have hJoint : sourceQuestionError S κ L first prep c (U false * U true - U true * U false) ≤ 128 * ε := by
    have h := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hLocal r
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    change (∑ r, bornWeight ((U false * U true - U true * U false) *ᵥ φ r)) ≤ _
    linarith [hMiss false, hMiss true]
  let W (j : Bool) := smallAnswerWord B (T j).second hOut
  let u := W true ++ W false
  let v := W false ++ W true
  have hApp (x y : Layered n) (z : QState n) : runLayered (x ++ y) z = runLayered y (runLayered x z) :=
    List.foldl_append
  have hRun (j : Bool) (z : QState n) : runLayered (W j) z = U j *ᵥ z := smallAnswerWord_run _ _ _ _
  have hDiff (q' : Question 9) : encryptedDifferenceMass S κ L ℓ first prep u v (q'.fixedCode ℓ) =
      sourceQuestionError S κ L first prep q' (U false * U true - U true * U false) := by
    simp only [framedDifferenceMass_eq, u, v, hApp, hRun, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, sourceQuestionError]
    rfl
  have hSize (j : Bool) : numInstr (W j) ≤ 8 * (n + numInstr B.circ) + 2 :=
    smallAnswerWord_numInstr_le B (T j).second hOut
  have hSizeBoth : numInstr u + numInstr v ≤ magicSquareGateBudget B := by
    have hAdd (x y : Layered n) : numInstr (x ++ y) = numInstr x + numInstr y := by simp [numInstr]
    have h₀ := hSize false
    have h₁ := hSize true
    simp only [u, v, hAdd, magicSquareGateBudget]
    omega
  let pair : Bool → Question 9 := fun j => if j then c else q
  have hPair (j : Bool) : (pair j).jointSize ≤ 3 := by
    cases j
    · exact hFit
    · exact hFitsC
  have h := hHide pair hPair u v hSizeBoth
  change |encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep u v (c.fixedCode ℓ)| ≤ 4 * η at h
  rw [hDiff, hDiff] at h
  change sourceQuestionError S κ L first prep q (U false * U true - U true * U false) ≤ _
  linarith [(abs_le.mp h).2]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMagicSquareSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private noncomputable def cvqcPrivate7_cellMatrix {n : ℕ} (B : RoundStep n) (a b : Small 9) (i j : Fin 3) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  smallAnswerMatrix B (magicLineTrial a b false i j).second

private theorem cvqcPrivate7_magicLineMatrix_row {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (i : Fin 3) (e : Equiv.Perm (Fin 3)) :
    magicLineMatrix B a b false i e =
      cvqcPrivate7_cellMatrix B a b i (e 0) * cvqcPrivate7_cellMatrix B a b i (e 1) - cvqcPrivate7_cellMatrix B a b i (e 2) := by
  simp [magicLineMatrix, cvqcPrivate7_cellMatrix, answerSign]

private theorem cvqcPrivate7_magicLineMatrix_column {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (j : Fin 3) (e : Equiv.Perm (Fin 3)) :
    magicLineMatrix B a b true j e =
      cvqcPrivate7_cellMatrix B a b (e 0) j * cvqcPrivate7_cellMatrix B a b (e 1) j - answerSign (j == 2) • cvqcPrivate7_cellMatrix B a b (e 2) j := by
  simp only [magicLineMatrix, Bool.true_and, ← magicLineTrial_second_row_col, cvqcPrivate7_cellMatrix]

private theorem cvqcPrivate7_sourceQuestionError_neg {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (D : Matrix (Qubits n) (Qubits n) ℂ) :
    sourceQuestionError S κ L first prep q (-D) = sourceQuestionError S κ L first prep q D := by
  simp only [sourceQuestionError, Matrix.neg_mulVec, bornWeight, Pi.neg_apply, norm_neg]

/-- The literal compiled Magic Square comparisons bound the anticommutator
of the two source observables on every framed first question. -/
theorem magicSquare_anticommutator_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (a b : Small 9) (i : Fin n) (hOut : 0 < B.outW.length) (q : Question 9)
    (hFit : q.jointSize ≤ 3) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hLoss : ∀ c l j, magicTrialLoss S κ L first B prep a b c l j decode ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η) :
    let U := smallAnswerMatrix B (.small (.small a))
    let V := smallAnswerMatrix B (.small (.small b))
    sourceQuestionError S κ L first prep q (U * V + V * U) ≤ 5184 * ε + 704 * η := by
  let M := cvqcPrivate7_cellMatrix B a b
  let E := sourceQuestionError S κ L first prep q
  let s := Equiv.swap (1 : Fin 3) 2
  let t := Equiv.swap (0 : Fin 3) 2
  let r := Equiv.refl (Fin 3)
  have hs₀ : s 0 = 0 := by decide
  have hs₁ : s 1 = 2 := by decide
  have hs₂ : s 2 = 1 := by decide
  have ht₀ : t 0 = 2 := by decide
  have ht₁ : t 1 = 1 := by decide
  have ht₂ : t 2 = 0 := by decide
  have h₁ := magicLine_error_insert_le S κ L first B prep a b false false 0 1 0 s i hOut q hFit decode ε η
    (hLoss false 0) (hLoss false 1 0) hHide
  have h₂ := magicLine_error_le S κ L first B prep a b false 1 t i hOut q hFit decode ε η (hLoss false 1) hHide
  have h₃ := magicLine_error_insert_le S κ L first B prep a b true false 2 1 1 r i hOut q hFit decode ε η
    (hLoss true 2) (hLoss false 1 1) hHide
  have h₄ := magicLine_error_insert_le S κ L first B prep a b true false 0 0 1 s i hOut q hFit decode ε η
    (hLoss true 0) (hLoss false 0 1) hHide
  have h₅ := magicLine_error_le S κ L first B prep a b true 1 t i hOut q hFit decode ε η (hLoss true 1) hHide
  have h₆ := magicLine_error_insert_le S κ L first B prep a b false false 2 1 1 r i hOut q hFit decode ε η
    (hLoss false 2) (hLoss false 1 1) hHide
  rw [cvqcPrivate7_magicLineMatrix_row, hs₀, hs₁, hs₂] at h₁
  rw [cvqcPrivate7_magicLineMatrix_row, ht₀, ht₁, ht₂] at h₂
  rw [cvqcPrivate7_magicLineMatrix_column] at h₃ h₄ h₅
  rw [hs₀, hs₁, hs₂] at h₄
  rw [ht₀, ht₁, ht₂] at h₅
  rw [cvqcPrivate7_magicLineMatrix_row] at h₆
  have he₁ : E ((M 0 1 - M 0 0 * M 0 2) * M 1 0) ≤ 136 * ε + 20 * η := by
    change E ((M 0 0 * M 0 2 - M 0 1) * M 1 0) ≤ _ at h₁
    simpa only [← neg_sub (M 0 0 * M 0 2) (M 0 1), Matrix.neg_mul, E, cvqcPrivate7_sourceQuestionError_neg] using h₁
  have he₂ : E (M 1 0 - M 1 2 * M 1 1) ≤ 52 * ε + 4 * η := by
    change E (M 1 2 * M 1 1 - M 1 0) ≤ _ at h₂
    simpa only [← neg_sub (M 1 2 * M 1 1) (M 1 0), E, cvqcPrivate7_sourceQuestionError_neg] using h₂
  have hsOne (j : Fin 3) (h : j ≠ 2) : answerSign (j == 2) = 1 := by
    simp [answerSign, h]
  rw [show answerSign ((2 : Fin 3) == 2) = -1 from rfl, neg_one_smul, sub_neg_eq_add] at h₃
  have he₃ : E ((M 0 2 * M 1 2 + M 2 2) * M 1 1) ≤ 136 * ε + 20 * η := h₃
  rw [hsOne 0 (by decide), one_smul] at h₄
  have he₄ : E ((M 1 0 - M 0 0 * M 2 0) * M 0 1) ≤ 136 * ε + 20 * η := by
    change E ((M 0 0 * M 2 0 - M 1 0) * M 0 1) ≤ _ at h₄
    simpa only [← neg_sub (M 0 0 * M 2 0) (M 1 0), Matrix.neg_mul, E, cvqcPrivate7_sourceQuestionError_neg] using h₄
  rw [hsOne 1 (by decide), one_smul] at h₅
  have he₅ : E (M 0 1 - M 2 1 * M 1 1) ≤ 52 * ε + 4 * η := by
    change E (M 2 1 * M 1 1 - M 0 1) ≤ _ at h₅
    simpa only [← neg_sub (M 2 1 * M 1 1) (M 0 1), E, cvqcPrivate7_sourceQuestionError_neg] using h₅
  have he₆ : E ((M 2 0 * M 2 1 - M 2 2) * M 1 1) ≤ 136 * ε + 20 * η := h₆
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  have hIso (x y : Fin 3) : (M x y)ᴴ * M x y = 1 := smallAnswerMatrix_isometry _ _
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := R)) fun u _ =>
    magicSquare_anticommutator_le M hIso (φ u)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Matrix.mulVec_mulVec] at hSum
  change E (M 0 1 * M 1 0 + M 1 0 * M 0 1) ≤ 8 * (
    (E ((M 0 1 - M 0 0 * M 0 2) * M 1 0) + E (M 1 0 - M 1 2 * M 1 1) +
      E ((M 0 2 * M 1 2 + M 2 2) * M 1 1)) +
    (E ((M 1 0 - M 0 0 * M 2 0) * M 0 1) + E (M 0 1 - M 2 1 * M 1 1) +
      E ((M 2 0 * M 2 1 - M 2 2) * M 1 1))) at hSum
  change E (M 0 1 * M 1 0 + M 1 0 * M 0 1) ≤ 5184 * ε + 704 * η
  linarith

/-- The reduction for the literal source uses only IND-CPA against native
strategies bounded by the stated polynomial in the public lengths. -/
theorem nativeMagicSquare_anticommutator {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L : ℕ) (first B : RoundStep n) (prep : Layered n)
        (a b : Small 9) (i : Fin n) (hOut : 0 < B.outW.length)
        (q : Question 9) (hFit : q.jointSize ≤ 3) (decode : RSPFirstDecoder) (ε σ η : ℝ),
        let ℓ := Question.frameWidth 9
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (forgottenDifferencePacketSizeBound first K C (2 * ℓ + 1) (numInstr prep) (magicSquareGateBudget B) : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        (∀ c l j, magicTrialLoss S κ L first B prep a b c l j decode ≤ ε) →
        let U := smallAnswerMatrix B (.small (.small a))
        let V := smallAnswerMatrix B (.small (.small b))
        sourceQuestionError S κ L first prep q (U * V + V * U) ≤ 5184 * ε + 704 * η := by
  obtain ⟨keyCap, cipherCap, hHide⟩ := nativeSourceQuestion_hiding hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L first B prep a b i hOut q hFit decode ε σ η
  dsimp only
  intro hSize hSecure hLoss
  exact magicSquare_anticommutator_of_hiding S κ L first B prep a b i hOut q hFit decode ε η hLoss
    (hHide κ L first prep (magicSquareGateBudget B) σ η hSize hSecure)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEPRInput


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeEvalProgram
open scoped BigOperators

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The normalized joint vector shared by the source computation and the
verifier-facing reference tests. -/
def sourceEPR (k : ℕ) : Qubits k × Qubits k → ℂ := fun ij =>
  if ij.1 = ij.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k else 0

theorem sourceEPR_normalized (k : ℕ) : ∑ p, ‖sourceEPR k p‖ ^ 2 = 1 := by
  classical
  let amp := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k
  have hNorm : ‖amp‖ ^ 2 = 1 / (2 : ℝ) ^ k := by
    change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k‖ ^ 2 = _
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ticketHadamardWord_amplitude_sq k
  rw [Fintype.sum_prod_type]
  have hRow (a : Qubits k) : (∑ b : Qubits k, ‖sourceEPR k (a, b)‖ ^ 2) = 1 / (2 : ℝ) ^ k := by
    have hOne (b : Qubits k) : ‖sourceEPR k (a, b)‖ ^ 2 =
        if b = a then 1 / (2 : ℝ) ^ k else 0 := by
      by_cases h : b = a
      · subst b
        simpa [sourceEPR, amp] using hNorm
      · simp [sourceEPR, h, Ne.symm h]
    simp [hOne]
  simp only [hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

def RoundBounds.evalInput (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) :
    Fin E.N ↪ Fin (d.width A) :=
  (Fin.castLEEmb hFit).trans ((dataWire (d.pipeline.layout A)).trans (d.evalBank A))

theorem RoundBounds.evalInput_aux (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (hAux : d.source.k ≤ E.N) (i : Fin d.source.k) :
    d.evalInput A E hFit (Fin.castLEEmb hAux i) = d.quantumInput A i := by
  apply Fin.ext
  rfl

private theorem cvqcPrivate8_evalInput_off_compiler (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (i : Fin E.N) (j : Fin (2 * d.pipeline.cap)) :
    d.compilerInputBank A j ≠ d.evalInput A E hFit i := by
  intro h
  have he := congrArg Fin.val h
  change (Padded.inputWire A d.pipeline.cap d.pipeline.time j).val = d.pipeline.compilerWidth A + i.val at he
  have hj := (Padded.inputWire A d.pipeline.cap d.pipeline.time j).isLt
  change (Padded.inputWire A d.pipeline.cap d.pipeline.time j).val < d.pipeline.compilerWidth A at hj
  omega

private theorem cvqcPrivate8_evalInput_off_reference (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (i : Fin E.N) (j : Fin d.source.k) : d.reference A j ≠ d.evalInput A E hFit i :=
  d.reference_off_eval A j _

/-- An Eval-register sector of the prepared prover state is exactly the joint
vector in QFHE correctness, with the reference left untouched. -/
theorem RoundBounds.initialState_evalFiber (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (x : Qubits (d.width A))
    (hOutside : ∀ j, (¬∃ i, d.evalInput A E hFit i = j) → (¬∃ i, d.reference A i = j) →
      x j = d.loadedBasis A packet j) (y : Qubits E.N) :
    d.initialState A packet (Steane.replaceBits (d.evalInput A E hFit) x y) =
      initEval E d.source.k (sourceEPR d.source.k) (y, x ∘ d.reference A) := by
  classical
  let e := d.evalInput A E hFit
  let z := Steane.replaceBits e x y
  have hIn (i : Fin d.source.k) : z (d.quantumInput A i) = y (Fin.castLEEmb hAux i) := by
    rw [← d.evalInput_aux A E hFit hAux]
    exact Steane.replaceBits_inside _ _ _ _
  have hRef (i : Fin d.source.k) : z (d.reference A i) = x (d.reference A i) :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => cvqcPrivate8_evalInput_off_reference A d E hFit j i hj.symm)
  have hEq : (∀ i, z (d.quantumInput A i) = z (d.reference A i)) ↔
      (fun i => y (Fin.castLEEmb hAux i)) = x ∘ d.reference A := by
    simp only [funext_iff, Function.comp_apply, hIn, hRef]
  have hLoaded (i : Fin E.N) : d.loadedBasis A packet (e i) = false :=
    d.loadedBasis_outside A packet _ (fun ⟨j, hj⟩ => cvqcPrivate8_evalInput_off_compiler A d E hFit i j hj)
  have hTail :
      (∀ j, (¬∃ i, d.quantumInput A i = j) → (¬∃ i, d.reference A i = j) → z j = d.loadedBasis A packet j) ↔
        ∀ i : Fin E.N, d.source.k ≤ i.val → y i = false := by
    constructor
    · intro hz i hi
      have hOut : ¬∃ j, d.quantumInput A j = e i := by
        rintro ⟨j, hj⟩
        rw [← d.evalInput_aux A E hFit hAux] at hj
        have he := congrArg Fin.val (e.injective hj)
        change j.val = i.val at he
        have hJ := j.isLt
        omega
      have h := hz (e i) hOut (fun ⟨j, hj⟩ => cvqcPrivate8_evalInput_off_reference A d E hFit i j hj)
      change Steane.replaceBits e x y (e i) = d.loadedBasis A packet (e i) at h
      rwa [Steane.replaceBits_inside, hLoaded] at h
    · intro hy j hIn hRef
      by_cases hJ : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hJ
        have hI : d.source.k ≤ i.val := by
          by_contra ht
          have hLt : i.val < d.source.k := by omega
          let k : Fin d.source.k := ⟨i.val, hLt⟩
          exact hIn ⟨k, (d.evalInput_aux A E hFit hAux k).symm.trans (congrArg e (Fin.ext rfl))⟩
        change Steane.replaceBits e x y (e i) = d.loadedBasis A packet (e i)
        rw [Steane.replaceBits_inside, hLoaded, hy i hI]
      · exact (Steane.replaceBits_outside e x y j hJ).trans (hOutside j hJ hRef)
  change d.initialState A packet z = _
  have hRun := d.run_beforeEval A packet hPacket z
  change d.initialState A packet z = _ at hRun
  have hBoth := and_congr hEq hTail
  refine hRun.trans ((if_congr hBoth rfl rfl).trans ?_)
  unfold initEval sourceEPR
  rw [dif_pos hAux]
  change (if (fun i => y (Fin.castLEEmb hAux i)) = x ∘ d.reference A ∧
    (∀ i : Fin E.N, d.source.k ≤ i.val → y i = false) then _ else (0 : ℂ)) =
      if ∀ i : Fin E.N, d.source.k ≤ i.val → y i = false then _ else 0
  by_cases hTail : ∀ i : Fin E.N, d.source.k ≤ i.val → y i = false
  · rw [if_pos hTail]
    exact if_congr (and_iff_left hTail) rfl rfl
  · simp only [hTail, and_false, if_false]

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCompiledPauliWord


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket
open scoped Matrix

/-- Restrict the mask to defined report positions. Extra bits of a short
report have the same zero convention as the source predicate. -/
def reportMask {k w : ℕ} (a : Qubits k) : List (Fin w) :=
  (List.finRange w).filter (fun i => if h : i.val < k then a ⟨i.val, h⟩ else false)

private def cvqcPrivate9_parityFold {A : Type*} (xs : List A) (pick read : A → Bool) : Bool :=
  xs.foldr (fun i b => xor (pick i && read i) b) false

private theorem cvqcPrivate9_parityFold_xor {A : Type*} (xs : List A) (a b r : A → Bool) :
    cvqcPrivate9_parityFold xs (fun x => xor (a x) (b x)) r = xor (cvqcPrivate9_parityFold xs a r) (cvqcPrivate9_parityFold xs b r) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change xor (xor (a i) (b i) && r i) (cvqcPrivate9_parityFold xs (fun x => xor (a x) (b x)) r) =
      xor (xor (a i && r i) (cvqcPrivate9_parityFold xs a r)) (xor (b i && r i) (cvqcPrivate9_parityFold xs b r))
    rw [ih]
    cases a i <;> cases b i <;> cases r i <;> cases cvqcPrivate9_parityFold xs a r <;> cases cvqcPrivate9_parityFold xs b r <;> rfl

private theorem cvqcPrivate9_parityReport_filter {k : ℕ} (xs : List (Fin k)) (pick : Fin k → Bool) (r : Str) :
    parityReport ((xs.filter pick).map Fin.val) r = cvqcPrivate9_parityFold xs pick (fun i => r.getD i.val false) := by
  simp only [parityReport, cvqcPrivate9_parityFold, List.foldr_map, List.foldr_filter]
  congr 1
  funext i p
  cases pick i <;> simp

private theorem cvqcPrivate9_parityFold_eq_sum {A : Type*} (xs : List A) (pick read : A → Bool) :
    cvqcPrivate9_parityFold xs pick read = (xs.map fun i => pick i && read i).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change xor (pick i && read i) (cvqcPrivate9_parityFold xs pick read) = (pick i && read i) + _
    rw [ih]
    rfl

theorem reportMask_parity_eq_dot {k w : ℕ} (a : Qubits k) (r : Str) (h : k ≤ w) :
    parityReport ((reportMask (w := w) a).map Fin.val) r = dotBits (fun i => r.getD i.val false) a := by
  rw [reportMask, cvqcPrivate9_parityReport_filter, cvqcPrivate9_parityFold_eq_sum, List.finRange, List.map_ofFn, List.sum_ofFn]
  let e := Fin.castLEEmb h
  let f (i : Fin w) := (if hi : i.val < k then a ⟨i.val, hi⟩ else false) && r.getD i.val false
  have hs : ∑ i ∈ (Finset.univ : Finset (Fin k)).map e, f i = ∑ i : Fin w, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hlt : ¬ i.val < k := by
      intro hlt
      exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    change f i = false
    simp [f, hlt]
  rw [Finset.sum_map] at hs
  change (∑ i : Fin w, f i) = ∑ j : Fin k, (r.getD j.val false && a j)
  refine hs.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  change ((if hj : j.val < k then a ⟨j.val, hj⟩ else false) && r.getD j.val false) = _
  simp [j.isLt, Bool.and_comm]

theorem reportMask_parity_xor {k w : ℕ} (a b : Qubits k) (r : Str) :
    parityReport ((reportMask (w := w) (fun i => xor (a i) (b i))).map Fin.val) r =
      xor (parityReport ((reportMask (w := w) a).map Fin.val) r) (parityReport ((reportMask (w := w) b).map Fin.val) r) := by
  simp only [reportMask, cvqcPrivate9_parityReport_filter]
  have h (i : Fin w) : (if hi : i.val < k then xor (a ⟨i.val, hi⟩) (b ⟨i.val, hi⟩) else false) =
      xor (if hi : i.val < k then a ⟨i.val, hi⟩ else false) (if hi : i.val < k then b ⟨i.val, hi⟩ else false) := by
    by_cases hi : i.val < k <;> simp [hi]
  rw [funext h, cvqcPrivate9_parityFold_xor]

def pureBasisCode (k : ℕ) (W : Axis) : Str := (Question.basis (.pure W) : Question k).code

def pauliBasisWord {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) : Layered n :=
  B.nativeParityReflection (pureBasisCode k W) (reportMask a)

noncomputable def pauliBasisMatrix {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  B.responseSign (pureBasisCode k W) (parityReport ((reportMask (w := B.outW.length) a).map Fin.val))

/-- Every pure question's parity family is an exact Boolean representation,
including in the case of short or repeated prover readouts. -/
theorem pauliBasisMatrix_xor {n k : ℕ} (B : RoundStep n) (W : Axis) (a b : Qubits k) :
    pauliBasisMatrix B W a * pauliBasisMatrix B W b = pauliBasisMatrix B W (fun i => xor (a i) (b i)) := by
  unfold pauliBasisMatrix
  rw [B.responseSign_mul_xor]
  congr 1
  funext r
  exact (reportMask_parity_xor (w := B.outW.length) a b r).symm

def pauliNormalWord {n k : ℕ} (B : RoundStep n) (w : Fin k → ExtendedPauliLetter) : Layered n :=
  pauliBasisWord B Z (fun j => (w j).z) ++ pauliBasisWord B G (fun j => (w j).g) ++
    pauliBasisWord B X (fun j => (w j).x)

noncomputable def pauliNormalMatrix {n k : ℕ} (B : RoundStep n) (w : Fin k → ExtendedPauliLetter) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B X (fun j => (w j).x) * pauliBasisMatrix B G (fun j => (w j).g) *
    pauliBasisMatrix B Z (fun j => (w j).z)

private theorem cvqcPrivate9_run_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

theorem pauliBasisWord_run {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) (ψ : QState n) :
    runLayered (pauliBasisWord B W a) ψ = pauliBasisMatrix B W a *ᵥ ψ :=
  B.nativeParityReflection_run _ _ _

theorem pauliBasisWord_numInstr_le {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) :
    numInstr (pauliBasisWord B W a) ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := by
  have h := B.nativeParityReflection_numInstr_le (pureBasisCode k W) (reportMask a)
  have hMask : (reportMask (w := B.outW.length) a).length ≤ B.outW.length := by
    unfold reportMask
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange B.outW.length)
  change numInstr (pauliBasisWord B W a) ≤ _ at h
  omega

theorem pauliNormalWord_run {n k : ℕ} (B : RoundStep n) (w : Fin k → ExtendedPauliLetter) (ψ : QState n) :
    runLayered (pauliNormalWord B w) ψ = pauliNormalMatrix B w *ᵥ ψ := by
  simp only [pauliNormalWord, pauliNormalMatrix, cvqcPrivate9_run_append, pauliBasisWord_run, Matrix.mulVec_mulVec, Matrix.mul_assoc]

def coordinateMask {k : ℕ} (j : Fin k) : Qubits k := fun i => decide (i = j)

/-- The prover's phase operator on the distinguished coordinate, as in
Holler–Natarajan Definition 4.5. -/
noncomputable def pauliPhaseOperator {n k : ℕ} (B : RoundStep n) (j : Fin k) : Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B Y (coordinateMask j) * pauliBasisMatrix B Z (coordinateMask j) *
    pauliBasisMatrix B X (coordinateMask j)

def pauliPhaseWord {n k : ℕ} (B : RoundStep n) (j : Fin k) : Layered n :=
  pauliBasisWord B X (coordinateMask j) ++ pauliBasisWord B Z (coordinateMask j) ++
    pauliBasisWord B Y (coordinateMask j)

theorem pauliPhaseWord_run {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    runLayered (pauliPhaseWord B j) ψ = pauliPhaseOperator B j *ᵥ ψ := by
  simp only [pauliPhaseWord, pauliPhaseOperator, cvqcPrivate9_run_append, pauliBasisWord_run, Matrix.mulVec_mulVec, Matrix.mul_assoc]

noncomputable def pauliPhasePower {n k : ℕ} (B : RoundStep n) (j : Fin k) (p : ZMod 4) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  answerSign (p.val.testBit 1) • (if p.val.testBit 0 then pauliPhaseOperator B j else 1)

noncomputable def compiledPauliMatrix {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliPhasePower B j g.phase * pauliNormalMatrix B g.word

noncomputable def phaseAnchorInput {n : ℕ} (ψ : QState n) : QState (n + 1) := withPacket ψ (fun _ => true)

private def cvqcPrivate9_scalarPhase {n : ℕ} (p : ℕ) : Layered (n + 1) :=
  List.replicate p [.s (packetWire n 1 0)]

private theorem cvqcPrivate9_scalarPhase_run {n : ℕ} (p : ℕ) (ψ : QState (n + 1)) (x : Qubits (n + 1)) :
    runLayered (cvqcPrivate9_scalarPhase p) ψ x = (if x (packetWire n 1 0) then Complex.I else 1) ^ p * ψ x := by
  induction p generalizing ψ with
  | zero => simp [cvqcPrivate9_scalarPhase, runLayered]
  | succ p ih =>
    change runLayered (cvqcPrivate9_scalarPhase p) ((Instr.s (packetWire n 1 0)).apply ψ) x = _
    rw [ih, nativePhaseGate_run, pow_succ, mul_assoc]

private theorem cvqcPrivate9_scalarPhase_anchored {n : ℕ} (p : ℕ) (ψ : QState n) :
    runLayered (cvqcPrivate9_scalarPhase p) (phaseAnchorInput ψ) = phaseAnchorInput ((Complex.I ^ p) • ψ) := by
  funext x
  rw [cvqcPrivate9_scalarPhase_run]
  by_cases h : x ∘ packetWire n 1 = (fun _ => true)
  · have hOne : x (packetWire n 1 0) = true := congrFun h 0
    simp only [phaseAnchorInput, withPacket, h, hOne, if_true, Pi.smul_apply, smul_eq_mul]
  · simp only [phaseAnchorInput, withPacket, if_neg h, mul_zero]

private theorem cvqcPrivate9_phaseSign_eq (b : Bool) : Complex.I ^ (if b then 2 else 0) = answerSign b := by
  cases b <;> simp [answerSign, Complex.I_sq]

/-- A native normal-form word applies the prover's phase operator for an
odd central exponent. A fixed initialized wire implements its scalar sign. -/
def compiledPauliWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) : Layered (n + 1) :=
  Steane.embedCircuit (coreWire n 1)
    (pauliNormalWord B g.word ++ (if g.phase.val.testBit 0 then pauliPhaseWord B j else [])) ++
    cvqcPrivate9_scalarPhase (if g.phase.val.testBit 1 then 2 else 0)

theorem compiledPauliWord_place {n m k : ℕ} (B : RoundStep n) (C : RoundStep m) (j : Fin k)
    (g : ExtendedPauli k) (e : Fin n ↪ Fin m) (f : Fin (n + 1) ↪ Fin (m + 1))
    (hBody : ∀ i, f (coreWire n 1 i) = coreWire m 1 (e i))
    (hAnchor : f (packetWire n 1 0) = packetWire m 1 0)
    (hNormal : pauliNormalWord C g.word = Steane.embedCircuit e (pauliNormalWord B g.word))
    (hPhase : pauliPhaseWord C j = Steane.embedCircuit e (pauliPhaseWord B j)) :
    compiledPauliWord C j g = Steane.embedCircuit f (compiledPauliWord B j g) := by
  have h : (coreWire n 1).trans f = e.trans (coreWire m 1) := Function.Embedding.ext hBody
  have hScalar (p : ℕ) : (cvqcPrivate9_scalarPhase p : Layered (m+1)) =
      Steane.embedCircuit f (cvqcPrivate9_scalarPhase p) := by
    simp only [cvqcPrivate9_scalarPhase,Steane.embedCircuit,List.map_replicate,List.map_cons,List.map_nil,
      Steane.embedInstr,hAnchor]
  cases hOdd : g.phase.val.testBit 0 with
  | false => simp only [compiledPauliWord,hOdd,Bool.false_eq_true,if_false,hNormal,List.append_nil,
      native_embedCircuit_append,native_embedCircuit_trans,h,← hScalar]
  | true => simp only [compiledPauliWord,hOdd,if_true,hNormal,hPhase,native_embedCircuit_append,
      native_embedCircuit_trans,h,← hScalar]

theorem compiledPauliWord_run {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) (ψ : QState n) :
    runLayered (compiledPauliWord B j g) (phaseAnchorInput ψ) =
      phaseAnchorInput (compiledPauliMatrix B j g *ᵥ ψ) := by
  unfold compiledPauliWord
  rw [cvqcPrivate9_run_append]
  rw [show ∀ w : Layered n, runLayered (Steane.embedCircuit (coreWire n 1) w) (phaseAnchorInput ψ) =
    phaseAnchorInput (runLayered w ψ) from fun w => withPacket_embed w ψ (fun _ => true)]
  rw [cvqcPrivate9_scalarPhase_anchored, cvqcPrivate9_phaseSign_eq, cvqcPrivate9_run_append, pauliNormalWord_run]
  simp only [compiledPauliMatrix, pauliPhasePower, Matrix.smul_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  split
  · rw [pauliPhaseWord_run, Matrix.mulVec_mulVec]
  · simp [runLayered]

private theorem cvqcPrivate9_phaseAnchorInput_smul {n : ℕ} (c : ℂ) (ψ : QState n) :
    c • phaseAnchorInput ψ = phaseAnchorInput (c • ψ) := by
  funext z
  simp only [phaseAnchorInput, withPacket, Pi.smul_apply, smul_eq_mul]
  split <;> simp

private theorem cvqcPrivate9_matrixProduct_isometry {A : Type*} [Fintype A] [DecidableEq A]
    (U V : Matrix A A ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  calc
    _ = Vᴴ * (Uᴴ * U) * V := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, hV]

theorem pauliBasisMatrix_isometry {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) :
    (pauliBasisMatrix B W a)ᴴ * pauliBasisMatrix B W a = 1 := by
  unfold pauliBasisMatrix
  rw [B.responseSign_hermitian, B.responseSign_square]

theorem pauliBasisMatrix_selfadjoint {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) :
    (pauliBasisMatrix B W a)ᴴ = pauliBasisMatrix B W a :=
  B.responseSign_hermitian _ _

theorem pauliNormalMatrix_isometry {n k : ℕ} (B : RoundStep n) (w : Fin k → ExtendedPauliLetter) :
    (pauliNormalMatrix B w)ᴴ * pauliNormalMatrix B w = 1 :=
  cvqcPrivate9_matrixProduct_isometry _ _ (cvqcPrivate9_matrixProduct_isometry _ _ (pauliBasisMatrix_isometry B _ _)
    (pauliBasisMatrix_isometry B _ _)) (pauliBasisMatrix_isometry B _ _)

theorem pauliPhaseOperator_isometry {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    (pauliPhaseOperator B j)ᴴ * pauliPhaseOperator B j = 1 :=
  cvqcPrivate9_matrixProduct_isometry _ _ (cvqcPrivate9_matrixProduct_isometry _ _ (pauliBasisMatrix_isometry B _ _)
    (pauliBasisMatrix_isometry B _ _)) (pauliBasisMatrix_isometry B _ _)

theorem pauliPhasePower_isometry {n k : ℕ} (B : RoundStep n) (j : Fin k) (p : ZMod 4) :
    (pauliPhasePower B j p)ᴴ * pauliPhasePower B j p = 1 := by
  have h (U : Matrix (Qubits n) (Qubits n) ℂ) (hU : Uᴴ * U = 1) (b : Bool) :
      (answerSign b • U)ᴴ * (answerSign b • U) = 1 := by
    cases b <;> simp [answerSign, hU]
  apply h
  split
  · exact pauliPhaseOperator_isometry B j
  · simp

theorem compiledPauliMatrix_isometry {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) :
    (compiledPauliMatrix B j g)ᴴ * compiledPauliMatrix B j g = 1 :=
  cvqcPrivate9_matrixProduct_isometry _ _ (pauliPhasePower_isometry B j _) (pauliNormalMatrix_isometry B _)

theorem phaseBits_add_two (p : ZMod 4) :
    (p + 2).val.testBit 1 = !(p.val.testBit 1) ∧ (p + 2).val.testBit 0 = p.val.testBit 0 := by decide +revert

theorem compiledPauliMatrix_sign {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) :
    compiledPauliMatrix B j (g * ExtendedPauli.central k 2) = -compiledPauliMatrix B j g := by
  rw [ExtendedPauli.central_mul_coords]
  obtain ⟨hs, hr⟩ := phaseBits_add_two g.phase
  have hSign (b : Bool) : answerSign (!b) = -answerSign b := by
    cases b <;> simp [answerSign]
  simp only [compiledPauliMatrix, pauliPhasePower, hs, hr, hSign, neg_smul, Matrix.neg_mul]

/-- Native execution of the regular-basis isometry uses actual pure-basis
prover responses and the phase convention of the extended Pauli group. -/
noncomputable def compiledPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    Layered (NativeFiniteChoice.width (n + 1) (2 * (2 + 3 * k))) :=
  nativeGroupDilation (extendedPauliDilationLabels k) (compiledPauliWord B j)

theorem compiledPauliDilation_run {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    let labels := extendedPauliDilationLabels k
    let tags := 2 * (2 + 3 * k)
    runLayered (compiledPauliDilation B j) (state tags (blankLabels tags (phaseAnchorInput ψ))) =
      state tags (fun y => phaseAnchorInput (fun a => (groupDilation (compiledPauliMatrix B j) *ᵥ ψ)
        (labels y, a))) := by
  dsimp only [compiledPauliDilation, nativeGroupDilation]
  rw [uniformDilation_run]
  congr 1
  funext y
  rw [compiledPauliWord_run, cvqcPrivate9_phaseAnchorInput_smul]
  apply congrArg phaseAnchorInput
  funext a
  rw [Pi.smul_apply, groupDilation_mulVec_entry, extendedPauli_tag_card, Nat.cast_pow, Nat.cast_ofNat,
    selectorScale_pow_twice]
  simp [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestSecondRound


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution NativeRoundSerializer
open scoped Classical

abbrev secondBodyWidth : ℕ := 22
def questionCap : ℕ := Question.frameWidth 9
abbrev questionWires (capacity : ℕ) : ℕ := 2 * capacity
abbrev secondCoreWidth (capacity : ℕ) : ℕ := NativeFiniteChoice.width secondBodyWidth (questionWires capacity)

/-- The first eleven body coordinates are the original source references.
The remaining coordinates provide the two native work bits and nine reports. -/
def secondLayout : ObservableLayout secondBodyWidth where
  data := Fin.castLEEmb (by decide)
  report := wireOffset 12 (by decide)
  scratch := 21
  reportOffData i j h := by
    have hv := congrArg Fin.val h
    change 12 + i.val = j.val at hv
    have hj := j.isLt
    change j.val < 12 at hj
    omega
  scratchOffData i h := by
    have hv := congrArg Fin.val h
    change 21 = i.val at hv
    have hi := i.isLt
    change i.val < 12 at hi
    omega
  scratchOffReport i h := by
    have hv := congrArg Fin.val h
    change 21 = 12 + i.val at hv
    have hi := i.isLt
    omega

/-- Each padded literal question selects a fixed native measurement programme.
An unrecognized message leaves the core alone. -/
noncomputable def questionBranch (capacity : ℕ) (a : Qubits (questionWires capacity)) : Layered secondBodyWidth :=
  if h : ∃ q : Question 9, q.answerBits ≤ 9 ∧ q.code.length ≤ capacity ∧ paddedBank capacity q.code = a then
    questionCircuit secondLayout (Classical.choose h) (Classical.choose_spec h).1
  else []

private theorem cvqcPrivate10_questionCircuit_congr {m : ℕ} (L : ObservableLayout m) {u v : Question 9} (h : u = v)
    (hu : u.answerBits ≤ 9) (hv : v.answerBits ≤ 9) :
    questionCircuit L u hu = questionCircuit L v hv := by
  subst v
  rfl

theorem questionBranch_lit (capacity : ℕ) (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ capacity) :
    questionBranch capacity (paddedBank capacity q.code) = questionCircuit secondLayout q hAnswer := by
  let a := paddedBank capacity q.code
  have h : ∃ u : Question 9, u.answerBits ≤ 9 ∧ u.code.length ≤ capacity ∧ paddedBank capacity u.code = a :=
    ⟨q, hAnswer, hCode, rfl⟩
  change questionBranch capacity a = _
  rw [questionBranch, dif_pos h]
  have he : Classical.choose h = q :=
    Question.loadedCode_eq (Classical.choose_spec h).2.1 hCode (Classical.choose_spec h).2.2
  exact cvqcPrivate10_questionCircuit_congr _ he _ _

def secondReportWire (capacity : ℕ) : Fin 9 ↪ Fin (secondCoreWidth capacity) :=
  secondLayout.report.trans (NativeFiniteChoice.bodyWire secondBodyWidth (questionWires capacity))

/-- One fixed second-response circuit receives the literal cleartext question
on its selector wires and measures only the nine designated report wires. -/
noncomputable def honestSecondStep (capacity : ℕ) : RoundStep (secondCoreWidth capacity) where
  inW := List.ofFn (NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity))
  circ := singletonLayers (NativeFiniteChoice.circuit (questionWires capacity) (questionBranch capacity))
  outW := List.ofFn (secondReportWire capacity)

theorem honestSecondStep_valid (capacity : ℕ) :
    (honestSecondStep capacity).inW.Nodup ∧ (honestSecondStep capacity).outW.Nodup ∧
      ∀ l ∈ (honestSecondStep capacity).circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective (NativeFiniteChoice.selectorWire _ _).injective,
    List.nodup_ofFn_ofInjective (secondReportWire capacity).injective, singletonLayers_layerOk _⟩

@[simp] theorem honestSecondStep_report_width (capacity : ℕ) : (honestSecondStep capacity).outW.length = 9 :=
  List.length_ofFn

noncomputable def freshSecondState (capacity : ℕ) (ψ : QState secondBodyWidth) : QState (secondCoreWidth capacity) :=
  NativeFiniteChoice.state (questionWires capacity) (NativeFiniteChoice.blankLabels (questionWires capacity) ψ)

/-- The second-response schedule implements the exact chosen question branch
on an arbitrary core state and freshly initialized message/scratch wires. -/
theorem honestSecondStep_run (capacity : ℕ) (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ capacity)
    (ψ : QState secondBodyWidth) :
    runLayered (honestSecondStep capacity).circ
      (loadX (honestSecondStep capacity).inW (padEnc q.code) (freshSecondState capacity ψ)) =
      NativeFiniteChoice.state (questionWires capacity) (fun a => if a = paddedBank capacity q.code then
        runLayered (questionCircuit secondLayout q hAnswer) ψ else 0) := by
  rw [honestSecondStep, singletonLayers_run]
  change runLayered (NativeFiniteChoice.circuit (questionWires capacity) (questionBranch capacity))
    (loadX (List.ofFn (NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity)))
      (padEnc q.code) (freshSecondState capacity ψ)) = _
  unfold freshSecondState
  rw [NativeFiniteChoice.circuit_load_run]
  change NativeFiniteChoice.state (questionWires capacity) (fun a => if a = paddedBank capacity q.code then
    runLayered (questionBranch capacity (paddedBank capacity q.code)) ψ else 0) = _
  rw [questionBranch_lit capacity q hAnswer hCode]

theorem secondQuestion_fits (q : Question 9) (h : q.jointSize ≤ 3) :
    q.answerBits ≤ 9 ∧ q.code.length ≤ questionCap := by
  constructor
  · cases q
    · exact le_rfl
    · simp [Question.answerBits]
    · exact h.trans (by decide)
    · rename_i shifted
      cases shifted <;> decide
  · have hFit := q.code_fits (fun qs he => by rwa [he] at h)
    change q.code.length ≤ Question.frameWidth 9
    omega

theorem sourceSecondQuestion_fits (c : SourceTestCoins) :
    (sourceTrial c).second.answerBits ≤ 9 ∧ (sourceTrial c).second.code.length ≤ questionCap :=
  secondQuestion_fits _ (cliffordTrial_withinFrame c).2

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeEPROverlap


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Matrix

noncomputable section

/-- Retain precisely the output rows of a report event. The input labels
are the shared EPR coordinates before either party's measurement. -/
def reportRows {I O : Type*} (U : Matrix O I ℂ) (accept : O → Bool) : Matrix O I ℂ :=
  Matrix.of fun x i => if accept x then U x i else 0

/-- On EPR, conjugating the first operation converts its action to the
adjoint in the coefficient matrix indexed by Bob then Alice. -/
def eprOutput {I A B : Type*} [Fintype I]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) : Matrix B A ℂ :=
  c • (V * Uᴴ)

theorem eprOutput_apply {I A B : Type*} [Fintype I]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) (b : B) (a : A) :
    eprOutput c U V b a = c * ∑ i, V b i * star (U a i) := by
  simp only [eprOutput, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]

theorem reportRows_eprOutput {I A B : Type*} [Fintype I]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) (p : A → Bool) (q : B → Bool)
    (b : B) (a : A) :
    eprOutput c (reportRows U p) (reportRows V q) b a =
      if p a && q b then eprOutput c U V b a else 0 := by
  cases hp : p a <;> cases hq : q b <;> simp [eprOutput_apply, reportRows, hp, hq]

private theorem cvqcPrivate11_sum_norm_matrix {A B : Type*} [Fintype A] [Fintype B] (M : Matrix B A ℂ) :
    ((∑ b, ∑ a, ‖M b a‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
  simp only [Complex.ofReal_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The joint Born weight of two filtered reports is the overlap of the two
effects on the EPR input space, with the original EPR normalization. -/
theorem eprOutput_born {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) :
    (∑ b, ∑ a, ‖eprOutput c U V b a‖ ^ 2) =
      ‖c‖ ^ 2 * (((Vᴴ * V) * (Uᴴ * U)).trace).re := by
  have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hTrace : (eprOutput c U V)ᴴ * eprOutput c U V =
      (star c * c) • (U * (Vᴴ * V) * Uᴴ) := by
    simp only [eprOutput, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [mul_comm c (star c)]
  have hCycle : (U * (Vᴴ * V) * Uᴴ).trace = ((Vᴴ * V) * (Uᴴ * U)).trace := by
    calc
      _ = (Uᴴ * U * (Vᴴ * V)).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := Matrix.trace_mul_comm _ _
  have hm := congrArg Complex.re (cvqcPrivate11_sum_norm_matrix (eprOutput c U V))
  rw [Complex.ofReal_re, hTrace, hc, Matrix.trace_smul, hCycle, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hm
  exact hm

/-- Specialization with literal Boolean acceptance predicates on the two
output registers. Either may ignore trailing unused report wires. -/
theorem eprReport_born {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) (p : A → Bool) (q : B → Bool) :
    (∑ b, ∑ a, if p a && q b then ‖eprOutput c U V b a‖ ^ 2 else 0) =
      ‖c‖ ^ 2 *
        (((reportRows V q)ᴴ * reportRows V q * ((reportRows U p)ᴴ * reportRows U p)).trace).re := by
  rw [← eprOutput_born c (reportRows U p) (reportRows V q)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [reportRows_eprOutput]
  cases h : p a && q b <;> simp

private def cvqcPrivate11_auxiliaryLinear {k n : ℕ} (h : k ≤ n) : QState k →ₗ[ℂ] QState n where
  toFun := auxiliarySeed h
  map_add' f g := by
    funext x
    unfold auxiliarySeed
    by_cases hx : ∀ j : Fin n, k ≤ j.val → x j = false
    · simp only [if_pos hx, Pi.add_apply]
    · simp only [Pi.add_apply, if_neg hx, add_zero]
  map_smul' c f := by
    funext x
    unfold auxiliarySeed
    by_cases hx : ∀ j : Fin n, k ≤ j.val → x j = false
    · simp only [if_pos hx, Pi.smul_apply, RingHom.id_apply]
    · simp only [Pi.smul_apply, if_neg hx, smul_zero]

/-- Columns give the circuit output for each basis label of the live data,
with every additional input initialized to zero. -/
def nativeSeedMatrix {k n : ℕ} (h : k ≤ n) (C : Layered n) :
    Matrix (Qubits n) (Qubits k) ℂ :=
  LinearMap.toMatrix' ((nativeCircuitLinear C).comp (cvqcPrivate11_auxiliaryLinear h))

theorem nativeSeedMatrix_mulVec {k n : ℕ} (h : k ≤ n) (C : Layered n) (ψ : QState k) :
    nativeSeedMatrix h C *ᵥ ψ = runLayered C (auxiliarySeed h ψ) := by
  change Matrix.toLin' (LinearMap.toMatrix' _) ψ = _
  rw [Matrix.toLin'_toMatrix']
  exact nativeCircuitLinear_apply C _

theorem nativeSeedMatrix_apply {k n : ℕ} (h : k ≤ n) (C : Layered n) (x : Qubits n) (i : Qubits k) :
    nativeSeedMatrix h C x i = runLayered C (auxiliarySeed h (Pi.single i 1)) x := by
  rw [nativeSeedMatrix, LinearMap.toMatrix'_apply]
  exact congrFun (nativeCircuitLinear_apply C _) x

private theorem cvqcPrivate11_sourceEPR_slice (k : ℕ) (i : Qubits k) :
    (fun j => sourceEPR k (j, i)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k • Pi.single i (1 : ℂ) := by
  funext j
  by_cases h : j = i <;> simp [sourceEPR, h, Pi.single]

/-- Exact amplitudes after the conjugated first circuit on an EPR pair. -/
theorem nativeEPR_first {k n : ℕ} (ha : k ≤ n) (A : Layered n)
    (a : Qubits n) (i : Qubits k) :
    runLayered (conjugateNativeCircuit A) (auxiliarySeed ha (fun j => sourceEPR k (j, i))) a =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) * star (nativeSeedMatrix ha A a i) := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k
  have hReal : star c = c := by
    simp only [c, star_pow, Complex.star_def, Complex.conj_ofReal]
  have hInput (i : Qubits k) :
      (fun j => star (sourceEPR k (j, i))) = c • Pi.single i (1 : ℂ) := by
    rw [show (fun j => star (sourceEPR k (j, i))) = star (fun j => sourceEPR k (j, i)) from rfl,
      cvqcPrivate11_sourceEPR_slice, star_smul, hReal]
    congr 1
    funext j
    by_cases h : j = i <;> simp [Pi.single, h]
  have hConj := congrFun (conjugateNativeCircuit_run A
    (fun y => star (auxiliarySeed ha (fun j => sourceEPR k (j, i)) y))) a
  simp only [star_star] at hConj
  rw [hConj]
  have hStarSeed :
      (fun x => star (auxiliarySeed ha (fun j => sourceEPR k (j, i)) x)) =
        auxiliarySeed ha (fun j => star (sourceEPR k (j, i))) := by
    funext x
    unfold auxiliarySeed
    split <;> simp only [star_zero]
  rw [hStarSeed, hInput]
  have hMap := congrFun (((nativeCircuitLinear A).comp (cvqcPrivate11_auxiliaryLinear ha)).map_smul c (Pi.single i 1)) a
  change (nativeCircuitLinear A (auxiliarySeed ha (c • Pi.single i 1))) a =
    c * (nativeCircuitLinear A (auxiliarySeed ha (Pi.single i 1))) a at hMap
  simp only [nativeCircuitLinear_apply] at hMap
  rw [hMap, star_mul, hReal, nativeSeedMatrix_apply]
  exact mul_comm _ _

/-- Feed a literal shared EPR input through two native measurement programs.
The conjugate first program and the original second program realize the
same rectangular overlap as the abstract effect formula. -/
theorem nativeEPR_run {k n m : ℕ} (ha : k ≤ n) (hb : k ≤ m) (A : Layered n) (B : Layered m)
    (a : Qubits n) (b : Qubits m) :
    runLayered B (auxiliarySeed hb (fun i =>
      runLayered (conjugateNativeCircuit A) (auxiliarySeed ha (fun j => sourceEPR k (j, i))) a)) b =
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) (nativeSeedMatrix ha A) (nativeSeedMatrix hb B) b a := by
  simp_rw [nativeEPR_first ha A]
  rw [← nativeSeedMatrix_mulVec, eprOutput_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSmallParitySoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def sourceLocalLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  (sourceCoinCount : ℝ) * (6 * (ε + ((2 : ℝ) ^ bits)⁻¹) + η / (4 * Real.sqrt 2))

theorem supportedSourceTrial_loss_le {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (T : Trial 9) (hSupport : ∃ c : SourceTestCoins, c.item ≠ 4 ∧ sourceTrial c = T) :
    let ψ := runLayered prep (zeroState n)
    bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤
      sourceLocalLoss bits ε η := by
  obtain ⟨c, hc, rfl⟩ := hSupport
  let ψ := runLayered prep (zeroState n)
  have hψ : bornWeight ψ = 1 := (runLayered_preserves_born_weight _ _).trans (bornWeight_zeroState _)
  change bornWeight ψ - ((sourceTrial c).questionSet _ decode).testScore S κ L first B ψ ≤ _
  rw [hψ]
  exact sourceTrial_defect_le S κ L bits first B ψ hψ η ε hChsh decode hScore c hc

/-- A high literal Clifford score bounds the commutation or anticommutation
defect of any small-answer parity pair, on every framed source question. -/
theorem smallParity_relation_error {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η)
    (wire : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i j : Fin 3) (h : j ≠ i) (a b : Qubits 9) :
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group i), a))))
    let V := smallAnswerMatrix B (.small (.small (.parity (.pure (sourceAxes group j), b))))
    sourceQuestionError S κ L first prep q (U * V - answerSign (dotBits a b) • (V * U)) ≤
      5184 * sourceLocalLoss bits ε η + 704 * η := by
  let δ := sourceLocalLoss bits ε η
  let ψ := runLayered prep (zeroState n)
  let A : Small 9 := .parity (.pure (sourceAxes group i), a)
  let D : Small 9 := .parity (.pure (sourceAxes group j), b)
  let U := smallAnswerMatrix B (.small (.small A))
  let V := smallAnswerMatrix B (.small (.small D))
  let seed := sampleSourceCoins 0 (fun x => x.elim0)
  have hLoss (T : Trial 9) (hSupport : ∃ c : SourceTestCoins, c.item = 0 ∧ sourceTrial c = T) :
      bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ δ := by
    obtain ⟨c, hc, hT⟩ := hSupport
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore T
    exact ⟨c, by rw [hc]; decide, hT⟩
  change sourceQuestionError S κ L first prep q (U * V - answerSign (dotBits a b) • (V * U)) ≤ 5184 * δ + 704 * η
  cases hDot : dotBits a b
  · have hCom (pick : Bool) :
        bornWeight ψ - ((commutation A D pick).questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ δ := by
      apply hLoss
      let cc : CommutationCoins := ⟨pick, 0, 0, false, false, false⟩
      obtain ⟨c, hc, he⟩ := sourceTrial_relation seed group i j h a b cc
      exact ⟨c, hc, by simpa only [hDot, Bool.false_eq_true, if_false, cc, wrapConsistency] using he⟩
    have hCommutator := commutation_error_of_hiding S κ L first B prep A D hOut q hFit decode δ η hCom hHide
    change sourceQuestionError S κ L first prep q (U * V - V * U) ≤ 128 * δ + 4 * η at hCommutator
    have hδ : 0 ≤ δ := (sub_nonneg.mpr (((commutation A D false).questionSet _ decode).testScore_bounds
      S κ L first B ψ).2).trans (hCom false)
    simp only [answerSign, Bool.false_eq_true, if_false, one_smul]
    linarith
  · have hAnti (col : Bool) (line slot : Fin 3) :
        magicTrialLoss S κ L first B prep A D col line slot decode ≤ δ := by
      apply hLoss
      let cc : CommutationCoins := ⟨false, if col then slot else line, if col then line else slot, col, false, false⟩
      obtain ⟨c, hc, he⟩ := sourceTrial_relation seed group i j h a b cc
      refine ⟨c, hc, ?_⟩
      cases col <;> simpa only [hDot, if_true, Bool.false_eq_true, if_false, cc, wrapConsistency, magicLineTrial] using he
    have hAntiCommutator := magicSquare_anticommutator_of_hiding S κ L first B prep A D wire hOut q hFit decode δ η
      hAnti hHide
    simpa only [answerSign, if_true, neg_one_smul, sub_neg_eq_add] using hAntiCommutator

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestFirstCircuit


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution NativeRoundSerializer
open scoped Classical

noncomputable section

abbrev aliceWidth (capacity : ℕ) : ℕ := 11 + secondCoreWidth capacity

private abbrev cvqcPrivate13_aliceReferenceSlot (capacity : ℕ) (i : Fin (secondCoreWidth capacity)) : Prop :=
  questionWires capacity ≤ i.val ∧ i.val < questionWires capacity + 11

/-- Put the eleven auxiliary inputs at the start of Alice's evaluated
circuit, as required by the QFHE auxiliary-input interface. -/
def alicePlacement (capacity : ℕ) : Fin (secondCoreWidth capacity) ↪ Fin (aliceWidth capacity) where
  toFun i := if hi : cvqcPrivate13_aliceReferenceSlot capacity i then
    Fin.castLEEmb (Nat.le_add_right 11 _) ⟨i.val - questionWires capacity, by
      have h := hi.2
      omega⟩
    else Fin.natAdd 11 i
  inj' i j h := by
    dsimp only at h
    by_cases hi : cvqcPrivate13_aliceReferenceSlot capacity i <;> by_cases hj : cvqcPrivate13_aliceReferenceSlot capacity j
    · rw [dif_pos hi, dif_pos hj] at h
      have he := congrArg Fin.val h
      change i.val - questionWires capacity = j.val - questionWires capacity at he
      have hI := hi.1
      have hJ := hj.1
      exact Fin.ext (by omega)
    · rw [dif_pos hi, dif_neg hj] at h
      have he := congrArg Fin.val h
      change i.val - questionWires capacity = 11 + j.val at he
      have hI := hi.2
      omega
    · rw [dif_neg hi, dif_pos hj] at h
      have he := congrArg Fin.val h
      change 11 + i.val = j.val - questionWires capacity at he
      have hJ := hj.2
      omega
    · rw [dif_neg hi, dif_neg hj] at h
      exact (Fin.natAddEmb 11).injective h

def aliceInput (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) :
    Fin frame ↪ Fin (aliceWidth capacity) :=
  (Fin.castLEEmb hFrame).trans ((NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity)).trans
    (alicePlacement capacity))

def aliceReport (capacity : ℕ) : Fin 9 ↪ Fin (aliceWidth capacity) :=
  (secondReportWire capacity).trans (alicePlacement capacity)

/-- The same fixed classical-output circuit handles all first questions. Its
gates are the entrywise conjugates of Bob's native measurement programme. -/
def aliceCircuit (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) : COCircuit where
  N := aliceWidth capacity
  k := 11
  inW := List.ofFn (aliceInput capacity frame hFrame)
  circ := singletonLayers (Steane.embedCircuit (alicePlacement capacity)
    (conjugateNativeCircuit (honestSecondStep capacity).circ))
  outW := List.ofFn (aliceReport capacity)

theorem aliceCircuit_valid (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) :
    (aliceCircuit capacity frame hFrame).Valid := by
  refine ⟨Nat.le_add_right _ _, List.nodup_ofFn_ofInjective (aliceInput capacity frame hFrame).injective,
    ?_, List.nodup_ofFn_ofInjective (aliceReport capacity).injective, singletonLayers_layerOk _⟩
  intro j hj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  let u := NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity) (Fin.castLEEmb hFrame i)
  have hh : ¬cvqcPrivate13_aliceReferenceSlot capacity u := fun h => (Nat.not_le_of_lt (i.isLt.trans_le hFrame)) h.1
  change 11 ≤ (alicePlacement capacity u).val
  rw [show alicePlacement capacity u = Fin.natAdd 11 u from dif_neg hh]
  change 11 ≤ 11 + u.val
  omega

@[simp] theorem aliceCircuit_input_length (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) :
    (aliceCircuit capacity frame hFrame).inW.length = frame := List.length_ofFn

@[simp] theorem aliceCircuit_report_length (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) :
    (aliceCircuit capacity frame hFrame).outW.length = 9 := List.length_ofFn

private theorem cvqcPrivate13_getD_replicate_false (n i : ℕ) : (List.replicate n false).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The self-delimited plaintext frame is already the native padded selector
word. Its delimiter and all further padding bits are zero. -/
theorem fixedCode_selector (capacity frame : ℕ) (q : Question 9) :
    (fun i : Fin (questionWires capacity) => (q.fixedCode frame).getD i.val false) =
      paddedBank capacity q.code := by
  funext i
  let bits := padEnc q.code
  have hCode : q.fixedCode frame =
      bits ++ List.replicate ((frame - (selfDelim q.code).length) + 1) false := by
    unfold Question.fixedCode
    change (bits ++ [false]) ++ List.replicate (frame - (selfDelim q.code).length) false = _
    rw [List.append_assoc, List.replicate_succ]
    rfl
  change (q.fixedCode frame).getD i.val false = bits.getD i.val false
  rw [hCode]
  by_cases h : i.val < bits.length
  · exact List.getD_append _ _ _ _ h
  · have hLe : bits.length ≤ i.val := by omega
    rw [List.getD_append_right _ _ _ _ hLe, cvqcPrivate13_getD_replicate_false, List.getD_eq_default _ _ hLe]

private theorem cvqcPrivate13_state_star {n : ℕ} (k : ℕ) (v : Qubits k → QState n) :
    (fun x => star (NativeFiniteChoice.state k v x)) =
      NativeFiniteChoice.state k (fun a y => star (v a y)) := by
  funext x
  rw [NativeFiniteChoice.state_apply, NativeFiniteChoice.state_apply]
  split <;> simp

/-- Alice's fixed dispatcher performs the complex conjugate of the selected
Bob operation. This is the correct transposed local instrument on EPR. -/
theorem aliceNative_run (capacity frame : ℕ) (q : Question 9) (hAnswer : q.answerBits ≤ 9)
    (hCode : q.code.length ≤ capacity) (ψ : QState secondBodyWidth) :
    runLayered (conjugateNativeCircuit (honestSecondStep capacity).circ)
        (loadX (honestSecondStep capacity).inW (q.fixedCode frame) (freshSecondState capacity ψ)) =
      NativeFiniteChoice.state (questionWires capacity) (fun a =>
        if a = paddedBank capacity q.code then
          fun y => star (runLayered (questionCircuit secondLayout q hAnswer) (fun z => star (ψ z)) y)
        else 0) := by
  let conjψ : QState secondBodyWidth := fun x => star (ψ x)
  have hReady : (fun x => star (freshSecondState capacity conjψ x)) = freshSecondState capacity ψ := by
    unfold freshSecondState
    rw [cvqcPrivate13_state_star]
    congr 1
    funext a y
    unfold NativeFiniteChoice.blankLabels
    split <;> simp [conjψ]
  have hLoad : (fun x => star (loadX (honestSecondStep capacity).inW (q.fixedCode frame)
      (freshSecondState capacity conjψ) x)) = loadX (honestSecondStep capacity).inW (q.fixedCode frame)
      (freshSecondState capacity ψ) := congrArg (loadX _ _) hReady
  rw [← hLoad, conjugateNativeCircuit_run]
  have hMask : xmask (honestSecondStep capacity).inW (q.fixedCode frame) =
      xmask (honestSecondStep capacity).inW (padEnc q.code) := by
    change xmask (List.ofFn (NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity)))
        (q.fixedCode frame) = xmask (List.ofFn (NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity)))
      (padEnc q.code)
    rw [Padded.xmask_ofFn, Padded.xmask_ofFn, fixedCode_selector]
    rfl
  have hMessage (φ : QState (secondCoreWidth capacity)) :
      loadX (honestSecondStep capacity).inW (q.fixedCode frame) φ =
        loadX (honestSecondStep capacity).inW (padEnc q.code) φ := by
    unfold loadX
    rw [hMask]
  rw [hMessage, honestSecondStep_run capacity q hAnswer hCode conjψ, cvqcPrivate13_state_star]
  congr 1
  funext a y
  simp only [ite_apply]
  split <;> simp [conjψ]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeSeedEffects


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix ComplexOrder

noncomputable section

/-- Computational labels with all inputs outside the active prefix zero. -/
def auxiliaryBasis {k n : ℕ} (h : k ≤ n) : Qubits k ↪ Qubits n where
  toFun i := Steane.replaceBits (Fin.castLEEmb h) (fun _ => false) i
  inj' a b hab := by
    funext j
    have he := congrFun hab (Fin.castLEEmb h j)
    simpa only [Steane.replaceBits_inside] using he

theorem auxiliaryBasis_of_clean {k n : ℕ} (h : k ≤ n) (x : Qubits n)
    (hc : ∀ j : Fin n, k ≤ j.val → x j = false) :
    auxiliaryBasis h (x ∘ Fin.castLEEmb h) = x := by
  let e := Fin.castLEEmb h
  funext j
  change Steane.replaceBits e (fun _ => false) (x ∘ e) j = x j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact Steane.replaceBits_inside _ _ _ _
  · rw [Steane.replaceBits_outside _ _ _ _ hj, hc j]
    by_contra hlt
    have hi : j.val < k := by omega
    exact hj ⟨⟨j.val, hi⟩, Fin.ext rfl⟩

theorem auxiliaryBasis_clean {k n : ℕ} (h : k ≤ n) (i : Qubits k)
    (j : Fin n) (hj : k ≤ j.val) : auxiliaryBasis h i j = false := by
  apply Steane.replaceBits_outside
  rintro ⟨d, hd⟩
  have hv := congrArg Fin.val hd
  change d.val = j.val at hv
  have hi := d.isLt
  omega

theorem auxiliarySeed_single {k n : ℕ} (h : k ≤ n) (i : Qubits k) :
    auxiliarySeed h (Pi.single i 1) = Pi.single (auxiliaryBasis h i) (1 : ℂ) := by
  funext x
  by_cases hx : x = auxiliaryBasis h i
  · subst x
    have hc := auxiliaryBasis_clean h i
    have hRestrict : auxiliaryBasis h i ∘ Fin.castLEEmb h = i := by
      funext j
      exact Steane.replaceBits_inside (Fin.castLEEmb h) (fun _ => false) i j
    rw [auxiliarySeed, if_pos hc, hRestrict]
    simp
  · rw [auxiliarySeed, Pi.single_eq_of_ne hx]
    split
    · rename_i hc
      have hRestrict : x ∘ Fin.castLEEmb h ≠ i := by
        intro hi
        exact hx ((auxiliaryBasis_of_clean h x hc).symm.trans (congrArg (auxiliaryBasis h) hi))
      exact Pi.single_eq_of_ne hRestrict 1
    · rfl

private theorem cvqcPrivate14_loadX_nil {n : ℕ} (ψ : QState n) : loadX [] (padEnc []) ψ = ψ := by
  unfold loadX
  have hx (j : Fin n) : xmask [] (padEnc []) j = false := rfl
  simp only [hx, Bool.xor_false]

/-- Restricting the input columns of a unitary circuit to clean workspace
preserves the orthonormality of those columns. -/
theorem nativeSeedMatrix_isometry {k n : ℕ} (h : k ≤ n) (C : Layered n) :
    (nativeSeedMatrix h C)ᴴ * nativeSeedMatrix h C = 1 := by
  let step : RoundStep n := ⟨[], C, []⟩
  let U := step.responseMatrix []
  have hEntry (x : Qubits n) (i : Qubits k) :
      nativeSeedMatrix h C x i = U x (auxiliaryBasis h i) := by
    rw [nativeSeedMatrix_apply, auxiliarySeed_single]
    have hRun := congrFun (step.responseMatrix_mulVec [] (Pi.single (auxiliaryBasis h i) 1)) x
    rw [Matrix.mulVec_single_one] at hRun
    change U x (auxiliaryBasis h i) = runLayered C (loadX [] (padEnc []) (Pi.single (auxiliaryBasis h i) 1)) x at hRun
    rw [cvqcPrivate14_loadX_nil] at hRun
    exact hRun.symm
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hEntry]
  have hGram := congrFun (congrFun (step.responseMatrix_unitary []) (auxiliaryBasis h a)) (auxiliaryBasis h b)
  change (Uᴴ * U) (auxiliaryBasis h a) (auxiliaryBasis h b) = _ at hGram
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hGram
  rw [hGram]
  simp only [Matrix.one_apply, (auxiliaryBasis h).injective.eq_iff]

/-- The effect of selecting report rows of a clean-input native circuit. -/
def nativeSeedEffect {k n : ℕ} (h : k ≤ n) (C : Layered n) (accept : Qubits n → Bool) :
    Matrix (Qubits k) (Qubits k) ℂ :=
  let U := reportRows (nativeSeedMatrix h C) accept
  Uᴴ * U

theorem nativeSeedEffect_complement {k n : ℕ} (h : k ≤ n) (C : Layered n) (accept : Qubits n → Bool) :
    nativeSeedEffect h C (fun x => !accept x) = 1 - nativeSeedEffect h C accept := by
  rw [eq_sub_iff_add_eq, ← nativeSeedMatrix_isometry h C]
  ext a b
  simp only [nativeSeedEffect, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, reportRows,
    Matrix.of_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : accept x = true
  · simp [hx]
  · simp [Bool.eq_false_of_not_eq_true hx]

theorem nativeSeedEffect_bounded {k n : ℕ} (h : k ≤ n) (C : Layered n) (accept : Qubits n → Bool) :
    (nativeSeedEffect h C accept).PosSemidef ∧ (1 - nativeSeedEffect h C accept).PosSemidef := by
  rw [← nativeSeedEffect_complement]
  exact ⟨Matrix.posSemidef_conjTranspose_mul_self _, Matrix.posSemidef_conjTranspose_mul_self _⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSmallLargeSoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def sourceParityGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  magicSquareGateBudget B + 2 * B.outW.length

theorem SourceDifferenceHiding.mono {n : ℕ} {S : QFHEScheme} {κ L : ℕ} {first : RoundStep n}
    {prep : Layered n} {a b : ℕ} {η : ℝ} (h : SourceDifferenceHiding S κ L first prep b η)
    (hle : a ≤ b) : SourceDifferenceHiding S κ L first prep a η :=
  fun q hFit u v hu => h q hFit u v (hu.trans hle)

theorem smallLarge_report_check (basis : Basis 9) (a : Qubits 9) (lab raw : Str)
    (h : (smallLarge basis a).acceptsReport lab raw = true) :
    dotBits (fun i => raw.getD i.val false) a = reportBit lab := by
  unfold Trial.acceptsReport at h
  rw [Trial.accepts, Bool.and_eq_true] at h
  have hp := (beq_iff_eq.mp h.2).symm
  change dotBits (fun i : Fin 9 => (raw.take 9).getD i.val false) a = (lab.take 1).getD 0 false at hp
  rw [show (fun i : Fin 9 => (raw.take 9).getD i.val false) = (fun i => raw.getD i.val false) from
    funext (fun i => reportPrefix_getD raw i.val 9 i.isLt)] at hp
  rwa [reportPrefix_getD lab 0 1 (by decide)] at hp

private theorem cvqcPrivate15_smallLarge_self_report_check (W : Axis) (a : Qubits 9) (lab raw : Str)
    (h : (wrapConsistency (smallLarge (.pure W) a) true false).acceptsReport lab raw = true) :
    reportBit raw = reportBit lab := by
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  have hp : raw.take 1 = lab.take 1 := (beq_iff_eq.mp h.2).symm
  have hh := congrArg reportBit hp
  unfold reportBit at hh ⊢
  rwa [reportPrefix_getD raw 0 1 (by decide), reportPrefix_getD lab 0 1 (by decide)] at hh

/-- The small/large consistency leaf and its first marginal compare the
actual one-bit and nine-bit source observables under every hidden question. -/
theorem smallLarge_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (W : Axis) (a : Qubits 9)
    (hLoss : ∀ consistent : Bool, let T := wrapConsistency (smallLarge (.pure W) a) consistent false
      let ψ := runLayered prep (zeroState n)
      bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (sourceParityGateBudget B) η) :
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure W, a))))
    let V := pauliBasisMatrix B W a
    sourceQuestionError S κ L first prep q (U - V) ≤ 16 * ε + 4 * η := by
  let T := smallLarge (.pure W) a
  let C := wrapConsistency T true false
  let ℓ := Question.frameWidth 9
  let c := T.first
  let msg := c.fixedCode ℓ
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first msg ψ
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  let expected (r : R) := reportBit (decodedLabel S κ L ℓ r msg decode)
  let U := smallAnswerMatrix B c
  let V := pauliBasisMatrix B W a
  let misses (q' : Question 9) (pred : Str → Bool) (r : R) :=
    bornWeight ((1 - B.responseEffect q'.code (fun z => decide (pred z = expected r))) *ᵥ φ r)
  have hc : c.jointSize ≤ 3 := by change 0 ≤ 3; decide
  have hLen : msg.length = ℓ := sourceQuestion_frame_length c hc
  have hMissU : (∑ r, misses c reportBit r) ≤ ε := by
    have h := fixedTrial_mismatch_defect_le C S κ L ℓ first B ψ decode
      (fun u v => decide (reportBit v = reportBit u))
      (fun u v h => decide_eq_true (cvqcPrivate15_smallLarge_self_report_check W a u v h))
    change (∑ r : CompiledCHSHRecord S κ L msg.length first.outW.length,
      bornWeight ((1 - B.responseEffect c.code (fun v =>
        decide (reportBit v = reportBit (decodedLabel S κ L msg.length r msg decode)))) *ᵥ
        compiledCHSHFirstState S κ L msg.length first msg ψ r)) ≤ _ at h
    rw [hLen] at h
    exact h.trans (hLoss true)
  have hMissV : (∑ r, misses T.second read r) ≤ ε := by
    have h := fixedTrial_mismatch_defect_le T S κ L ℓ first B ψ decode
      (fun u v => decide (read v = reportBit u))
      (fun u v h => decide_eq_true ((reportMask_parity_eq_dot a v hOut).trans (smallLarge_report_check (.pure W) a u v h)))
    change (∑ r : CompiledCHSHRecord S κ L msg.length first.outW.length,
      bornWeight ((1 - B.responseEffect T.second.code (fun v =>
        decide (read v = reportBit (decodedLabel S κ L msg.length r msg decode)))) *ᵥ
        compiledCHSHFirstState S κ L msg.length first msg ψ r)) ≤ _ at h
    rw [hLen] at h
    exact h.trans (hLoss false)
  have hLocal (r : R) : bornWeight ((U - V) *ᵥ φ r) ≤ 8 * (misses c reportBit r + misses T.second read r) := by
    let s := answerSign (expected r) • φ r
    have hU : bornWeight (U *ᵥ φ r - s) = 4 * misses c reportBit r := B.responseSign_bit_branch_defect _ _ _ _
    have hV : bornWeight (V *ᵥ φ r - s) = 4 * misses T.second read r := B.responseSign_bit_branch_defect _ _ _ _
    have h := bornWeight_sub_le (U *ᵥ φ r - s) (V *ᵥ φ r - s)
    rw [sub_sub_sub_cancel_right, ← Matrix.sub_mulVec, hU, hV] at h
    linarith
  have hMatch : sourceQuestionError S κ L first prep c (U - V) ≤ 16 * ε := by
    have h := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hLocal r
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    change (∑ r, bornWeight ((U - V) *ᵥ φ r)) ≤ _
    linarith
  have hPos : 0 < B.outW.length := by omega
  let u := smallAnswerWord B c hPos
  let v := pauliBasisWord B W a
  have hSizeU : numInstr u ≤ 8 * (n + numInstr B.circ) + 2 := smallAnswerWord_numInstr_le _ _ _
  have hSizeV : numInstr v ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hSize : numInstr u + numInstr v ≤ sourceParityGateBudget B := by
    unfold sourceParityGateBudget magicSquareGateBudget
    omega
  let pair : Bool → Question 9 := fun j => if j then c else q
  have hp (j : Bool) : (pair j).jointSize ≤ 3 := by cases j <;> assumption
  have hSwitch := hHide pair hp u v hSize
  have hEq (q' : Question 9) : encryptedDifferenceMass S κ L ℓ first prep u v (q'.fixedCode ℓ) =
      sourceQuestionError S κ L first prep q' (U - V) := by
    have hu (z : QState n) : runLayered u z = U *ᵥ z := smallAnswerWord_run _ _ _ _
    have hv (z : QState n) : runLayered v z = V *ᵥ z := pauliBasisWord_run _ _ _ _
    simp only [framedDifferenceMass_eq, hu, hv, ← Matrix.sub_mulVec, sourceQuestionError]
    rfl
  change |encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep u v (c.fixedCode ℓ)| ≤ 4 * η at hSwitch
  rw [hEq, hEq] at hSwitch
  change sourceQuestionError S κ L first prep q (U - V) ≤ _
  linarith [(abs_le.mp hSwitch).2]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestFirstRun


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution NativeRoundSerializer
open NativeFiniteChoice
open scoped Classical

noncomputable section

private theorem cvqcPrivate16_alice_aux_wire (cap : ℕ) (i : Fin 11) :
    alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) (Fin.castLEEmb (by decide) i)) =
      Fin.castLEEmb (Nat.le_add_right 11 _) i := by
  let j := bodyWire secondBodyWidth (questionWires cap) (Fin.castLEEmb (by decide) i)
  have h : questionWires cap ≤ j.val ∧ j.val < questionWires cap + 11 := by
    change questionWires cap ≤ questionWires cap + i.val ∧ questionWires cap + i.val < questionWires cap + 11
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  change (if hi : questionWires cap ≤ j.val ∧ j.val < questionWires cap + 11 then
    Fin.castLEEmb (Nat.le_add_right 11 _) ⟨j.val - questionWires cap, _⟩ else Fin.natAdd 11 j) = _
  rw [dif_pos h]
  apply Fin.ext
  exact Nat.add_sub_cancel_left ..

private theorem cvqcPrivate16_alice_fresh_number (cap : ℕ) (i : Fin (secondCoreWidth cap))
    (h : ¬ (questionWires cap ≤ i.val ∧ i.val < questionWires cap + 11)) :
    11 ≤ (alicePlacement cap i).val := by
  have he : alicePlacement cap i = Fin.natAdd 11 i := dif_neg h
  rw [he]
  change 11 ≤ 11 + i.val
  omega

private theorem cvqcPrivate16_alice_selector_fresh (cap : ℕ) (i : Fin (questionWires cap)) :
    11 ≤ (alicePlacement cap (selectorWire secondBodyWidth (questionWires cap) i)).val := by
  apply cvqcPrivate16_alice_fresh_number
  intro h
  have h₁ : questionWires cap ≤ i.val := h.1
  omega

private theorem cvqcPrivate16_alice_scratch_fresh (cap : ℕ) (i : Fin (questionWires cap)) :
    11 ≤ (alicePlacement cap (cleanWire secondBodyWidth (questionWires cap) i)).val := by
  apply cvqcPrivate16_alice_fresh_number
  intro h
  have h₂ : questionWires cap + 22 + i.val < questionWires cap + 11 := h.2
  omega

private theorem cvqcPrivate16_alice_body_fresh (cap : ℕ) (i : Fin secondBodyWidth) (hi : 11 ≤ i.val) :
    11 ≤ (alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) i)).val := by
  apply cvqcPrivate16_alice_fresh_number
  intro h
  have h₂ : questionWires cap + i.val < questionWires cap + 11 := h.2
  omega

private theorem cvqcPrivate16_initializedFiber (cap : ℕ) (ψ : QState 11) (x : Qubits (aliceWidth cap))
    (hOutside : ∀ j, (¬∃ i, alicePlacement cap i = j) → x j = false) :
    (fun y => auxiliarySeed (Nat.le_add_right 11 _) ψ (Steane.replaceBits (alicePlacement cap) x y)) =
      freshSecondState cap (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ) := by
  funext y
  let e := alicePlacement cap
  let n := secondBodyWidth
  let k := questionWires cap
  let z := Steane.replaceBits e x y
  let a := selectorWire n k
  let b := bodyWire n k
  let c := cleanWire n k
  have hInit : (∀ j : Fin (aliceWidth cap), 11 ≤ j.val → z j = false) ↔
      (∀ i, y (c i) = false) ∧ (y ∘ a = fun _ => false) ∧ (∀ i, 11 ≤ i.val → y (b i) = false) := by
    constructor
    · intro hz
      refine ⟨fun i => ?_, funext fun i => ?_, fun i hi => ?_⟩
      · exact (Steane.replaceBits_inside e x y (c i)).symm.trans
          (hz _ (cvqcPrivate16_alice_scratch_fresh cap i))
      · exact (Steane.replaceBits_inside e x y (a i)).symm.trans
          (hz _ (cvqcPrivate16_alice_selector_fresh cap i))
      · exact (Steane.replaceBits_inside e x y (b i)).symm.trans
          (hz _ (cvqcPrivate16_alice_body_fresh cap i hi))
    · rintro ⟨hc, ha, hb⟩ j hj
      by_cases h : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := h
        change Steane.replaceBits e x y (e i) = false
        rw [Steane.replaceBits_inside]
        rcases selector_body_clean_cover n k i with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [← ht]
          exact congrFun ha t
        · rw [← ht]
          apply hb
          by_contra hn
          have hl : t.val < 11 := by omega
          let s : Fin 11 := ⟨t.val, hl⟩
          have hT : Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth) s = t := Fin.ext rfl
          have hEq : e i = Fin.castLEEmb (Nat.le_add_right 11 _) s := by
            rw [← ht, ← hT]
            exact cvqcPrivate16_alice_aux_wire cap s
          change 11 ≤ (e i).val at hj
          rw [hEq] at hj
          change 11 ≤ t.val at hj
          omega
        · rw [← ht]
          exact hc t
      · exact (Steane.replaceBits_outside _ _ _ _ h).trans (hOutside j h)
  have hAux :
      z ∘ Fin.castLEEmb (Nat.le_add_right 11 _) = (y ∘ b) ∘ Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth) := by
    funext i
    change z (Fin.castLEEmb (Nat.le_add_right 11 _) i) = y (b (Fin.castLEEmb (by decide) i))
    rw [← cvqcPrivate16_alice_aux_wire cap i]
    exact Steane.replaceBits_inside _ _ _ _
  change auxiliarySeed (Nat.le_add_right 11 _) ψ z =
    state k (blankLabels k (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ)) y
  rw [state_apply]
  unfold auxiliarySeed blankLabels
  change (if ∀ j : Fin (aliceWidth cap), 11 ≤ j.val → z j = false then
    ψ (z ∘ Fin.castLEEmb (Nat.le_add_right 11 _)) else 0) = _
  rw [hAux]
  simp only [ite_apply]
  let v := ψ ((y ∘ b) ∘ Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth))
  change
    (if ∀ j : Fin (aliceWidth cap), 11 ≤ j.val → z j = false then v else 0) =
    (if ∀ i, y (c i) = false then
      if y ∘ a = (fun _ => false) then
        if ∀ i : Fin n, 11 ≤ i.val → y (b i) = false then v else 0
      else 0
    else 0)
  by_cases hc : ∀ i, y (c i) = false
  · by_cases ha : y ∘ a = (fun _ => false)
    · rw [if_pos hc, if_pos ha]
      exact if_congr (hInit.trans (by tauto)) rfl rfl
    · rw [if_pos hc, if_neg ha, if_neg (fun h => ha (hInit.mp h).2.1)]
  · rw [if_neg hc, if_neg (fun h => hc (hInit.mp h).1)]

/-- The actual fixed classical-output circuit applies Alice's transposed
measurement to the literal first plaintext on the EPR joint input. -/
theorem aliceIdeal_run (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ cap)
    (hQuestion : 2 * q.code.length + 1 ≤ frame)
    {r : ℕ} (ψ : JVec 11 r) (x : Qubits (aliceWidth cap)) (ref : Qubits r)
    (hOutside : ∀ j, (¬∃ i, alicePlacement cap i = j) → x j = false) :
    let C := aliceCircuit cap frame hFrame
    let body := auxiliarySeed (by decide : 11 ≤ secondBodyWidth) (fun y => ψ (y, ref))
    liftRun C.circ (initIdeal C (q.fixedCode frame) ψ) (x, ref) =
      state (questionWires cap) (fun a => if a = paddedBank cap q.code then
        fun y => star (runLayered (questionCircuit secondLayout q hAnswer) (fun z => star (body z)) y)
        else 0) (x ∘ alicePlacement cap) := by
  let C := aliceCircuit cap frame hFrame
  let e := alicePlacement cap
  let msg := q.fixedCode frame
  let select := selectorWire secondBodyWidth (questionWires cap)
  let first := (Fin.castLEEmb hFrame).trans select
  let body := auxiliarySeed (by decide : 11 ≤ secondBodyWidth) (fun y => ψ (y, ref))
  let seed := auxiliarySeed (Nat.le_add_right 11 (secondCoreWidth cap)) (fun y => ψ (y, ref))
  have hIn : C.inW = (List.ofFn first).map e := by
    rw [List.map_ofFn]
    rfl
  have hLoad : (fun w => initIdeal C msg ψ (w, ref)) = loadX C.inW msg seed :=
    initIdeal_eq_loadX C (aliceCircuit_valid cap frame hFrame) msg ψ ref
  have hLen : msg.length ≤ frame := (q.fixedCode_length frame hQuestion).le
  have hNative : (fun y => seed (Steane.replaceBits e x y)) = freshSecondState cap body :=
    cvqcPrivate16_initializedFiber cap (fun y => ψ (y, ref)) x hOutside
  change runLayered C.circ (fun w => initIdeal C msg ψ (w, ref)) x = _
  rw [hLoad, hIn]
  change runLayered (singletonLayers (Steane.embedCircuit e (conjugateNativeCircuit (honestSecondStep cap).circ)))
    (loadX ((List.ofFn first).map e) msg seed) x = _
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded, hNative, loadX_prefix select hFrame msg hLen]
  exact congrFun (aliceNative_run cap frame q hAnswer hCode body) (x ∘ e)

/-- The idle ambient wires outside the placed Alice dispatcher remain zero. -/
theorem aliceIdeal_off_placement (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) {r : ℕ} (ψ : JVec 11 r) (x : Qubits (aliceWidth cap)) (ref : Qubits r)
    (j : Fin (aliceWidth cap)) (hj : ¬∃ i, alicePlacement cap i = j) (hx : x j = true) :
    let C := aliceCircuit cap frame hFrame
    liftRun C.circ (initIdeal C (q.fixedCode frame) ψ) (x, ref) = 0 := by
  let C := aliceCircuit cap frame hFrame
  let e := alicePlacement cap
  let msg := q.fixedCode frame
  let first := (Fin.castLEEmb hFrame).trans (selectorWire secondBodyWidth (questionWires cap))
  let seed := auxiliarySeed (Nat.le_add_right 11 (secondCoreWidth cap)) (fun y => ψ (y, ref))
  have hIn : C.inW = (List.ofFn first).map e := by
    rw [List.map_ofFn]
    rfl
  have hLoad : (fun w => initIdeal C msg ψ (w, ref)) = loadX C.inW msg seed :=
    initIdeal_eq_loadX C (aliceCircuit_valid cap frame hFrame) msg ψ ref
  have hJ : 11 ≤ j.val := by
    by_contra h
    let d : Fin 11 := ⟨j.val, by omega⟩
    exact hj ⟨bodyWire secondBodyWidth (questionWires cap) (Fin.castLEEmb (by decide) d),
      (cvqcPrivate16_alice_aux_wire cap d).trans (Fin.ext rfl)⟩
  have hZero : (fun y => seed (Steane.replaceBits e x y)) = 0 := by
    funext y
    apply if_neg
    intro h
    have he := h j hJ
    rw [Steane.replaceBits_outside _ _ _ _ hj, hx] at he
    exact Bool.noConfusion he
  change runLayered C.circ (fun w => initIdeal C msg ψ (w, ref)) x = _
  rw [hLoad, hIn]
  change runLayered (singletonLayers (Steane.embedCircuit e (conjugateNativeCircuit (honestSecondStep cap).circ)))
    (loadX ((List.ofFn first).map e) msg seed) x = _
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded, hZero]
  change runLayered _ (fun _ => 0) _ = 0
  rw [Steane.runLayered_zero]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNIdealReportMass


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable section

private theorem cvqcPrivate17_gram_slice {k : ℕ} {B : Type*} [Fintype B]
    (T : Matrix B (Qubits k) ℂ) (f : QState k) :
    (∑ u, ∑ v, star (f u) * (Tᴴ * T) u v * f v) = ∑ b, ((‖(T *ᵥ f) b‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = star f ⬝ᵥ ((Tᴴ * T) *ᵥ f) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    _ = star (T *ᵥ f) ⬝ᵥ (T *ᵥ f) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    _ = _ := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.star_apply]
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem expR_gram {n k : ℕ} {B : Type*} [Fintype B] (T : Matrix B (Qubits k) ℂ)
    (ψ : JVec n k) :
    expR ψ (Tᴴ * T) = ∑ a, ∑ b, ‖(T *ᵥ (fun i => ψ (a, i))) b‖ ^ 2 := by
  unfold expR
  simp_rw [cvqcPrivate17_gram_slice T]
  simp only [Complex.re_sum, Complex.ofReal_re]

theorem reportRows_mulVec {I O : Type*} [Fintype I] (U : Matrix O I ℂ)
    (accept : O → Bool) (f : I → ℂ) (x : O) :
    (reportRows U accept *ᵥ f) x = if accept x then (U *ᵥ f) x else 0 := by
  cases h : accept x <;> simp [reportRows, Matrix.mulVec, dotProduct, h]

/-- Present the ideal CQ test as a literal joint outcome probability, with one
clean-workspace native response on the reference register. The verifier may
choose its Boolean predicate based on the first plaintext report. -/
theorem idealTest_nativeSeedEffect {k m : ℕ} (C : COCircuit) (msg : Str) (ψ : JVec C.k k)
    (h : k ≤ m) (B : Layered m) (accept : Str → Qubits m → Bool) :
    idealTest C msg ψ (fun report => nativeSeedEffect h B (accept report)) =
      ∑ x : Qubits C.N, ∑ b : Qubits m,
        if accept (List.ofFn fun j => x (C.outW.get j)) b then
          ‖runLayered B (auxiliarySeed h (fun i => liftRun C.circ (initIdeal C msg ψ) (x, i))) b‖ ^ 2
        else 0 := by
  let φ := liftRun C.circ (initIdeal C msg ψ)
  let U := nativeSeedMatrix h B
  let read (x : Qubits C.N) : Qubits C.outW.length := fun j => x (C.outW.get j)
  have hTerm (a : Qubits C.outW.length) :
      expR (jproject C.outW a φ) (nativeSeedEffect h B (accept (List.ofFn a))) =
        ∑ x : Qubits C.N, ∑ b : Qubits m, if a = read x then
          if accept (List.ofFn a) b then ‖(U *ᵥ (fun i => φ (x, i))) b‖ ^ 2 else 0
        else 0 := by
    rw [nativeSeedEffect, expR_gram]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
    rw [reportRows_mulVec]
    by_cases hax : a = read x
    · have hReport : ∀ j : Fin C.outW.length, x (C.outW.get j) = a j :=
        fun j => congrFun hax.symm j
      have hProject : (fun i => jproject C.outW a φ (x, i)) = (fun i => φ (x, i)) := by
        funext i
        exact if_pos hReport
      rw [if_pos hax, hProject]
      split <;> simp [U]
    · have hReport : ¬ ∀ j : Fin C.outW.length, x (C.outW.get j) = a j :=
        fun hRead => hax (funext hRead).symm
      have hProject : (fun i => jproject C.outW a φ (x, i)) = 0 := by
        funext i
        exact if_neg hReport
      rw [if_neg hax, hProject, Matrix.mulVec_zero]
      split <;> simp
  change (∑ a : Qubits C.outW.length,
    expR (jproject C.outW a φ) (nativeSeedEffect h B (accept (List.ofFn a)))) = _
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [nativeSeedMatrix_mulVec]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceSwitching


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Express the native conditioned switching estimate as a right
multiplication of the matrix defect evaluated on the literal source state. -/
theorem sourceQuestionError_native_switching {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep u v : Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ z, runLayered u z - runLayered v z = D *ᵥ z)
    (q qMatch : Question 9) (hFit : q.jointSize ≤ 3) (hMatchFit : qMatch.jointSize ≤ 3)
    (msg : Str) (mask : List (Fin B.outW.length)) (budget : ℕ) (ε η : ℝ)
    (expected : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length → Bool)
    (hDefect :
      let ℓ := Question.frameWidth 9
      let read := parityReport (mask.map Fin.val)
      (∑ r, bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = expected r))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first (qMatch.fixedCode ℓ) (runLayered prep (zeroState n)) r)) ≤ ε)
    (hSize : numInstr u + numInstr v + 2 * numInstr (B.nativeParityReflection msg mask) ≤ budget)
    (hHide : SourceDifferenceHiding S κ L first prep budget η) :
    sourceQuestionError S κ L first prep q (D * B.responseSign msg (parityReport (mask.map Fin.val))) ≤
      2 * sourceQuestionError S κ L first prep q D + 32 * ε + 12 * η := by
  let ℓ := Question.frameWidth 9
  let U := B.responseSign msg (parityReport (mask.map Fin.val))
  let w := B.nativeParityReflection msg mask
  let pair : Bool → Question 9 := fun b => if b then qMatch else q
  have hPairs (b : Bool) : (pair b).jointSize ≤ 3 := by cases b <;> assumption
  have hBare : numInstr u + numInstr v ≤ budget := by omega
  have hApp (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hFull : numInstr (w ++ u) + numInstr (w ++ v) ≤ budget := by
    rw [hApp, hApp]
    change numInstr u + numInstr v + 2 * numInstr w ≤ budget at hSize
    omega
  have h := encryptedDifferenceMass_switching_of_hiding S κ L ℓ first B prep u v
    (q.fixedCode ℓ) (qMatch.fixedCode ℓ) msg mask expected ε η hDefect
    (hHide pair hPairs u v hBare) (hHide pair hPairs (w ++ u) (w ++ v) hFull)
  change encryptedDifferenceMass S κ L ℓ first prep (w ++ u) (w ++ v) (q.fixedCode ℓ) ≤
    2 * encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) + 32 * ε + 12 * η at h
  have hr (a b : Layered n) (ψ : QState n) : runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) :=
    List.foldl_append
  have hw (ψ : QState n) : runLayered w ψ = U *ᵥ ψ := B.nativeParityReflection_run _ _ _
  simp only [framedDifferenceMass_eq, hr, hw, hD, Matrix.mulVec_mulVec] at h
  exact h

/-- The large-output marginal of Protocol 6 supplies the matching bound for
right insertion of any indicated parity of the actual nine-bit report. -/
theorem pureParity_marginal_loss {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (W : Axis) (a : Qubits 9) (hOut : 9 ≤ B.outW.length) :
    let ℓ := Question.frameWidth 9
    let C := wrapConsistency (smallLarge (.pure W) a) true true
    let q := C.first.fixedCode ℓ
    let ψ := runLayered prep (zeroState n)
    let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
    let expected (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
      dotBits (fun i => (decodedLabel S κ L ℓ r q decode).getD i.val false) a
    (∑ r, bornWeight ((1 - B.responseEffect C.second.code (fun z => decide (read z = expected r))) *ᵥ
      compiledCHSHFirstState S κ L ℓ first q ψ r)) ≤
      bornWeight ψ - (C.questionSet ℓ decode).testScore S κ L first B ψ := by
  let ℓ := Question.frameWidth 9
  let C := wrapConsistency (smallLarge (.pure W) a) true true
  let q := C.first.fixedCode ℓ
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  let labelParity (lab : Str) := dotBits (fun i => lab.getD i.val false) a
  let ψ := runLayered prep (zeroState n)
  have hAccept (lab raw : Str) (h : C.acceptsReport lab raw = true) : read raw = labelParity lab := by
    unfold Trial.acceptsReport at h
    rw [show C = wrapConsistency (smallLarge (.pure W) a) true true from rfl,
      wrapConsistency_check, Bool.and_eq_true] at h
    have he : raw.take 9 = lab.take 9 := (beq_iff_eq.mp h.2).symm
    have hc (i : Fin 9) : raw.getD i.val false = lab.getD i.val false :=
      (reportPrefix_getD raw i.val 9 i.isLt).symm.trans
        ((congrArg (fun r : Str => r.getD i.val false) he).trans (reportPrefix_getD lab i.val 9 i.isLt))
    change parityReport ((reportMask (w := B.outW.length) a).map Fin.val) raw = _
    rw [reportMask_parity_eq_dot a raw hOut, show (fun i : Fin 9 => raw.getD i.val false) =
      fun i => lab.getD i.val false from funext hc]
  have h := fixedTrial_mismatch_defect_le C S κ L ℓ first B ψ decode (fun lab raw => decide (read raw = labelParity lab))
    (fun lab raw ha => decide_eq_true (hAccept lab raw ha))
  have hLen : q.length = ℓ := sourceQuestion_frame_length C.first (by change 0 ≤ 3; decide)
  dsimp only [fixedFirstState] at h
  rw [hLen] at h
  exact h

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNIdealSourceTest


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval NativeFiniteChoice
open scoped Matrix Classical ComplexOrder

noncomputable section

private def cvqcPrivate19_aliceBody (cap : ℕ) : Fin secondBodyWidth ↪ Fin (aliceWidth cap) :=
  (bodyWire secondBodyWidth (questionWires cap)).trans (alicePlacement cap)

private def cvqcPrivate19_selectorBasis (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth) : Qubits (secondCoreWidth cap) :=
  Steane.replaceBits (bodyWire secondBodyWidth (questionWires cap))
    (Steane.replaceBits (selectorWire secondBodyWidth (questionWires cap)) (fun _ => false)
      (BoundedStackExecution.paddedBank cap q.code)) a

/-- Place one surviving Alice output sector in the full circuit basis.
The label is fixed by the public question and all workspace outside the
computational body is zero. -/
def aliceOutputBasis (cap : ℕ) (q : Question 9) : Qubits secondBodyWidth ↪ Qubits (aliceWidth cap) where
  toFun a := Steane.replaceBits (alicePlacement cap) (fun _ => false)
    (cvqcPrivate19_selectorBasis cap q a)
  inj' a b hab := by
    funext i
    have he := congrFun hab (cvqcPrivate19_aliceBody cap i)
    change Steane.replaceBits _ _ _ (alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) i)) =
      Steane.replaceBits _ _ _ (alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) i)) at he
    simpa only [Steane.replaceBits_inside, cvqcPrivate19_selectorBasis] using he

private theorem cvqcPrivate19_aliceOutputBasis_body (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth) :
    aliceOutputBasis cap q a ∘ cvqcPrivate19_aliceBody cap = a := by
  funext i
  change Steane.replaceBits (alicePlacement cap) (fun _ => false) (cvqcPrivate19_selectorBasis cap q a)
    (alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) i)) = a i
  rw [Steane.replaceBits_inside, cvqcPrivate19_selectorBasis, Steane.replaceBits_inside]

private theorem cvqcPrivate19_aliceOutputBasis_selector (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth) :
    aliceOutputBasis cap q a ∘ (selectorWire secondBodyWidth (questionWires cap)).trans (alicePlacement cap) =
      BoundedStackExecution.paddedBank cap q.code := by
  funext i
  let k := questionWires cap
  let z := selectorWire secondBodyWidth k i
  change Steane.replaceBits (alicePlacement cap) (fun _ => false) (cvqcPrivate19_selectorBasis cap q a)
    (alicePlacement cap z) = _
  rw [Steane.replaceBits_inside, cvqcPrivate19_selectorBasis, Steane.replaceBits_outside, Steane.replaceBits_inside]
  rintro ⟨j, hj⟩
  have hv := congrArg Fin.val hj
  change k + j.val = i.val at hv
  have hi := i.isLt
  omega

private theorem cvqcPrivate19_aliceOutputBasis_clean (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth) (i : Fin (questionWires cap)) :
    aliceOutputBasis cap q a (alicePlacement cap (cleanWire secondBodyWidth (questionWires cap) i)) = false := by
  let k := questionWires cap
  let z := cleanWire secondBodyWidth k i
  change Steane.replaceBits (alicePlacement cap) (fun _ => false) (cvqcPrivate19_selectorBasis cap q a)
    (alicePlacement cap z) = _
  rw [Steane.replaceBits_inside, cvqcPrivate19_selectorBasis, Steane.replaceBits_outside, Steane.replaceBits_outside]
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change j.val = k + secondBodyWidth + i.val at hv
    have hi := j.isLt
    omega
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change k + j.val = k + secondBodyWidth + i.val at hv
    have hj := j.isLt
    omega

private theorem cvqcPrivate19_aliceOutputBasis_off (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth)
    (i : Fin (aliceWidth cap)) (hi : ¬∃ j, alicePlacement cap j = i) :
    aliceOutputBasis cap q a i = false :=
  Steane.replaceBits_outside (alicePlacement cap) (fun _ => false) (cvqcPrivate19_selectorBasis cap q a) i hi

private theorem cvqcPrivate19_aliceOutputBasis_characterize (cap : ℕ) (q : Question 9) (x : Qubits (aliceWidth cap))
    (hOutside : ∀ i, (¬∃ j, alicePlacement cap j = i) → x i = false)
    (hClean : ∀ i, x (alicePlacement cap (cleanWire secondBodyWidth (questionWires cap) i)) = false)
    (hSelector : x ∘ (selectorWire secondBodyWidth (questionWires cap)).trans (alicePlacement cap) =
      BoundedStackExecution.paddedBank cap q.code) :
    aliceOutputBasis cap q (x ∘ cvqcPrivate19_aliceBody cap) = x := by
  funext i
  by_cases hi : ∃ j, alicePlacement cap j = i
  · obtain ⟨j, rfl⟩ := hi
    rcases selector_body_clean_cover secondBodyWidth (questionWires cap) j with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]
      exact (congrFun (cvqcPrivate19_aliceOutputBasis_selector cap q (x ∘ cvqcPrivate19_aliceBody cap)) u).trans (congrFun hSelector u).symm
    · rw [← hu]
      exact congrFun (cvqcPrivate19_aliceOutputBasis_body cap q (x ∘ cvqcPrivate19_aliceBody cap)) u
    · rw [← hu, cvqcPrivate19_aliceOutputBasis_clean, hClean]
  · rw [cvqcPrivate19_aliceOutputBasis_off _ _ _ _ hi, hOutside i hi]

private theorem cvqcPrivate19_aliceIdeal_body_run (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ cap)
    (hf : 2 * q.code.length + 1 ≤ frame) (a : Qubits secondBodyWidth)
    (ψ : JVec 11 11) (ref : Qubits 11) :
    let C := aliceCircuit cap frame hFrame
    liftRun C.circ (initIdeal C (q.fixedCode frame) ψ) (aliceOutputBasis cap q a, ref) =
      runLayered (conjugateNativeCircuit (questionCircuit secondLayout q ha))
        (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) (fun j => ψ (j, ref))) a := by
  let x := aliceOutputBasis cap q a
  have h := aliceIdeal_run cap frame hFrame q ha hc hf ψ x ref (cvqcPrivate19_aliceOutputBasis_off cap q a)
  dsimp only at h
  rw [state_apply] at h
  have hClean : ∀ i, (x ∘ alicePlacement cap) (cleanWire secondBodyWidth (questionWires cap) i) = false :=
    cvqcPrivate19_aliceOutputBasis_clean cap q a
  have hSel : (x ∘ alicePlacement cap) ∘ selectorWire secondBodyWidth (questionWires cap) =
      BoundedStackExecution.paddedBank cap q.code := cvqcPrivate19_aliceOutputBasis_selector cap q a
  have hBody : (x ∘ alicePlacement cap) ∘ bodyWire secondBodyWidth (questionWires cap) = a :=
    cvqcPrivate19_aliceOutputBasis_body cap q a
  rw [if_pos hClean, hSel, if_pos rfl, hBody] at h
  let ψₐ := auxiliarySeed (by decide : 11 ≤ secondBodyWidth) (fun j => ψ (j, ref))
  have hConj := congrFun (conjugateNativeCircuit_run (questionCircuit secondLayout q ha) (fun z => star (ψₐ z))) a
  simp only [star_star] at hConj
  exact h.trans hConj.symm

private theorem cvqcPrivate19_aliceIdeal_outside_body (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ cap)
    (hf : 2 * q.code.length + 1 ≤ frame) (x : Qubits (aliceWidth cap))
    (hx : x ∉ Set.range (aliceOutputBasis cap q)) (ψ : JVec 11 11) (ref : Qubits 11) :
    let C := aliceCircuit cap frame hFrame
    liftRun C.circ (initIdeal C (q.fixedCode frame) ψ) (x, ref) = 0 := by
  by_cases hOutside : ∀ i, (¬∃ j, alicePlacement cap j = i) → x i = false
  · have h := aliceIdeal_run cap frame hFrame q ha hc hf ψ x ref hOutside
    dsimp only at h
    rw [state_apply] at h
    by_cases hClean : ∀ i, (x ∘ alicePlacement cap) (cleanWire secondBodyWidth (questionWires cap) i) = false
    · rw [if_pos hClean] at h
      have hSel : (x ∘ alicePlacement cap) ∘ selectorWire secondBodyWidth (questionWires cap) ≠
          BoundedStackExecution.paddedBank cap q.code :=
        fun hs => hx ⟨x ∘ cvqcPrivate19_aliceBody cap, cvqcPrivate19_aliceOutputBasis_characterize cap q x hOutside hClean hs⟩
      rw [if_neg hSel] at h
      exact h
    · rwa [if_neg hClean] at h
  · push Not at hOutside
    obtain ⟨i, hi, hx⟩ := hOutside
    exact aliceIdeal_off_placement cap frame hFrame q ψ x ref i (not_exists.mpr hi)
      (Bool.eq_true_of_not_eq_false hx)

/-- The report from a twenty-two-wire measurement body consists of the
nine outcomes in physical order. -/
def bodyReport (a : Qubits secondBodyWidth) : Str := List.ofFn (a ∘ secondLayout.report)

private theorem cvqcPrivate19_aliceOutput_report (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (a : Qubits secondBodyWidth) :
    List.ofFn (fun j => aliceOutputBasis cap q a ((aliceCircuit cap frame hFrame).outW.get j)) = bodyReport a := by
  unfold bodyReport
  let outW := List.ofFn (aliceReport cap)
  let x := aliceOutputBasis cap q a
  change (List.ofFn fun j => x (outW.get j)) = _
  calc
    _ = (List.ofFn outW.get).map x := (List.map_ofFn ..).symm
    _ = outW.map x := congrArg (List.map x) (List.ofFn_get outW)
    _ = _ := by
      change (List.ofFn (aliceReport cap)).map x = _
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun j => congrFun (cvqcPrivate19_aliceOutputBasis_body cap q a) (secondLayout.report j))

/-- The fixed source circuit, under the exact QFHE ideal semantics, and the
native Bob response have the joint weight given by their small EPR overlap. -/
theorem aliceIdeal_nativeSeed (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ cap)
    (hf : 2 * q.code.length + 1 ≤ frame) (B : Layered secondBodyWidth)
    (accept : Str → Qubits secondBodyWidth → Bool) :
    let C := aliceCircuit cap frame hFrame
    let hk : 11 ≤ secondBodyWidth := by decide
    let U := nativeSeedMatrix hk (questionCircuit secondLayout q ha)
    let V := nativeSeedMatrix hk B
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
    idealTest C (q.fixedCode frame) (sourceEPR 11) (fun u => nativeSeedEffect hk B (accept u)) =
      ∑ a : Qubits secondBodyWidth, ∑ b : Qubits secondBodyWidth,
        if accept (bodyReport a) b then ‖eprOutput c U V b a‖ ^ 2 else 0 := by
  dsimp only
  rw [idealTest_nativeSeedEffect (aliceCircuit cap frame hFrame) (q.fixedCode frame) (sourceEPR 11)
    (by decide : 11 ≤ secondBodyWidth) B accept]
  let e := aliceOutputBasis cap q
  let C := aliceCircuit cap frame hFrame
  let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR 11))
  let hk : 11 ≤ secondBodyWidth := by decide
  let f (x : Qubits (aliceWidth cap)) := ∑ b : Qubits secondBodyWidth,
    if accept (List.ofFn fun j => x (C.outW.get j)) b then
      ‖runLayered B (auxiliarySeed hk (fun i => φ (x, i))) b‖ ^ 2 else 0
  let image := Finset.univ.map e
  have hSum : (∑ x ∈ image, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    have hNot : x ∉ Set.range e := by
      rintro ⟨a, rfl⟩
      exact hx (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    have hφ : (fun i => φ (x, i)) = 0 := by
      funext i
      exact cvqcPrivate19_aliceIdeal_outside_body cap frame hFrame q ha hc hf x hNot (sourceEPR 11) i
    unfold f
    rw [hφ, ← nativeSeedMatrix_mulVec, Matrix.mulVec_zero]
    apply Finset.sum_eq_zero
    intro b _
    split <;> simp
  change (∑ x, f x) = _
  rw [← hSum, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [cvqcPrivate19_aliceOutput_report cap frame hFrame q a]
  have hφ : (fun i => φ (e a, i)) = fun i =>
      runLayered (conjugateNativeCircuit (questionCircuit secondLayout q ha))
        (auxiliarySeed hk (fun j => sourceEPR 11 (j, i))) a :=
    funext (cvqcPrivate19_aliceIdeal_body_run cap frame hFrame q ha hc hf a (sourceEPR 11))
  rw [hφ]
  rw [nativeEPR_run hk hk]

/-- Both test and preparation use this ordered classical-output circuit. -/
def sourceCircuit : COCircuit :=
  aliceCircuit questionCap (Question.frameWidth 9) (by
    change questionCap ≤ 2 * questionCap
    omega)

theorem sourceCircuit_valid : sourceCircuit.Valid :=
  aliceCircuit_valid _ _ _

/-- Bob's second response is a valid reference-register effect for every
possible decrypted first report. -/
def sourceReferenceEffect (t : Trial 9) (h : t.WithinFrame) (u : Str) :
    Matrix (Qubits 11) (Qubits 11) ℂ :=
  nativeSeedEffect (by decide : 11 ≤ secondBodyWidth)
    (questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1)
    (fun b => t.acceptsReport u (bodyReport b))

theorem sourceReferenceEffect_bounded (t : Trial 9) (h : t.WithinFrame) (u : Str) :
    (sourceReferenceEffect t h u).PosSemidef ∧ (1 - sourceReferenceEffect t h u).PosSemidef :=
  nativeSeedEffect_bounded _ _ _

/-- The paper's two-sided ideal test evaluated on the concrete native
instruments, with both plaintext reports clipped by the trial's public sizes. -/
def idealSourceTrialScore (t : Trial 9) (h : t.WithinFrame) : ℝ :=
  let hk : 11 ≤ secondBodyWidth := by decide
  let a := nativeSeedMatrix hk (questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1)
  let b := nativeSeedMatrix hk (questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c a b y x‖ ^ 2 else 0

theorem sourceIdealTest_eq (t : Trial 9) (h : t.WithinFrame) :
    idealTest sourceCircuit (t.first.fixedCode (Question.frameWidth 9)) (sourceEPR 11)
      (sourceReferenceEffect t h) = idealSourceTrialScore t h :=
  aliceIdeal_nativeSeed _ _ _ t.first (secondQuestion_fits _ h.1).1 (secondQuestion_fits _ h.1).2
    (t.first.code_fits_of_jointSize h.1) _ _

/-- QFHE correctness transfers every concrete ideal source test to its
homomorphic CQ experiment, including the exact second measurement effect. -/
theorem sourceRealTest_close (S : QFHEScheme) (κ L : ℕ) (σ ε : ℝ)
    (hCorrect : S.CorrectWithin κ L σ ε) (hDepth : depth sourceCircuit.circ ≤ L)
    (hSize : (sourceCircuit.size : ℝ) ≤ σ) (t : Trial 9) (h : t.WithinFrame) :
    |S.realTest κ L sourceCircuit (t.first.fixedCode (Question.frameWidth 9)) (sourceEPR 11)
      (sourceReferenceEffect t h) - idealSourceTrialScore t h| ≤ ε := by
  have hMsg : (t.first.fixedCode (Question.frameWidth 9)).length = sourceCircuit.inW.length := by
    rw [t.first.fixedCode_length _ (t.first.code_fits_of_jointSize h.1)]
    exact (aliceCircuit_input_length _ _ _).symm
  rw [← sourceIdealTest_eq t h]
  exact hCorrect sourceCircuit sourceCircuit_valid hDepth hSize _ hMsg 11 (sourceEPR 11)
    (sourceEPR_normalized 11) _ (sourceReferenceEffect_bounded t h)

/-- The unnormalized reference state of the fixed honest first circuit,
conditioned on a particular full plaintext report. -/
def aliceReportDensity (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (y : Str) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  let C := aliceCircuit cap frame hFrame
  let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR 11))
  Matrix.of fun i j => ∑ x : Qubits C.N,
    if List.ofFn (fun k => x (C.outW.get k)) = y then φ (x, i) * star (φ (x, j)) else 0

/-- The physical first report steers to its exact effect on the retained
EPR bank, with the original subnormalized branch mass. -/
theorem aliceReportDensity_eq (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ cap)
    (hf : 2 * q.code.length + 1 ≤ frame) (y : Str) :
    aliceReportDensity cap frame hFrame q y =
      ((2 : ℂ)⁻¹ ^ 11) • nativeSeedEffect (by decide : 11 ≤ secondBodyWidth)
        (questionCircuit secondLayout q ha)
        (fun b => decide (bodyReport b = y)) := by
  let e := aliceOutputBasis cap q
  let C := aliceCircuit cap frame hFrame
  let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR 11))
  let hk : 11 ≤ secondBodyWidth := by decide
  let A := questionCircuit secondLayout q ha
  let U := nativeSeedMatrix hk A
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  ext i j
  let f (x : Qubits C.N) : ℂ :=
    if List.ofFn (fun k => x (C.outW.get k)) = y then φ (x, i) * star (φ (x, j)) else 0
  let image := Finset.univ.map e
  have hSum : (∑ x ∈ image, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    have hNot : x ∉ Set.range e := by
      rintro ⟨a, rfl⟩
      exact hx (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    have hφ : φ (x, i) = 0 :=
      cvqcPrivate19_aliceIdeal_outside_body cap frame hFrame q ha hc hf x hNot (sourceEPR 11) i
    unfold f
    rw [hφ, zero_mul]
    split <;> rfl
  have hNorm : c * star c = (2 : ℂ)⁻¹ ^ 11 := by
    have hReal : star c = c := by
      simp only [c, star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [hReal, ← pow_two]
    unfold c
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hDensity : aliceReportDensity cap frame hFrame q y i j = ∑ x, f x := rfl
  rw [hDensity, ← hSum, Finset.sum_map]
  simp only [nativeSeedEffect, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cvqcPrivate19_aliceOutput_report cap frame hFrame q a]
  have hφ (s : Qubits 11) : φ (e a, s) = c * star (U a s) :=
    (cvqcPrivate19_aliceIdeal_body_run cap frame hFrame q ha hc hf a (sourceEPR 11) s).trans (nativeEPR_first hk A a s)
  rw [hφ i, hφ j]
  by_cases hy : bodyReport a = y
  · simp only [reportRows, Matrix.of_apply, decide_eq_true_eq, if_pos hy, star_mul, star_star, ← hNorm]
    ring
  · simp [reportRows, hy]

def sourceReportDensity (q : Question 9) (y : Str) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  aliceReportDensity questionCap (Question.frameWidth 9) (by
    change questionCap ≤ 2 * questionCap
    omega) q y

theorem sourceReportDensity_eq (q : Question 9) (h : q.jointSize ≤ 3) (y : Str) :
    sourceReportDensity q y =
      ((2 : ℂ)⁻¹ ^ 11) • nativeSeedEffect (by decide : 11 ≤ secondBodyWidth)
        (questionCircuit secondLayout q (secondQuestion_fits _ h).1) (fun b => decide (bodyReport b = y)) :=
  aliceReportDensity_eq _ _ _ q (secondQuestion_fits _ h).1 (secondQuestion_fits _ h).2
    (q.code_fits_of_jointSize h) y

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNLargeParitySoundness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def largeParityGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  magicSquareGateBudget B + 6 * B.outW.length

theorem smallLarge_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (sourceParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i : Fin 3) (a : Qubits 9) :
    let W := sourceAxes group i
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure W, a))))
    sourceQuestionError S κ L first prep q (U - pauliBasisMatrix B W a) ≤ 16 * sourceLocalLoss bits ε η + 4 * η := by
  apply smallLarge_error_of_hiding S κ L first B prep decode (sourceLocalLoss bits ε η) η hOut q hFit (sourceAxes group i) a _ hHide
  intro mode
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  obtain ⟨c, hc, he⟩ := sourceTrial_smallLarge (sampleSourceCoins 0 (fun x => x.elim0)) group i a mode false
  exact ⟨c, by rw [hc]; decide, he⟩

theorem smallLarge_error_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i j : Fin 3) (a b : Qubits 9) :
    let W := sourceAxes group i
    let V := sourceAxes group j
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure W, a))))
    sourceQuestionError S κ L first prep q ((U - pauliBasisMatrix B W a) * pauliBasisMatrix B V b) ≤
      64 * sourceLocalLoss bits ε η + 20 * η := by
  let W := sourceAxes group i
  let V := sourceAxes group j
  let δ := sourceLocalLoss bits ε η
  let P : Question 9 := .small (.small (.parity (.pure W, a)))
  let Q : Question 9 := .basis (.pure V)
  let T := wrapConsistency (smallLarge (.pure V) b) true true
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let matchBit (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun k => (decodedLabel S κ L ℓ r (Q.fixedCode ℓ) decode).getD k.val false) b
  have hp : 0 < B.outW.length := by omega
  let u := smallAnswerWord B P hp
  let v := pauliBasisWord B W a
  let w := pauliBasisWord B V b
  let d := smallAnswerMatrix B P - pauliBasisMatrix B W a
  have hd (z : QState n) : runLayered u z - runLayered v z = d *ᵥ z := by
    rw [show runLayered u z = smallAnswerMatrix B P *ᵥ z from smallAnswerWord_run _ _ _ _,
      show runLayered v z = pauliBasisMatrix B W a *ᵥ z from pauliBasisWord_run _ _ _ _, Matrix.sub_mulVec]
  have hu : numInstr u ≤ 8 * (n + numInstr B.circ) + 2 := smallAnswerWord_numInstr_le _ _ _
  have hv : numInstr v ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hw : numInstr w ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hSize : numInstr u + numInstr v + 2 * numInstr w ≤ largeParityGateBudget B := by
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨c, hc, he⟩ := sourceTrial_smallLarge (sampleSourceCoins 0 (fun x => x.elim0)) group j b true true
    exact ⟨c, by rw [hc]; decide, he⟩
  have hm := (pureParity_marginal_loss S κ L first B prep decode V b hOut).trans hLoss
  have h := sourceQuestionError_native_switching S κ L first B prep u v d hd q Q hFit (by change 0 ≤ 3; decide)
    Q.code (reportMask b) (largeParityGateBudget B) δ η matchBit hm hSize hHide
  have hBudget : sourceParityGateBudget B ≤ largeParityGateBudget B := by
    unfold sourceParityGateBudget largeParityGateBudget
    omega
  have hPlain := smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore (hHide.mono hBudget)
    hOut q hFit group i a
  change sourceQuestionError S κ L first prep q d ≤ _ at hPlain
  change sourceQuestionError S κ L first prep q (d * pauliBasisMatrix B V b) ≤
    2 * sourceQuestionError S κ L first prep q d + 32 * δ + 12 * η at h
  change sourceQuestionError S κ L first prep q (d * pauliBasisMatrix B V b) ≤ _
  linarith

theorem sourceQuestionError_add_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (U V : Matrix (Qubits n) (Qubits n) ℂ) :
    let E := sourceQuestionError S κ L first prep q
    E (U + V) ≤ 2 * E U + 2 * E V := by
  dsimp only
  unfold sourceQuestionError
  simp only [Matrix.add_mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => bornWeight_add_le _ _

theorem sourceQuestionError_left_iso {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (U V : Matrix (Qubits n) (Qubits n) ℂ) (hU : Uᴴ * U = 1) :
    sourceQuestionError S κ L first prep q (U * V) = sourceQuestionError S κ L first prep q V := by
  simp only [sourceQuestionError, ← Matrix.mulVec_mulVec, bornWeight_isometry U hU]

theorem sourceQuestionError_sign {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (U : Matrix (Qubits n) (Qubits n) ℂ) (b : Bool) :
    sourceQuestionError S κ L first prep q (answerSign b • U) = sourceQuestionError S κ L first prep q U := by
  simp only [sourceQuestionError, Matrix.smul_mulVec, bornWeight_answerSign]

/-- For either of the source triples, every pair of actual full-report parity
observables satisfies the signed commutation relation on every source question. -/
theorem largeParity_relation_error {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i j : Fin 3) (h : j ≠ i) (a b : Qubits 9) :
    let U := pauliBasisMatrix B (sourceAxes group i) a
    let V := pauliBasisMatrix B (sourceAxes group j) b
    sourceQuestionError S κ L first prep q (U * V - answerSign (dotBits a b) • (V * U)) ≤
      42432 * sourceLocalLoss bits ε η + 5920 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let p := dotBits a b
  let W := sourceAxes group i
  let W' := sourceAxes group j
  let U := pauliBasisMatrix B W a
  let V := pauliBasisMatrix B W' b
  let A := smallAnswerMatrix B (.small (.small (.parity (.pure W, a))))
  let D := smallAnswerMatrix B (.small (.small (.parity (.pure W', b))))
  let e₁ := (U - A) * V
  let e₂ := A * (V - D)
  let e₃ := A * D - answerSign p • (D * A)
  let e₄ := answerSign p • (D * (A - U))
  let e₅ := answerSign p • ((D - V) * U)
  have hPos : 0 < B.outW.length := by omega
  have hBudget : sourceParityGateBudget B ≤ largeParityGateBudget B := by
    unfold sourceParityGateBudget largeParityGateBudget
    omega
  have hBudget' : magicSquareGateBudget B ≤ largeParityGateBudget B := by unfold largeParityGateBudget; omega
  have hAU := smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore (hHide.mono hBudget)
    hOut q hFit group i a
  have hDV := smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore (hHide.mono hBudget)
    hOut q hFit group j b
  have hAUV := smallLarge_error_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide
    hOut q hFit group i j a b
  have hDVU := smallLarge_error_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide
    hOut q hFit group j i b a
  have hSmall := smallParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore (hHide.mono hBudget')
    wire hPos q hFit group i j h a b
  have hNeg (T : Matrix (Qubits n) (Qubits n) ℂ) : E (-T) = E T := by
    simpa only [answerSign, if_true, neg_one_smul] using (sourceQuestionError_sign S κ L first prep q T true)
  have hSign (T : Matrix (Qubits n) (Qubits n) ℂ) : E (answerSign p • T) = E T :=
    sourceQuestionError_sign S κ L first prep q T p
  have hLeft (J K : Matrix (Qubits n) (Qubits n) ℂ) (hJ : Jᴴ * J = 1) : E (J * K) = E K :=
    sourceQuestionError_left_iso S κ L first prep q J K hJ
  have hIsoA : Aᴴ * A = 1 := smallAnswerMatrix_isometry _ _
  have hIsoD : Dᴴ * D = 1 := smallAnswerMatrix_isometry _ _
  have h₁ : E e₁ ≤ 64 * δ + 20 * η := by
    change E ((U - A) * V) ≤ _
    rw [← neg_sub A U, Matrix.neg_mul, hNeg]
    exact hAUV
  have h₂ : E e₂ ≤ 16 * δ + 4 * η := by
    change E (A * (V - D)) ≤ _
    rw [hLeft A _ hIsoA, ← neg_sub D V, hNeg]
    exact hDV
  have h₃ : E e₃ ≤ 5184 * δ + 704 * η := hSmall
  have h₄ : E e₄ ≤ 16 * δ + 4 * η := by
    change E (answerSign p • (D * (A - U))) ≤ _
    rw [hSign, hLeft D _ hIsoD]
    exact hAU
  have h₅ : E e₅ ≤ 64 * δ + 20 * η := by
    change E (answerSign p • ((D - V) * U)) ≤ _
    rw [hSign]
    exact hDVU
  have hEq : U * V - answerSign p • (V * U) = e₁ + e₂ + e₃ + (e₄ + e₅) := by
    simp only [e₁, e₂, e₃, e₄, e₅, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    abel
  have hAdd (J K : Matrix (Qubits n) (Qubits n) ℂ) : E (J + K) ≤ 2 * E J + 2 * E K :=
    sourceQuestionError_add_le S κ L first prep q J K
  have h₁₂ := hAdd e₁ e₂
  have h₁₂₃ := hAdd (e₁ + e₂) e₃
  have h₄₅ := hAdd e₄ e₅
  have hAll := hAdd (e₁ + e₂ + e₃) (e₄ + e₅)
  have hNonneg : 0 ≤ E e₃ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change E (U * V - answerSign p • (V * U)) ≤ 42432 * δ + 5920 * η
  rw [hEq]
  linarith

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeBasisKernel


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- Rotations on distinct wires multiply their local coefficients and preserve
the unaddressed basis bits. This computes the full product-basis amplitude. -/
theorem rotations_single {n r : ℕ} (e : Fin r ↪ Fin n) (U : Fin r → Matrix Bool Bool ℂ)
    (w : List (Fin r)) (hw : w.Nodup) (y x : Qubits n) :
    w.foldl (fun φ i => apply1 (U i) (e i) φ) (Pi.single y 1) x =
      if ∀ j, (¬∃ i ∈ w, e i = j) → x j = y j then
        ∏ i ∈ w.toFinset, U i (x (e i)) (y (e i))
      else 0 := by
  induction w using List.reverseRecOn generalizing x with
  | nil =>
    change (Pi.single y 1 : QState n) x = _
    have hx : (∀ j, (¬∃ i ∈ ([] : List (Fin r)), e i = j) → x j = y j) ↔ x = y := by
      simp [funext_iff]
    rw [if_congr hx rfl rfl]
    by_cases he : x = y
    · subst x
      simp
    · simp [Pi.single, Function.update_of_ne he, he]
  | append_singleton w i ih =>
    have hParts := List.nodup_append.mp hw
    have hi : i ∉ w := fun h => hParts.2.2 i h i List.mem_cons_self rfl
    let u := Function.update x (e i) (y (e i))
    let old := w.foldl (fun φ a => apply1 (U a) (e a) φ) (Pi.single y (1 : ℂ))
    let p (x : Qubits n) := ∀ j, (¬∃ a ∈ w, e a = j) → x j = y j
    let q := ∀ j, (¬∃ a ∈ w ++ [i], e a = j) → x j = y j
    have hOff : ¬∃ a ∈ w, e a = e i := by
      rintro ⟨a, ha, he⟩
      exact hi (e.injective he ▸ ha)
    have hGood : p u ↔ q := by
      constructor
      · intro hu j hj
        have hne : j ≠ e i := fun he => hj ⟨i, by simp, he.symm⟩
        have hRest : ¬∃ a ∈ w, e a = j := fun ⟨a, ha, he⟩ => hj ⟨a, List.mem_append_left _ ha, he⟩
        exact (Function.update_of_ne hne (y (e i)) x).symm.trans (hu j hRest)
      · intro hx j hj
        by_cases he : j = e i
        · subst j
          exact Function.update_self ..
        · change Function.update x (e i) (y (e i)) j = y j
          rw [Function.update_of_ne he]
          refine hx j ?_
          rintro ⟨a, ha, hEq⟩
          rcases List.mem_append.mp ha with ha | ha
          · exact hj ⟨a, ha, hEq⟩
          · obtain rfl := List.mem_singleton.mp ha
            exact he hEq.symm
    have hAlt (z : Bool) (hz : z ≠ y (e i)) : ¬p (Function.update x (e i) z) := by
      intro h
      exact hz ((Function.update_self ..).symm.trans (h (e i) hOff))
    have hProd :
        (∏ j ∈ w.toFinset, U j (u (e j)) (y (e j))) =
          ∏ j ∈ w.toFinset, U j (x (e j)) (y (e j)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have h : e j ≠ e i := fun he => hi ((e.injective he) ▸ List.mem_toFinset.mp hj)
      rw [show u (e j) = x (e j) from Function.update_of_ne h _ _]
    have hSet : (w ++ [i]).toFinset = insert i w.toFinset := by
      ext j
      simp
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change apply1 (U i) (e i) old x = _
    unfold apply1
    rw [Finset.sum_eq_single (y (e i))]
    · have hOld := ih hParts.1 u
      change old u = if p u then _ else _ at hOld
      rw [hOld, hSet, Finset.prod_insert (by simpa using hi)]
      by_cases hx : q
      · rw [if_pos (hGood.mpr hx), hProd, if_pos hx]
      · rw [if_neg (fun hp => hx (hGood.mp hp)), mul_zero, if_neg hx]
    · intro z _ hz
      have hOld := ih hParts.1 (Function.update x (e i) z)
      change old (Function.update x (e i) z) = if p (Function.update x (e i) z) then _ else _ at hOld
      rw [hOld, if_neg (hAlt z hz), mul_zero]
    · simp

/-- The actual native mixed-basis rotation is the tensor product of its
nine measured rows, conditioned on the spectator bits agreeing. -/
theorem rotatedBasis_single {m : ℕ} (L : BasisLayout m) (b : Basis 9) (y x : Qubits m) :
    rotatedBasis L b (Pi.single y 1) x =
      if ∀ j, (¬∃ i, L.data i = j) → x j = y j then
        ∏ i : Fin 9, bobLocalMeasurement (axes b i) (x (L.data i)) (y (L.data i))
      else 0 := by
  rw [rotatedBasis, rotations_single L.data (fun i => bobLocalMeasurement (axes b i)) _
    (List.nodup_finRange _) y x]
  have hPred : (∀ j, (¬∃ i ∈ List.finRange 9, L.data i = j) → x j = y j) ↔
      ∀ j, (¬∃ i, L.data i = j) → x j = y j := by
    simp only [List.mem_finRange, true_and]
  have hSet : (List.finRange 9).toFinset = Finset.univ := by ext i; simp
  exact if_congr hPred (by rw [hSet]) rfl

/-- The coefficient of the clean-input native measurement circuit, including
the exact equality of copied reports and measured data labels. -/
theorem basisCircuit_seed_entry {k n : ℕ} (hk : k ≤ n) (L : BasisLayout n) (b : Basis 9)
    (hClean : ∀ j, k ≤ (L.report j).val) (x : Qubits n) (i : Qubits k) :
    nativeSeedMatrix hk (basisCircuit L b) x i =
      if x ∘ L.report = x ∘ L.data ∧
          (∀ j, (¬∃ d, L.data d = j) →
            Steane.replaceBits L.report x (fun _ => false) j = auxiliaryBasis hk i j) then
        ∏ d : Fin 9, bobLocalMeasurement (axes b d) (x (L.data d)) (auxiliaryBasis hk i (L.data d))
      else 0 := by
  rw [nativeSeedMatrix_apply]
  have hZero (z : Qubits n) (j : Fin 9) (hj : z (L.report j) = true) :
      auxiliarySeed hk (Pi.single i 1) z = 0 := by
    apply if_neg
    intro h
    have hBit := h (L.report j) (hClean j)
    rw [hj] at hBit
    exact Bool.noConfusion hBit
  rw [basisCircuit_run L b _ hZero, auxiliarySeed_single, rotatedBasis_single]
  have hData (d : Fin 9) : Steane.replaceBits L.report x (fun _ => false) (L.data d) = x (L.data d) :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => L.disjoint d j hj.symm)
  simp only [hData]
  by_cases hs : x ∘ L.report = x ∘ L.data
  · rw [if_pos hs]
    exact if_congr (and_iff_right hs).symm rfl rfl
  · rw [if_neg hs, if_neg (fun h => hs h.1)]

end

end QSampVerif.HNTest.NativeMeasurement

end


