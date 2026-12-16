-- Prove2me | Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
-- name    : CVQC_QuantumCircuits_f14e465ba9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:29:00.481712+00:00
-- url     : https://prove2.me/theorems/8e06f2dc-70a9-54d9-b732-ac264bebc522
-- title:
--   Chosen challenges, four-copy distillation, and permutation sampling
-- statement:
--   The chosen-challenge lemmas express the final-response probability of a two-round quantum distinguisher as an average over fresh encryption coins for one of two equal-length messages. Its incoming quantum state is retained in this expression. The resulting identities allow the encryption-hiding assumption to compare the two choices. The instrument lemmas develop finite Fourier coefficients of families of Kraus operators, inversion, and a Parseval identity for reference masses, along with a joint mass budget for trace-nonincreasing outcomes.
--
--   The four-copy distillation development gives the CNOT circuits and their actions on computational basis labels, transported Pauli errors, and CSS states. It describes how accepted single-fault components affect the surviving copy, and verifies the coordinatewise transversal action. For a distillation tree of height $h$ obeying the rule that a bad internal node requires at least two bad children, a bad root requires at least $2^h$ bad leaves. The cut-and-choose estimate includes an exponentially small acceptance bound for a set of sites of large weight.
--
--   The bundle also includes regular-representation and Fourier intertwining identities, an evaluation test that accepts extra padded report positions with exactly the original aggregate statistics, and executable permutation sampling from finite random bits. The rank-based sampler for permutations of $n$ positions has total variation error at most $2^{-(e+1)}$ when $e$ additional bits are used beyond $\lceil\log_2(n!)\rceil$. In the priority-based sampler, the error is bounded by the probability of a priority collision. Adjacent switches realize the induced permutation on a fixed register schedule.
--
--   LeanCVQC source at the checked commit. [ChosenChallenge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ChosenChallenge.lean) · [InstrumentFourier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_InstrumentFourier.lean) · [DistillationCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationCircuit.lean) · [DistillationSyndromes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationSyndromes.lean) · [DistillationTransversal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationTransversal.lean) · [RegularRepresentationStability](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RegularRepresentationStability.lean) · [DistillationCounting](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationCounting.lean) · [HighWeightRejection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HighWeightRejection.lean) · [PaddedEvalTest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PaddedEvalTest.lean) · [ShuffleSampling](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ShuffleSampling.lean) · [PriorityShuffle](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PriorityShuffle.lean) · [FixedAdjacentPermutation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FixedAdjacentPermutation.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ChosenChallenge.lean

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

import Definitions.hex_2f.hex_e6.Def_QSampVerif_IsSubexpQFHE
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Definitions.hex_67.hex_3b.Def_QSampVerif_tup
import Definitions.hex_95.hex_24.Def_QSampVerif_PauliBinary
import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
import Mathlib
import Definitions.hex_0a.hex_6d.Def_QSampVerif_CorrectWithin
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ChosenChallenge


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The decoded final bit probability of a response circuit on one message and an incoming
unnormalized state. The output measurement may also retain other classical bits. -/
noncomputable def finalResponseOne {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) : ℝ :=
  ∑ a : Qubits s.outW.length,
    (∑ y, ‖project s.outW a (runLayered s.circ (loadX s.inW (padEnc m) ψ)) y‖ ^ 2) *
      if (List.ofFn a).head?.getD false = true then 1 else 0

private theorem cvqcPrivate1_challenge_lengths (m₀ m₁ : Str) (h : m₀.length = m₁.length) :
    (m₀ ++ m₁).length / 2 = m₀.length ∧ (m₀ ++ m₁).length % 2 = 0 := by
  simp only [List.length_append, ← h]
  omega

private theorem cvqcPrivate1_cpaCoins_challenge (S : QFHEScheme) (κ : ℕ) (sent m₀ m₁ : Str)
    (h : m₀.length = m₁.length) :
    cpaCoins S κ [(sent, true :: (m₀ ++ m₁))] = S.encCoins κ m₀.length := by
  obtain ⟨hHalf, hEven⟩ := cvqcPrivate1_challenge_lengths m₀ m₁ h
  simp only [List.length_append] at hHalf hEven
  simp [cpaCoins, hHalf, hEven]

private theorem cvqcPrivate1_cpaMsg_challenge (S : QFHEScheme) (κ : ℕ) (sk ek : Str) (b : Bool) (sent m₀ m₁ e : Str)
    (h : m₀.length = m₁.length) :
    cpaMsg S κ sk ek b [(sent, true :: (m₀ ++ m₁))] e = S.enc κ sk (if b then m₁ else m₀) e := by
  obtain ⟨hHalf, hEven⟩ := cvqcPrivate1_challenge_lengths m₀ m₁ h
  simp only [List.length_append] at hHalf hEven
  cases b <;> simp [cpaMsg, hHalf, hEven]

private theorem cvqcPrivate1_sum_coin_words_eq {d e : ℕ} (h : d = e) (f : Str → ℝ) :
    (∑ c : Qubits d, f (List.ofFn c)) = ∑ c : Qubits e, f (List.ofFn c) := by
  subst e
  rfl

/-- One challenge round in the pinned IND-CPA experiment runs the final circuit on a fresh
encryption of the selected question, with its incoming quantum state unmodified. That state
may include the joint input and auxiliary workspace prepared with the first reply. -/
theorem runFrom_chosenChallenge {n : ℕ} (S : QFHEScheme) (κ : ℕ) (sk ek : Str) (b : Bool)
    (first final : RoundStep n) (sent m₀ m₁ : Str) (h : m₀.length = m₁.length) (ψ : QState n) :
    runFrom (cpaChallenger S κ sk ek b) ⟨n, [first, final]⟩ (some [true])
      1 1 [(sent, true :: (m₀ ++ m₁))] ψ =
      ((2 : ℝ) ^ S.encCoins κ m₀.length)⁻¹ *
        ∑ e : Qubits (S.encCoins κ m₀.length),
          finalResponseOne final (S.enc κ sk (if b then m₁ else m₀) (List.ofFn e)) ψ := by
  rw [runFrom]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, runFrom]
  simp only [cpaChallenger, cvqcPrivate1_cpaMsg_challenge S κ sk ek b sent m₀ m₁ _ h, List.singleton_append,
    List.getLast?_cons_cons, List.getLast?_singleton, Option.bind_some, Option.some.injEq, List.cons.injEq,
    and_true]
  let w (e : Str) := finalResponseOne final (S.enc κ sk (if b then m₁ else m₀) e) ψ
  change ((2 : ℝ) ^ cpaCoins S κ [(sent, true :: (m₀ ++ m₁))])⁻¹ *
    (∑ e : Qubits (cpaCoins S κ [(sent, true :: (m₀ ++ m₁))]), w (List.ofFn e)) = _
  rw [cvqcPrivate1_sum_coin_words_eq (cvqcPrivate1_cpaCoins_challenge S κ sent m₀ m₁ h) w, cvqcPrivate1_cpaCoins_challenge S κ sent m₀ m₁ h]

private theorem cvqcPrivate1_runFrom_zero_input (A : ClassicalParty) (P : Prover) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) : runFrom A P z i k tr 0 = 0 := by
  have hSum := runFrom_hasSum A P i k tr 0
  have hAll : HasSum (fun z => runFrom A P z i k tr 0) 0 := by simpa [bornWeight] using hSum
  have hNonneg z' := runFrom_nonneg A P z' i k tr 0
  have h := hAll.summable.sum_le_tsum {z} (fun z' _ => hNonneg z')
  simp only [Finset.sum_singleton, hAll.tsum_eq] at h
  exact le_antisymm h (hNonneg z)

theorem finalResponseOne_zero_input {n : ℕ} (s : RoundStep n) (m : Str) :
    finalResponseOne s m 0 = 0 := by
  have hAll := bornWeight_sum_project s.outW (runLayered s.circ (loadX s.inW (padEnc m) 0))
  have hEval : bornWeight (runLayered s.circ (loadX s.inW (padEnc m) 0)) = bornWeight (loadX s.inW (padEnc m) 0) :=
    runLayered_preserves_born_weight _ _
  rw [hEval, bornWeight_loadX] at hAll
  have hZero : bornWeight (0 : QState n) = 0 := by simp [bornWeight]
  rw [hZero] at hAll
  have hEach := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hAll
  unfold finalResponseOne
  refine Finset.sum_eq_zero fun a ha => ?_
  exact mul_eq_zero.mpr (Or.inl (hEach a ha))

/-- Quantum branches with nonzero weight send a well-formed tagged pair of questions. -/
def SendsChosenQuestions {n : ℕ} (s : RoundStep n) (question : Qubits s.outW.length → Bool → Str) : Prop :=
  ∀ (ek : Str) (a : Qubits s.outW.length),
    project s.outW a (runLayered s.circ (loadX s.inW (padEnc ek) (zeroState n))) ≠ 0 →
      List.ofFn a = true :: (question a false ++ question a true)

/-- Recover the two fixed-width questions from the prover's first report. -/
def questionsFromReport (ℓ : ℕ) (reply : Str) (b : Bool) : Str :=
  if b then reply.tail.drop ℓ else reply.tail.take ℓ

theorem questionsFromReport_length {n ℓ : ℕ} (a : Qubits n) (hn : n = 2 * ℓ + 1) (b : Bool) :
    (questionsFromReport ℓ (List.ofFn a) b).length = ℓ := by
  cases b <;> simp [questionsFromReport, hn] <;> omega

/-- A fixed first bit ensures that the first circuit issues a challenge carrying
the two questions recovered from its measurement report. -/
theorem sendsChosenQuestions_of_fixed_tag {n ℓ : ℕ} (s : RoundStep n)
    (hTag : ∀ ek a, project s.outW a (runLayered s.circ (loadX s.inW (padEnc ek) (zeroState n))) ≠ 0 →
      (List.ofFn a).head? = some true) :
    SendsChosenQuestions s (fun a => questionsFromReport ℓ (List.ofFn a)) := by
  intro ek a hLive
  have ht := hTag ek a hLive
  cases hReply : List.ofFn a with
  | nil => simp [hReply] at ht
  | cons b tail =>
    have hTrue : b = true := by simpa [hReply] using ht
    subst b
    simp [hReply, questionsFromReport]

/-- The probability of producing a final bit in the two-round chosen-question experiment,
including the physical key generation and every first-round measurement branch. -/
noncomputable def chosenQuestionAccept {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (first final : RoundStep n) (question : Qubits first.outW.length → Bool → Str) (b : Bool) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    let initial := runLayered first.circ (loadX first.inW (padEnc ek) (zeroState n))
    ∑ a : Qubits first.outW.length,
      ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
        finalResponseOne final (S.enc κ sk (question a b) (List.ofFn e)) (project first.outW a initial)

/-- A circuit that first supplies its two questions and then finishes from the challenger’s
ciphertext realizes the same outcome-forgotten experiment as IND-CPA. The response register may
encode a random pair of questions and remain entangled with the continuation's memory. -/
theorem cpaAccept_eq_chosenQuestionAccept {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (first final : RoundStep n) (question : Qubits first.outW.length → Bool → Str)
    (hFirst : SendsChosenQuestions first question)
    (hLen : ∀ a b, (question a b).length = ℓ) (b : Bool) :
    cpaAccept S κ L ⟨n, [first, final]⟩ b = chosenQuestionAccept S κ L ℓ first final question b := by
  unfold cpaAccept chosenQuestionAccept
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let keys := S.gen κ L (List.ofFn g)
  change runParty (cpaChallenger S κ keys.1 keys.2 b) ⟨n, [first, final]⟩
      2 (some [true]) = _
  unfold runParty
  rw [runFrom]
  simp only [cpaChallenger, cpaCoins, cpaMsg, List.getLast?_nil, List.getElem?_cons_zero, pow_zero, inv_one, one_mul]
  change (∑ _ : Qubits 0, ∑ a : Qubits first.outW.length,
    runFrom (cpaChallenger S κ keys.1 keys.2 b) ⟨n, [first, final]⟩ (some [true])
      1 1 [(keys.2, List.ofFn a)]
      (project first.outW a (runLayered first.circ (loadX first.inW (padEnc keys.2) (zeroState n))))) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_nsmul]
  apply Finset.sum_congr rfl
  intro a _
  let ψ := project first.outW a (runLayered first.circ (loadX first.inW (padEnc keys.2) (zeroState n)))
  change runFrom (cpaChallenger S κ keys.1 keys.2 b) ⟨n, [first, final]⟩ (some [true])
    1 1 [(keys.2, List.ofFn a)] ψ = (2 ^ S.encCoins κ ℓ : ℝ)⁻¹ *
      ∑ e : Qubits (S.encCoins κ ℓ), finalResponseOne final (S.enc κ keys.1 (question a b) (List.ofFn e)) ψ
  by_cases hψ : ψ = 0
  · simp only [hψ, cvqcPrivate1_runFrom_zero_input, finalResponseOne_zero_input, Finset.sum_const_zero, mul_zero]
  · rw [hFirst keys.2 a hψ]
    have hPair : (question a false).length = (question a true).length := (hLen a false).trans (hLen a true).symm
    rw [runFrom_chosenChallenge S κ keys.1 keys.2 b first final keys.2
      (question a false) (question a true) hPair ψ]
    let w (e : Str) := finalResponseOne final (S.enc κ keys.1 (if b then question a true else question a false) e) ψ
    change ((2 : ℝ) ^ S.encCoins κ (question a false).length)⁻¹ *
      (∑ e : Qubits (S.encCoins κ (question a false).length), w (List.ofFn e)) = _
    rw [cvqcPrivate1_sum_coin_words_eq (congrArg (S.encCoins κ) (hLen a false)) w, hLen]
    cases b <;> rfl

/-- The hiding bound for a two-round preparation and response circuit in the published
finite prover model. Only public ciphertexts enter the final circuit. -/
theorem chosenQuestion_hiding {S : QFHEScheme} {n : ℕ} (κ L ℓ : ℕ)
    (first final : RoundStep n) (question : Qubits first.outW.length → Bool → Str)
    (hFirst : SendsChosenQuestions first question)
    (hLen : ∀ a b, (question a b).length = ℓ)
    (hValid : (⟨n, [first, final]⟩ : Prover).Valid) (σ η : ℝ)
    (hSize : ((⟨n, [first, final]⟩ : Prover).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |chosenQuestionAccept S κ L ℓ first final question false -
      chosenQuestionAccept S κ L ℓ first final question true| ≤ η := by
  rw [← cpaAccept_eq_chosenQuestionAccept S κ L ℓ first final question hFirst hLen false,
    ← cpaAccept_eq_chosenQuestionAccept S κ L ℓ first final question hFirst hLen true]
  exact hSecure _ hValid hSize

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_InstrumentFourier


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate

/-- The Fourier coefficient of one Kraus branch, with the uniform normalization of
Section 13. The preparation descriptions form the group
`(Fin e → ZMod 8) × (Fin z → ZMod 2)`. -/
noncomputable def instrumentFourierCoeff {G A B : Type*} [AddCommGroup G] [Fintype G]
    (K : G → Matrix B A ℂ) (χ : AddChar G ℂ) : Matrix B A ℂ :=
  ∑ y, ((Fintype.card G : ℂ)⁻¹ * star (χ y)) • K y

private theorem cvqcPrivate2_sum_char_mul_star {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x y : G) :
    (∑ χ : AddChar G ℂ, χ x * star (χ y)) = if x = y then (Fintype.card G : ℂ) else 0 := by
  simp_rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  rw [AddChar.sum_apply_eq_ite]
  by_cases h : x = y <;> simp [add_neg_eq_zero, h]

/-- Fourier inversion reconstructs each original preparation branch. -/
theorem instrumentFourier_inversion {G A B : Type*} [AddCommGroup G] [Fintype G]
    (K : G → Matrix B A ℂ) (x : G) :
    K x = ∑ χ : AddChar G ℂ, χ x • instrumentFourierCoeff K χ := by
  classical
  have hCard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  simp only [instrumentFourierCoeff, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, ((Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, χ x * star (χ y)) • K y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro χ _
      congr 1
      ring
    _ = K x := by
      simp only [cvqcPrivate2_sum_char_mul_star, mul_ite, mul_zero, inv_mul_cancel₀ hCard,
        ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq]

private theorem cvqcPrivate2_instrumentFourier_conjugation {G A B : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] (K : G → Matrix B A ℂ) (Ω : Matrix A A ℂ) :
    (∑ χ : AddChar G ℂ, instrumentFourierCoeff K χ * Ω * (instrumentFourierCoeff K χ)ᴴ) =
      (Fintype.card G : ℂ)⁻¹ • ∑ x, K x * Ω * (K x)ᴴ := by
  classical
  let d : ℂ := Fintype.card G
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hStar : star d⁻¹ = d⁻¹ := by simp [d]
  have hExp (χ : AddChar G ℂ) :
      instrumentFourierCoeff K χ * Ω * (instrumentFourierCoeff K χ)ᴴ =
        ∑ y, ∑ x, ((d⁻¹ * d⁻¹) * (χ y * star (χ x))) • (K x * Ω * (K y)ᴴ) := by
    simp only [instrumentFourierCoeff, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    change star (d⁻¹ * star (χ y)) * (d⁻¹ * star (χ x)) = _
    rw [star_mul, star_star, hStar]
    ring
  simp only [hExp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := AddChar G ℂ))]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, cvqcPrivate2_sum_char_mul_star]
  have hMul : (d⁻¹ * d⁻¹) * d = d⁻¹ := by field_simp
  simp only [mul_ite, mul_zero, ite_smul, zero_smul, Fintype.sum_ite_eq, Finset.smul_sum]
  simp_rw [show (Fintype.card G : ℂ) = d from rfl, hMul]

/-- The sum of the reference masses of the Fourier coefficients equals the
average reference mass of the original branch. -/
theorem instrumentFourier_parseval {G A B : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] [Fintype B] (K : G → Matrix B A ℂ) (Ω : Matrix A A ℂ) :
    (∑ χ : AddChar G ℂ, refMass Ω (instrumentFourierCoeff K χ)) =
      (Fintype.card G : ℝ)⁻¹ * ∑ x, refMass Ω (K x) := by
  have h := congrArg (fun M : Matrix B B ℂ => M.trace.re) (cvqcPrivate2_instrumentFourier_conjugation K Ω)
  simpa [refMass, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.mul_re] using h



/-- A trace-nonincreasing finite Kraus family gives the reference mass budget used
by the preparation Fourier expansion. -/
theorem referenceMass_family_le {A B S : Type*} [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq A] (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (K : S → Matrix B A ℂ)
    (hK : (∑ s, (K s)ᴴ * K s) ≤ 1) :
    (∑ s, refMass Ω (K s)) ≤ Ω.trace.re := by
  have h := physicalCrossTerm_self_nonneg (1 - ∑ s, (K s)ᴴ * K s) Ω
    (Matrix.le_iff.mp hK) hΩ (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.sum_mul, Matrix.trace_sub, Matrix.trace_sum, Complex.sub_re, Complex.re_sum] at h
  refine le_trans (le_of_eq ?_) (sub_nonneg.mp h)
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg Complex.re (Matrix.trace_mul_cycle (K s) Ω (K s)ᴴ)

/-- The Fourier coefficients of all refined records have total mass at most one
on the normalized reference state. -/
theorem instrumentFourier_joint_budget {G A B S : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] [Fintype B] [Fintype S] [DecidableEq A] (Ω : Matrix A A ℂ)
    (hΩ : Ω.PosSemidef) (hTrace : Ω.trace.re = 1) (K : S → G → Matrix B A ℂ)
    (hK : ∀ x, (∑ s, (K s x)ᴴ * K s x) ≤ 1) :
    (∑ s, ∑ χ : AddChar G ℂ, refMass Ω (instrumentFourierCoeff (K s) χ)) ≤ 1 := by
  simp_rw [instrumentFourier_parseval]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hCard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _ : G, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ => (referenceMass_family_le Ω hΩ (fun s => K s x) (hK x)).trans_eq hTrace)
        (by positivity)
    _ = 1 := by simp [hCard]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationCircuit


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity

/-- Equation c-dist in execution order, with copies numbered from zero. -/
def word : List (Instr 4) :=
  [.cnot 2 3 (by decide), .cnot 0 1 (by decide), .cnot 2 0 (by decide)]

/-- Equation c-dist-bar, obtained by reversing the control and target of each CNOT. -/
def reverseControlsWord : List (Instr 4) :=
  [.cnot 3 2 (by decide), .cnot 1 0 (by decide), .cnot 0 2 (by decide)]

/-- Computational-basis substitution of the first distillation circuit. -/
def backward (x : Bits 4) : Bits 4 :=
  ![xor (x 0) (x 2), xor (x 1) (xor (x 0) (x 2)), x 2, xor (x 3) (x 2)]

/-- Computational-basis substitution of the reverse-control distillation circuit. -/
def backwardReverseControls (x : Bits 4) : Bits 4 :=
  ![xor (x 0) (x 1), x 1, xor (xor (x 2) (x 0)) (x 3), x 3]

theorem run_word_apply (ψ : QState 4) (x : Bits 4) :
    runLayer word ψ x = ψ (backward x) := by
  simp only [word, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState]
  congr 1
  funext j
  fin_cases j <;> simp [backward, Function.update, Fin.isValue]

theorem run_reverseControlsWord_apply (ψ : QState 4) (x : Bits 4) :
    runLayer reverseControlsWord ψ x = ψ (backwardReverseControls x) := by
  simp only [reverseControlsWord, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState]
  congr 1
  funext j
  fin_cases j <;> simp [backwardReverseControls, Function.update, Fin.isValue]

theorem backward_injective : Function.Injective backward := by
  intro x y h
  have h₂ : x 2 = y 2 := congrFun h 2
  have h₀ : x 0 = y 0 := by
    have he : xor (x 0) (x 2) = xor (y 0) (y 2) := congrFun h 0
    rw [h₂] at he
    cases y 2 <;> simpa using he
  have h₁ : x 1 = y 1 := by
    have he : xor (x 1) (xor (x 0) (x 2)) = xor (y 1) (xor (y 0) (y 2)) := congrFun h 1
    rw [h₀, h₂] at he
    cases xor (y 0) (y 2) <;> simpa using he
  have h₃ : x 3 = y 3 := by
    have he : xor (x 3) (x 2) = xor (y 3) (y 2) := congrFun h 3
    rw [h₂] at he
    cases y 2 <;> simpa using he
  funext j
  fin_cases j <;> assumption

/-- The honest all-zero input is fixed before the measurement step. -/
theorem run_word_zeroState : runLayer word (zeroState 4) = zeroState 4 := by
  funext x
  rw [run_word_apply]
  have hZero : backward (fun _ => false) = (fun _ => false) := by
    funext i
    fin_cases i <;> rfl
  have h : backward x = (fun _ => false) ↔ x = (fun _ => false) := by
    nth_rw 1 [← hZero]
    exact backward_injective.eq_iff
  simp only [zeroState, h]

/-- The register places the first wires of the four pairs before the second wires. -/
def firstHalf (x : Bits 8) : Bits 4 := fun j => x (j.castAdd 4)

def secondHalf (x : Bits 8) : Bits 4 := fun j => x (j.natAdd 4)

def pairBits (a b : Bits 4) : Bits 8 :=
  fun j => Fin.addCases (motive := fun _ : Fin (4 + 4) => Bool) a b j

@[simp] theorem firstHalf_pairBits (a b : Bits 4) : firstHalf (pairBits a b) = a := by
  funext j
  simp [firstHalf, pairBits]

@[simp] theorem secondHalf_pairBits (a b : Bits 4) : secondHalf (pairBits a b) = b := by
  funext j
  exact Fin.addCases_right (motive := fun _ : Fin (4 + 4) => Bool) j

/-- The EPR circuit applies the same CNOT instructions to both halves of the four pairs. -/
def eprWord : List (Instr 8) :=
  [.cnot 2 3 (by decide), .cnot 0 1 (by decide), .cnot 2 0 (by decide),
   .cnot 6 7 (by decide), .cnot 4 5 (by decide), .cnot 6 4 (by decide)]

/-- The Hadamard-pair circuit reverses the controls in its second half. -/
def hadamardWord : List (Instr 8) :=
  [.cnot 2 3 (by decide), .cnot 0 1 (by decide), .cnot 2 0 (by decide),
   .cnot 7 6 (by decide), .cnot 5 4 (by decide), .cnot 4 6 (by decide)]

theorem run_eprWord_apply (ψ : QState 8) (x : Bits 8) :
    runLayer eprWord ψ x = ψ (pairBits (backward (firstHalf x)) (backward (secondHalf x))) := by
  simp only [eprWord, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState]
  congr 1
  funext j
  fin_cases j <;> simp [pairBits, backward, firstHalf, secondHalf, Function.update, Fin.isValue] <;> rfl

theorem run_hadamardWord_apply (ψ : QState 8) (x : Bits 8) :
    runLayer hadamardWord ψ x =
      ψ (pairBits (backward (firstHalf x)) (backwardReverseControls (secondHalf x))) := by
  simp only [hadamardWord, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState]
  congr 1
  funext j
  fin_cases j <;> simp [pairBits, backward, backwardReverseControls, firstHalf, secondHalf, Function.update,
    Fin.isValue] <;> rfl

/-- An EPR pair in the computational basis. -/
noncomputable def epr (a b : Bool) : ℂ :=
  if a = b then (Real.sqrt 2)⁻¹ else 0

/-- A Hadamard pair in the computational basis. -/
noncomputable def hadamardPair (a b : Bool) : ℂ := if a && b then -(1 / 2) else 1 / 2

/-- The Hadamard-pair amplitudes are exactly the result of applying H to the second
qubit of an EPR pair. -/
theorem hadamardPair_eq_h_epr :
    (Instr.h (1 : Fin 2)).apply (fun x => epr (x 0) (x 1)) =
      fun x => hadamardPair (x 0) (x 1) := by
  funext x
  have hReal : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hSq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      congrArg (fun r : ℝ => (r : ℂ)) hReal
  have hMul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    simpa only [Complex.ofReal_inv, pow_two] using hSq
  cases hx : x 0 <;> cases hy : x 1 <;>
    simp [Instr.apply, apply1, hMat, epr, hadamardPair, hx, hy, hMul]

/-- The tensor product over the four copies, with the two halves grouped as in the paper. -/
noncomputable def fourPairs (ψ : Bool → Bool → ℂ) : QState 8 :=
  fun x => ∏ j : Fin 4, ψ (firstHalf x j) (secondHalf x j)

private theorem cvqcPrivate3_fourPairs_epr (x : Bits 8) :
    fourPairs epr x = if firstHalf x = secondHalf x then ((Real.sqrt 2)⁻¹ : ℂ) ^ 4 else 0 := by
  by_cases h : firstHalf x = secondHalf x
  · simp [fourPairs, epr, h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [fourPairs, if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact if_neg hj

/-- The honest four-EPR input is fixed before measurement. -/
theorem run_eprWord_fourPairs : runLayer eprWord (fourPairs epr) = fourPairs epr := by
  funext x
  rw [run_eprWord_apply, cvqcPrivate3_fourPairs_epr, cvqcPrivate3_fourPairs_epr, firstHalf_pairBits, secondHalf_pairBits]
  simp only [backward_injective.eq_iff]

private def cvqcPrivate3_bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] private theorem cvqcPrivate3_bitValue_xor (a b : Bool) :
    cvqcPrivate3_bitValue (xor a b) = cvqcPrivate3_bitValue a + cvqcPrivate3_bitValue b := by
  cases a <;> cases b <;> decide

private theorem cvqcPrivate3_bitValue_and (a b : Bool) : cvqcPrivate3_bitValue (a && b) = cvqcPrivate3_bitValue a * cvqcPrivate3_bitValue b := by
  cases a <;> cases b <;> decide

private theorem cvqcPrivate3_parity_preserved (a b : Bits 4) :
    (∑ j : Fin 4, cvqcPrivate3_bitValue (backward a j) * cvqcPrivate3_bitValue (backwardReverseControls b j)) =
      ∑ j : Fin 4, cvqcPrivate3_bitValue (a j) * cvqcPrivate3_bitValue (b j) := by
  simp [Fin.sum_univ_four, backward, backwardReverseControls]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private theorem cvqcPrivate3_sign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    PauliBinary.sign (∑ j ∈ s, f j) = ∏ j ∈ s, PauliBinary.sign (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, PauliBinary.sign_add, ih]

private theorem cvqcPrivate3_fourPairs_hadamardPair (x : Bits 8) :
    fourPairs hadamardPair x =
      (1 / 2 : ℂ) ^ 4 * PauliBinary.sign (∑ j : Fin 4, cvqcPrivate3_bitValue (firstHalf x j) * cvqcPrivate3_bitValue (secondHalf x j)) := by
  have hEntry (a b : Bool) :
      hadamardPair a b = (1 / 2 : ℂ) * PauliBinary.sign (cvqcPrivate3_bitValue a * cvqcPrivate3_bitValue b) := by
    rw [← cvqcPrivate3_bitValue_and]
    cases a <;> cases b <;> simp [hadamardPair, cvqcPrivate3_bitValue]
  simp only [fourPairs, hEntry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, cvqcPrivate3_sign_sum]

/-- The honest four-Hadamard-pair input is fixed before measurement. -/
theorem run_hadamardWord_fourPairs : runLayer hadamardWord (fourPairs hadamardPair) = fourPairs hadamardPair := by
  funext x
  rw [run_hadamardWord_apply, cvqcPrivate3_fourPairs_hadamardPair, cvqcPrivate3_fourPairs_hadamardPair, firstHalf_pairBits,
    secondHalf_pairBits, cvqcPrivate3_parity_preserved]

/-- Forward propagation of the four bit-flip components in the paper's table. -/
def propagatedX (x : Bits 4) : Bits 4 :=
  ![xor (x 0) (x 2), xor (x 1) (x 0), x 2, xor (x 3) (x 2)]

/-- Forward propagation of the four phase-flip components in the paper's table. -/
def propagatedZ (z : Bits 4) : Bits 4 :=
  ![xor (z 0) (z 1), z 1, xor (xor (z 0) (z 1)) (xor (z 2) (z 3)), z 3]

private theorem cvqcPrivate3_bitValue_injective : Function.Injective cvqcPrivate3_bitValue := by
  intro a b
  cases a <;> cases b <;> decide

private theorem cvqcPrivate3_backward_propagatedX (x a : Bits 4) :
    backward (fun j => xor (x j) (propagatedX a j)) = fun j => xor (backward x j) (a j) := by
  funext j
  apply cvqcPrivate3_bitValue_injective
  fin_cases j <;> simp [backward, propagatedX] <;> ring_nf
  all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private theorem cvqcPrivate3_backwardReverseControls_propagatedZ (x a : Bits 4) :
    backwardReverseControls (fun j => xor (x j) (propagatedZ a j)) =
      fun j => xor (backwardReverseControls x j) (a j) := by
  funext j
  apply cvqcPrivate3_bitValue_injective
  fin_cases j <;> simp [backwardReverseControls, propagatedZ] <;> ring_nf
  all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]

private theorem cvqcPrivate3_backward_phase (z x : Bits 4) :
    (∑ j : Fin 4, cvqcPrivate3_bitValue (z j) * cvqcPrivate3_bitValue (backward x j)) =
      ∑ j : Fin 4, cvqcPrivate3_bitValue (propagatedZ z j) * cvqcPrivate3_bitValue (x j) := by
  simp [Fin.sum_univ_four, backward, propagatedZ]
  ring

private theorem cvqcPrivate3_backwardReverseControls_phase (z x : Bits 4) :
    (∑ j : Fin 4, cvqcPrivate3_bitValue (z j) * cvqcPrivate3_bitValue (backwardReverseControls x j)) =
      ∑ j : Fin 4, cvqcPrivate3_bitValue (propagatedX z j) * cvqcPrivate3_bitValue (x j) := by
  simp [Fin.sum_univ_four, backwardReverseControls, propagatedX]
  ring

/-- Raw amplitude action of a binary Pauli label in X-then-Z matrix-product order. -/
def xzAction (a z : Bits 4) (ψ : QState 4) : QState 4 :=
  fun x =>
    let y : Bits 4 := fun j => xor (x j) (a j)
    PauliBinary.sign (∑ j : Fin 4, cvqcPrivate3_bitValue (z j) * cvqcPrivate3_bitValue (y j)) * ψ y

/-- Exact propagation of arbitrary binary Pauli labels through the three-CNOT circuit. -/
theorem run_word_xzAction (a z : Bits 4) (ψ : QState 4) :
    runLayer word (xzAction a z ψ) = xzAction (propagatedX a) (propagatedZ z) (runLayer word ψ) := by
  funext x
  rw [run_word_apply, xzAction, xzAction, run_word_apply]
  dsimp only
  simp_rw [← congrFun (cvqcPrivate3_backward_propagatedX x a)]
  rw [cvqcPrivate3_backward_phase]

/-- Reversing controls interchanges the two propagation patterns. -/
theorem run_reverseControlsWord_xzAction (a z : Bits 4) (ψ : QState 4) :
    runLayer reverseControlsWord (xzAction a z ψ) =
      xzAction (propagatedZ a) (propagatedX z) (runLayer reverseControlsWord ψ) := by
  funext x
  rw [run_reverseControlsWord_apply, xzAction, xzAction, run_reverseControlsWord_apply]
  dsimp only
  simp_rw [← congrFun (cvqcPrivate3_backwardReverseControls_propagatedZ x a)]
  rw [cvqcPrivate3_backwardReverseControls_phase]

section OneBadZero

open QAlgorithms.Stabilizer

/-- The other three inputs are zero. The faulty input is an arbitrary vector, so it can
include coherent terms from an arbitrary local operator applied to its input. -/
def faultyZeroInput (i : Fin 4) (bad : Bool → ℂ) : QState 4 :=
  fun x => if ∀ j : Fin 4, j ≠ i → x j = false then bad (x i) else 0

/-- The two logical Z checks for zero-state distillation. The X measurement on copy 3
has both outcomes accepted. -/
def acceptZero (ψ : QState 4) : QState 4 :=
  fun x => if x 1 = false ∧ x 3 = false then ψ x else 0

/-- Kept bit under the paper's output Pauli for a zero input, with zero-based copy indices.
The output Z component fixes the ideal zero vector. -/
def zeroOutputBit (i : Fin 4) (q : Bits 4) : Bool := ![q 1, false, q 3, false] i

private theorem cvqcPrivate3_xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem cvqcPrivate3_check_survivor (i : Fin 4) (x q : Bits 4)
    (h₁ : x 1 = false) (h₃ : x 3 = false) (h₀ : q 0 = false)
    (hInput : ∀ j : Fin 4, j ≠ i → backward (fun j => xor (x j) (q j)) j = false) :
    x 0 = zeroOutputBit i q := by
  fin_cases i
  · have hA := hInput 1 (by decide)
    have hB := hInput 2 (by decide)
    simp [backward, h₁, h₀] at hA hB
    simpa [zeroOutputBit, hB, cvqcPrivate3_xor_eq_false_iff, eq_comm] using hA
  · have hA := hInput 0 (by decide)
    have hB := hInput 2 (by decide)
    simp [backward, h₀] at hA hB
    simpa [zeroOutputBit, hB] using hA
  · have hA := hInput 0 (by decide)
    have hB := hInput 3 (by decide)
    simp [backward, h₃, h₀] at hA hB
    simpa [zeroOutputBit] using hA.trans hB.symm
  · have hA := hInput 0 (by decide)
    have hB := hInput 2 (by decide)
    simp [backward, h₀] at hA hB
    simpa [zeroOutputBit, hB] using hA

/-- Every measured Pauli acts as its computational-basis translation with a scalar
coefficient. Keep the scalar explicit so the coherent one-bad input can be treated directly. -/
noncomputable def withMeasuredPauli (P : PauliString 4) (ψ : QState 4) : QState 4 :=
  (act P.toMatrix (WithLp.toLp 2 ψ)).ofLp

private theorem cvqcPrivate3_measuredPauli_pullback (P : PauliString 4) (ψ : QState 4) (x : Bits 4) :
    let y := (PauliBinary.bitsEquiv 4).symm x
    let q := bitsOfZMod (PauliBinary.xWord P)
    withMeasuredPauli P ψ x =
      PauliBinary.scalar P * PauliBinary.sign (PauliBinary.zWord P ⬝ᵥ (y + PauliBinary.xWord P)) *
        ψ (fun j => xor (x j) (q j)) := by
  let y := (PauliBinary.bitsEquiv 4).symm x
  let q := PauliBinary.xWord P
  have hy : bitsOfZMod y = x := (PauliBinary.bitsEquiv 4).apply_symm_apply x
  have hAdd : bitsOfZMod (y + q) = fun j => xor (x j) (bitsOfZMod q j) := by
    rw [← hy]
    funext j
    have hCoord : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide
    exact hCoord (y j) (q j)
  have hAct := PauliBinary.act_apply P (WithLp.toLp 2 ψ) y
  change _ = PauliBinary.scalar P * PauliBinary.sign (PauliBinary.zWord P ⬝ᵥ (y + q)) *
    ψ (bitsOfZMod (y + q)) at hAct
  rw [hAdd, hy] at hAct
  exact hAct

private theorem cvqcPrivate3_accepted_zero_support (i : Fin 4) (bad : Bool → ℂ) (P : PauliString 4)
    (hP : P.ops 0 = .I) (x : Bits 4)
    (hx : x 0 ≠ zeroOutputBit i (bitsOfZMod (PauliBinary.xWord P))) :
    acceptZero (withMeasuredPauli P (runLayer word (faultyZeroInput i bad))) x = 0 := by
  unfold acceptZero
  split
  · rename_i h
    rw [cvqcPrivate3_measuredPauli_pullback, run_word_apply]
    let q := bitsOfZMod (PauliBinary.xWord P)
    have hq : q 0 = false := by simp [q, bitsOfZMod, PauliBinary.xWord, PauliBinary.xBit, hP]
    have hBad : ¬ ∀ j : Fin 4, j ≠ i → backward (fun j => xor (x j) (q j)) j = false :=
      fun hIn => hx (cvqcPrivate3_check_survivor i x q h.1 h.2 hq hIn)
    dsimp only [q] at hBad
    rw [faultyZeroInput, if_neg hBad, mul_zero]
  · rfl

/-- In the accepted branch with one arbitrary bad zero-state input, the survivor factors
as the prescribed replacement output. The measured factor may be zero. -/
theorem oneBadZero_accepted (i : Fin 4) (bad : Bool → ℂ) (P : PauliString 4) (hP : P.ops 0 = .I) :
    ∃ measured : (Fin 3 → Bool) → ℂ,
      ∀ x, acceptZero (withMeasuredPauli P (runLayer word (faultyZeroInput i bad))) x =
        (if x 0 = zeroOutputBit i (bitsOfZMod (PauliBinary.xWord P)) then 1 else 0) *
        measured (fun j => x j.succ) := by
  let b := zeroOutputBit i (bitsOfZMod (PauliBinary.xWord P))
  let out := acceptZero (withMeasuredPauli P (runLayer word (faultyZeroInput i bad)))
  refine ⟨fun y => out (Fin.cons b y), ?_⟩
  intro x
  change out x = (if x 0 = b then 1 else 0) * out (Fin.cons b fun j => x j.succ)
  by_cases hx : x 0 = b
  · have hRebuild : Fin.cons b (fun j => x j.succ) = x := by
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa using hx.symm
      · simp
    rw [if_pos hx, one_mul, hRebuild]
  · rw [if_neg hx, zero_mul]
    exact cvqcPrivate3_accepted_zero_support i bad P hP x hx

end OneBadZero

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationSyndromes


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

/-- A fault label supported on a single one of the four input copies. -/
def oneCopy {A : Type*} [Zero A] (i : Fin 4) (p : A) : Fin 4 → A :=
  fun j => if j = i then p else 0

/-- The bit-flip row of the propagation table acting on whole binary words. -/
def propagateXLabels {A : Type*} [Add A] (x : Fin 4 → A) : Fin 4 → A :=
  ![x 0 + x 2, x 1 + x 0, x 2, x 3 + x 2]

/-- The phase-flip row of the propagation table acting on whole binary words. -/
def propagateZLabels {A : Type*} [Add A] (z : Fin 4 → A) : Fin 4 → A :=
  ![z 0 + z 1, z 1, (z 0 + z 1) + (z 2 + z 3), z 3]

/-- Replacement X and Z labels obtained from the fixed Paulis on measured copies. -/
def replacementLabels {A : Type*} [Zero A] (i : Fin 4) (qx qz : Fin 4 → A) : A × A :=
  (![qx 1, 0, qx 3, 0] i, ![qz 2, qz 2, 0, 0] i)

/-- The three accepting checks make the propagated survivor and the replacement differ
only by labels in the respective X and Z stabilizer groups. -/
theorem oneBad_labels_mod_stabilizers {A : Type*} [AddGroup A] (sx sz : AddSubgroup A)
    (i : Fin 4) (x z : A) (qx qz : Fin 4 → A)
    (h₁ : propagateXLabels (oneCopy i x) 1 + qx 1 ∈ sx)
    (h₂ : propagateZLabels (oneCopy i z) 2 + qz 2 ∈ sz)
    (h₃ : propagateXLabels (oneCopy i x) 3 + qx 3 ∈ sx) :
    propagateXLabels (oneCopy i x) 0 + (replacementLabels i qx qz).1 ∈ sx ∧
    propagateZLabels (oneCopy i z) 0 + (replacementLabels i qx qz).2 ∈ sz := by
  fin_cases i <;> simp [oneCopy, propagateXLabels, propagateZLabels, replacementLabels] at h₁ h₂ h₃ ⊢
  · exact ⟨h₁, h₂⟩
  · exact h₂
  · exact h₃

private theorem cvqcPrivate4_cssWord_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

/-- Uniform superposition over a binary shift stabilizer space, up to an overall scale. -/
noncomputable def cssAmplitudes {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (scale : ℂ) : (Fin n → ZMod 2) → ℂ := by
  classical
  exact fun x => if x ∈ V then scale else 0

/-- X-label shift and Z-label character of a CSS state in binary basis coordinates. -/
noncomputable def cssWithPauli {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (scale : ℂ)
    (a z : Fin n → ZMod 2) : (Fin n → ZMod 2) → ℂ :=
  fun x => PauliBinary.sign (z ⬝ᵥ (x + a)) * cssAmplitudes V scale (x + a)

/-- Stabilizer-equivalent corrections produce the same CSS pure state up to one phase. -/
theorem cssWithPauli_eq_of_labels_mod_stabilizers {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2))
    (scale : ℂ) (a b z w : Fin n → ZMod 2)
    (hShift : a + b ∈ V) (hPhase : ∀ v ∈ V, (z + w) ⬝ᵥ v = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ cssWithPauli V scale a z = c • cssWithPauli V scale b w := by
  refine ⟨PauliBinary.sign (z ⬝ᵥ (a + b)), ?_, ?_⟩
  · obtain h | h := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (z ⬝ᵥ (a + b))
    all_goals simp [h]
  · funext x
    have hTranslate : x + a = x + b + (a + b) := by
      calc
        _ = (x + a) + 0 := by rw [add_zero]
        _ = (x + a) + (b + b) := by rw [cvqcPrivate4_cssWord_add_self]
        _ = _ := by abel
    have he : x + a ∈ V ↔ x + b ∈ V := by
      rw [hTranslate]
      exact V.add_mem_cancel_right hShift
    by_cases hx : x + b ∈ V
    · have hp := hPhase (x + b) hx
      rw [add_dotProduct] at hp
      have hEq : z ⬝ᵥ (x + b) = w ⬝ᵥ (x + b) := by
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hp
      simp only [cssWithPauli, cssAmplitudes, if_pos hx, if_pos (he.mpr hx), Pi.smul_apply, smul_eq_mul]
      rw [hTranslate, dotProduct_add, hEq, PauliBinary.sign_add]
      ring
    · simp only [cssWithPauli, cssAmplitudes, if_neg hx, if_neg (fun h => hx (he.mp h)), mul_zero,
        Pi.smul_apply, smul_zero]

/-- The Z-label stabilizers of a binary CSS uniform state. -/
def cssPhaseStabilizers {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) : AddSubgroup (Fin n → ZMod 2) where
  carrier := {z | ∀ v ∈ V, z ⬝ᵥ v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb v hv
    exact (add_dotProduct a b v).trans (by simp [ha v hv, hb v hv])
  neg_mem' := by
    intro a ha v hv
    exact (neg_dotProduct a v).trans (by simp [ha v hv])

/-- The computational-basis check projects onto the support defined by the Z checks. -/
noncomputable def cssCheckZ {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2))
    (ψ : (Fin n → ZMod 2) → ℂ) : (Fin n → ZMod 2) → ℂ := by
  classical
  exact fun x => if x ∈ V then ψ x else 0

/-- The complementary-basis check projects onto the joint +1 subspace of the X shifts.
It is the average of the shifts over the binary X stabilizer group. -/
noncomputable def cssCheckX {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2))
    (ψ : (Fin n → ZMod 2) → ℂ) : (Fin n → ZMod 2) → ℂ := by
  classical
  exact fun x => (∑ v : V, ψ (x + v.val)) / Fintype.card V

open scoped Classical in
theorem cssCheckZ_withPauli {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z : Fin n → ZMod 2) :
    cssCheckZ V (cssWithPauli V s a z) = if a ∈ V then cssWithPauli V s a z else 0 := by
  classical
  funext x
  by_cases ha : a ∈ V
  · rw [if_pos ha]
    have h : x + a ∈ V ↔ x ∈ V := V.add_mem_cancel_right ha
    by_cases hx : x ∈ V
    · simp [cssCheckZ, hx]
    · simp [cssCheckZ, cssWithPauli, cssAmplitudes, hx, h]
  · rw [if_neg ha]
    by_cases hx : x ∈ V
    · have h : x + a ∉ V := fun h => ha ((V.add_mem_cancel_left hx).mp h)
      simp [cssCheckZ, cssWithPauli, cssAmplitudes, hx, h]
    · simp [cssCheckZ, hx]

private theorem cvqcPrivate4_cssWithPauli_translate {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z x v : Fin n → ZMod 2) (hv : v ∈ V) :
    cssWithPauli V s a z (x + v) =
      PauliBinary.sign (z ⬝ᵥ v) * cssWithPauli V s a z x := by
  classical
  have he : x + v + a = x + a + v := by abel
  have hm : x + a + v ∈ V ↔ x + a ∈ V := V.add_mem_cancel_right hv
  have hA : cssAmplitudes V s (x + a + v) = cssAmplitudes V s (x + a) := by
    unfold cssAmplitudes
    exact if_congr hm rfl rfl
  unfold cssWithPauli
  rw [he, hA, dotProduct_add, PauliBinary.sign_add]
  ring

open scoped Classical in
theorem cssCheckX_withPauli {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z : Fin n → ZMod 2) :
    cssCheckX V (cssWithPauli V s a z) =
      if z ∈ cssPhaseStabilizers V then cssWithPauli V s a z else 0 := by
  classical
  funext x
  by_cases hz : z ∈ cssPhaseStabilizers V
  · rw [if_pos hz]
    change ∀ v ∈ V, z ⬝ᵥ v = 0 at hz
    simp only [cssCheckX, cvqcPrivate4_cssWithPauli_translate V s a z x _ (Subtype.property _),
      hz _ (Subtype.property _), PauliBinary.sign_zero, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hCard : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · rw [if_neg hz]
    change ¬ ∀ v ∈ V, z ⬝ᵥ v = 0 at hz
    push Not at hz
    obtain ⟨v, hv, hzv⟩ := hz
    let vV : V := ⟨v, hv⟩
    let f : V → ℂ := fun u => cssWithPauli V s a z (x + u.val)
    have hSign : PauliBinary.sign (z ⬝ᵥ v) = -1 := by simp [PauliBinary.sign, hzv]
    have hShift (u : V) : f (u + vV) = -f u := by
      change cssWithPauli V s a z (x + (u.val + v)) = -cssWithPauli V s a z (x + u.val)
      rw [← add_assoc, cvqcPrivate4_cssWithPauli_translate _ _ _ _ _ _ hv, hSign, neg_one_mul]
    have he : (∑ u : V, f (u + vV)) = ∑ u : V, f u :=
      Fintype.sum_equiv (Equiv.addRight vV) _ _ (fun _ => rfl)
    simp_rw [hShift, Finset.sum_neg_distrib] at he
    change (∑ u : V, f u) / (Fintype.card V : ℂ) = 0
    have hZero : (∑ u : V, f u) = 0 := by linear_combination (-1 / 2 : ℂ) * he
    rw [hZero, zero_div]

/-- One fixed-Pauli accepted component, split into the kept and measured registers. -/
noncomputable def cssOneBadComponent {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (i : Fin 4) (x z : Fin n → ZMod 2) (qx qz : Fin 4 → Fin n → ZMod 2)
    (u : Fin n → ZMod 2) (v : Fin 3 → Fin n → ZMod 2) : ℂ :=
  let ax := propagateXLabels (oneCopy i x)
  let az := propagateZLabels (oneCopy i z)
  let keep := cssWithPauli V s (ax 0) (az 0)
  let m₁ := cssCheckZ V (cssWithPauli V s (ax 1 + qx 1) (az 1 + qz 1))
  let m₂ := cssCheckX V (cssWithPauli V s (ax 2 + qx 2) (az 2 + qz 2))
  let m₃ := cssCheckZ V (cssWithPauli V s (ax 3 + qx 3) (az 3 + qz 3))
  keep u * m₁ (v 0) * m₂ (v 1) * m₃ (v 2)

/-- With at most one Pauli-faulty copy, the three CSS checks either kill the whole
component, or permit replacement of the survivor by the fixed measured-Pauli byproduct.
The component is written in the common CSS basis after CNOT propagation. -/
theorem cssOneBad_accepted_survivor {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (i : Fin 4) (x z : Fin n → ZMod 2) (qx qz : Fin 4 → Fin n → ZMod 2) :
    let r := replacementLabels i qx qz
    ∃ measured : (Fin 3 → Fin n → ZMod 2) → ℂ, ∀ u v,
      cssOneBadComponent V s i x z qx qz u v = cssWithPauli V s r.1 r.2 u * measured v := by
  classical
  let ax := propagateXLabels (oneCopy i x)
  let az := propagateZLabels (oneCopy i z)
  let r := replacementLabels i qx qz
  dsimp only
  change ∃ measured : (Fin 3 → Fin n → ZMod 2) → ℂ, ∀ u v,
    cssWithPauli V s (ax 0) (az 0) u * cssCheckZ V (cssWithPauli V s (ax 1 + qx 1) (az 1 + qz 1)) (v 0) *
      cssCheckX V (cssWithPauli V s (ax 2 + qx 2) (az 2 + qz 2)) (v 1) *
      cssCheckZ V (cssWithPauli V s (ax 3 + qx 3) (az 3 + qz 3)) (v 2) =
      cssWithPauli V s r.1 r.2 u * measured v
  by_cases h₁ : ax 1 + qx 1 ∈ V
  · by_cases h₂ : az 2 + qz 2 ∈ cssPhaseStabilizers V
    · by_cases h₃ : ax 3 + qx 3 ∈ V
      · obtain ⟨hx, hz⟩ := oneBad_labels_mod_stabilizers V (cssPhaseStabilizers V) i x z qx qz h₁ h₂ h₃
        obtain ⟨c, _, he⟩ := cssWithPauli_eq_of_labels_mod_stabilizers V s _ _ _ _ hx hz
        change cssWithPauli V s (ax 0) (az 0) = c • cssWithPauli V s r.1 r.2 at he
        refine ⟨fun v => c * cssWithPauli V s (ax 1 + qx 1) (az 1 + qz 1) (v 0) *
          cssWithPauli V s (ax 2 + qx 2) (az 2 + qz 2) (v 1) *
          cssWithPauli V s (ax 3 + qx 3) (az 3 + qz 3) (v 2), ?_⟩
        intro u v
        simp only [cssCheckZ_withPauli, cssCheckX_withPauli, if_pos h₁, if_pos h₂, if_pos h₃, he,
          Pi.smul_apply, smul_eq_mul]
        ring
      · exact ⟨0, fun u v => by simp [cssCheckZ_withPauli, if_neg h₃]⟩
    · exact ⟨0, fun u v => by simp [cssCheckX_withPauli, if_neg h₂]⟩
  · exact ⟨0, fun u v => by simp [cssCheckZ_withPauli, if_neg h₁]⟩

/-- Coherent linearity keeps the same survivor for a superposition of one-copy Pauli faults.
The residual amplitudes are summed before taking probabilities. -/
theorem cssOneBad_coherent_accepted_survivor {n : ℕ} {α : Type*} [Fintype α]
    (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ) (i : Fin 4)
    (x z : α → Fin n → ZMod 2) (qx qz : Fin 4 → Fin n → ZMod 2) (coeff : α → ℂ) :
    let r := replacementLabels i qx qz
    ∃ measured : (Fin 3 → Fin n → ZMod 2) → ℂ, ∀ u v,
      (∑ k, coeff k * cssOneBadComponent V s i (x k) (z k) qx qz u v) =
        cssWithPauli V s r.1 r.2 u * measured v := by
  dsimp only
  choose measured h using fun k : α => cssOneBad_accepted_survivor V s i (x k) (z k) qx qz
  refine ⟨fun v => ∑ k, coeff k * measured k v, ?_⟩
  intro u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h k u v]
  ring

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationTransversal


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

/-- The binary-basis pullback when the three CNOTs are applied independently at each
aligned coordinate of the four copies. -/
def transversalBackward {n : ℕ} (x : Fin 4 → Fin n → ZMod 2) : Fin 4 → Fin n → ZMod 2 :=
  ![x 0 + x 2, x 1 + (x 0 + x 2), x 2, x 3 + x 2]

theorem transversalBackward_coordinate {n : ℕ} (x : Fin 4 → Fin n → ZMod 2) (copy : Fin 4) (j : Fin n) :
    decide (transversalBackward x copy j = 1) = backward (fun k => decide (x k j = 1)) copy := by
  have h : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide
  fin_cases copy <;> simp [transversalBackward, backward, h]

private theorem cvqcPrivate5_transversalBackward_add {n : ℕ} (x y : Fin 4 → Fin n → ZMod 2) :
    transversalBackward (x + y) = transversalBackward x + transversalBackward y := by
  funext j k
  fin_cases j <;> simp [transversalBackward] <;> abel

private theorem cvqcPrivate5_transversalBackward_propagatedX {n : ℕ} (x : Fin 4 → Fin n → ZMod 2) :
    transversalBackward (propagateXLabels x) = x := by
  funext j k
  fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
  all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private theorem cvqcPrivate5_propagateX_transversalBackward {n : ℕ} (x : Fin 4 → Fin n → ZMod 2) :
    propagateXLabels (transversalBackward x) = x := by
  funext j k
  fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
  all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private theorem cvqcPrivate5_transversalBackward_all_mem {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2))
    (x : Fin 4 → Fin n → ZMod 2) : (∀ j, transversalBackward x j ∈ V) ↔ ∀ j, x j ∈ V := by
  constructor
  · intro h j
    rw [← cvqcPrivate5_propagateX_transversalBackward x]
    fin_cases j <;> simp [propagateXLabels, h, V.add_mem]
  · intro h j
    fin_cases j <;> simp [transversalBackward, h, V.add_mem]

private theorem cvqcPrivate5_transversalBackward_phase {n : ℕ} (z x : Fin 4 → Fin n → ZMod 2) :
    (∑ j : Fin 4, z j ⬝ᵥ transversalBackward x j) =
      ∑ j : Fin 4, propagateZLabels z j ⬝ᵥ x j := by
  simp [Fin.sum_univ_four, transversalBackward, propagateZLabels, dotProduct_add, add_dotProduct]
  ring

/-- The four-copy tensor product, allowing a separate Pauli on each copy. -/
noncomputable def fourCSSWithPauli {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z : Fin 4 → Fin n → ZMod 2) (x : Fin 4 → Fin n → ZMod 2) : ℂ :=
  ∏ j : Fin 4, cssWithPauli V s (a j) (z j) (x j)

private theorem cvqcPrivate5_sign_sum {I : Type*} (s : Finset I) (f : I → ZMod 2) :
    PauliBinary.sign (∑ j ∈ s, f j) = ∏ j ∈ s, PauliBinary.sign (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, PauliBinary.sign_add, ih]

open scoped Classical in
private theorem cvqcPrivate5_fourCSSWithPauli_formula {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z x : Fin 4 → Fin n → ZMod 2) :
    fourCSSWithPauli V s a z x =
      if ∀ j : Fin 4, (x + a) j ∈ V
      then PauliBinary.sign (∑ j : Fin 4, z j ⬝ᵥ (x + a) j) * s ^ 4 else 0 := by
  by_cases h : ∀ j : Fin 4, (x + a) j ∈ V
  · rw [if_pos h]
    have hMem (j : Fin 4) : x j + a j ∈ V := h j
    simp only [fourCSSWithPauli, cssWithPauli, cssAmplitudes, if_pos (hMem _), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, cvqcPrivate5_sign_sum, Pi.add_apply]
  · rw [if_neg h, fourCSSWithPauli]
    push Not at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have hNe : x j + a j ∉ V := hj
    simp [cssWithPauli, cssAmplitudes, hNe]

/-- Propagate labels for every physical coordinate at once in the common CSS basis. -/
theorem fourCSSWithPauli_transversalBackward {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z x : Fin 4 → Fin n → ZMod 2) :
    fourCSSWithPauli V s a z (transversalBackward x) =
      fourCSSWithPauli V s (propagateXLabels a) (propagateZLabels z) x := by
  classical
  rw [cvqcPrivate5_fourCSSWithPauli_formula, cvqcPrivate5_fourCSSWithPauli_formula]
  have he : transversalBackward x + a = transversalBackward (x + propagateXLabels a) := by
    rw [cvqcPrivate5_transversalBackward_add, cvqcPrivate5_transversalBackward_propagatedX]
  rw [he]
  by_cases h : ∀ j : Fin 4, (x + propagateXLabels a) j ∈ V
  · rw [if_pos ((cvqcPrivate5_transversalBackward_all_mem V _).mpr h), if_pos h, cvqcPrivate5_transversalBackward_phase]
  · rw [if_neg (fun ht => h ((cvqcPrivate5_transversalBackward_all_mem V _).mp ht)), if_neg h]

/-- In the common CSS basis, four identical ideal inputs are unchanged before checks. -/
theorem fourCSS_ideal_transversalBackward {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (x : Fin 4 → Fin n → ZMod 2) :
    (∏ j : Fin 4, cssAmplitudes V s (transversalBackward x j)) =
      ∏ j : Fin 4, cssAmplitudes V s (x j) := by
  have hx : propagateXLabels (0 : Fin 4 → Fin n → ZMod 2) = 0 := by
    funext j
    fin_cases j <;> simp [propagateXLabels]
  have hz : propagateZLabels (0 : Fin 4 → Fin n → ZMod 2) = 0 := by
    funext j
    fin_cases j <;> simp [propagateZLabels]
  simpa only [hx, hz, fourCSSWithPauli, cssWithPauli, Pi.zero_apply, zero_dotProduct,
    PauliBinary.sign_zero, one_mul, add_zero] using fourCSSWithPauli_transversalBackward V s 0 0 x

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RegularRepresentationStability


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

private def cvqcPrivate6_stackRows {I A B : Type*} (K : I → Matrix B A ℂ) : Matrix (I × B) A ℂ :=
  Matrix.of fun p a => K p.1 p.2 a

private theorem cvqcPrivate6_stackRows_adjoint_mul {I A B : Type*} [Fintype I] [Fintype B]
    (K : I → Matrix B A ℂ) : (cvqcPrivate6_stackRows K)ᴴ * cvqcPrivate6_stackRows K = ∑ i, (K i)ᴴ * K i := by
  ext a b
  simp only [cvqcPrivate6_stackRows, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]

private theorem cvqcPrivate6_refMass_stackRows {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (ρ : Matrix A A ℂ) (K : I → Matrix B A ℂ) :
    refMass ρ (cvqcPrivate6_stackRows K) = ∑ i, refMass ρ (K i) := by
  simp only [refMass, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    cvqcPrivate6_stackRows, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.re_sum]

private theorem cvqcPrivate6_refMass_real_smul_operator {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix A A ℂ) (K : Matrix B A ℂ) (r : ℝ) :
    refMass ρ (r • K) = r ^ 2 * refMass ρ K := by
  simp only [refMass, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  ring

/-- The two group registers of the Gowers–Hatami isometry, before its Fourier
change of basis. This is Definition 3.17 of Holler and Natarajan. -/
noncomputable def groupDilation {G A : Type*} [Group G] [Fintype G]
    (f : G → Matrix A A ℂ) : Matrix ((G × G) × A) A ℂ :=
  cvqcPrivate6_stackRows fun p : G × G => (Fintype.card G : ℝ)⁻¹ • f (p.2 * p.1⁻¹)

theorem groupDilation_mulVec_entry {G A : Type*} [Group G] [Fintype G] [Fintype A]
    (f : G → Matrix A A ℂ) (ψ : A → ℂ) (g h : G) (a : A) :
    (groupDilation f *ᵥ ψ) ((g, h), a) =
      (Fintype.card G : ℝ)⁻¹ • (f (h * g⁻¹) *ᵥ ψ) a := by
  change (((Fintype.card G : ℝ)⁻¹ • f (h * g⁻¹)) *ᵥ ψ) a = _
  rw [Matrix.smul_mulVec, Pi.smul_apply]

theorem groupDilation_isometry {G A : Type*} [Group G] [Fintype G] [Fintype A] [DecidableEq A]
    (f : G → Matrix A A ℂ) (hf : ∀ g, (f g)ᴴ * f g = 1) : (groupDilation f)ᴴ * groupDilation f = 1 := by
  have hCard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [groupDilation, cvqcPrivate6_stackRows_adjoint_mul, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hf, Finset.sum_const, Finset.card_univ, Fintype.card_prod]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hScale : (↑(Fintype.card G * Fintype.card G) : ℝ) *
      ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) = 1 := by
    push_cast
    field_simp
  rw [hScale, one_smul]

private def cvqcPrivate6_groupDilationPerm {G A : Type*} [Group G] (g : G) : Equiv.Perm ((G × G) × A) :=
  ((Equiv.mulLeft g).prodCongr (Equiv.refl G)).prodCongr (Equiv.refl A)

/-- Left translation on the Fourier register, with both other registers untouched. -/
def groupDilationAction {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (g : G) : Matrix ((G × G) × A) ((G × G) × A) ℂ :=
  (cvqcPrivate6_groupDilationPerm g⁻¹).permMatrix ℂ

theorem groupDilationAction_entry {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (g : G) (p q : (G × G) × A) :
    groupDilationAction g p q = if ((g⁻¹ * p.1.1, p.1.2), p.2) = q then 1 else 0 := by
  rcases p with ⟨⟨x, y⟩, z⟩
  simp [groupDilationAction, PEquiv.toMatrix_apply, cvqcPrivate6_groupDilationPerm]

theorem groupDilationAction_one {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A] :
    (groupDilationAction (1 : G) : Matrix ((G × G) × A) ((G × G) × A) ℂ) = 1 := by
  have he : (cvqcPrivate6_groupDilationPerm (1 : G) : Equiv.Perm ((G × G) × A)) = 1 := by
    apply Equiv.ext
    rintro ⟨⟨t, u⟩, a⟩
    change ((1 * t, u), a) = ((t, u), a)
    rw [one_mul]
  simp only [groupDilationAction, inv_one, he, Matrix.permMatrix_one]

theorem groupDilationAction_mul {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    [Fintype G] [Fintype A] (g h : G) :
    (groupDilationAction (g * h) : Matrix ((G × G) × A) ((G × G) × A) ℂ) =
      groupDilationAction g * groupDilationAction h := by
  have he : cvqcPrivate6_groupDilationPerm (g * h)⁻¹ =
      (cvqcPrivate6_groupDilationPerm h⁻¹ : Equiv.Perm ((G × G) × A)) * cvqcPrivate6_groupDilationPerm g⁻¹ := by
    apply Equiv.ext
    rintro ⟨⟨t, u⟩, a⟩
    simp [cvqcPrivate6_groupDilationPerm, Equiv.Perm.mul_apply, _root_.mul_inv_rev, mul_assoc]
  simp only [groupDilationAction, he, Matrix.permMatrix_mul]

theorem groupDilationAction_adjoint {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (g : G) :
    ((groupDilationAction g : Matrix ((G × G) × A) ((G × G) × A) ℂ))ᴴ =
      groupDilationAction g⁻¹ := by
  have hi : (cvqcPrivate6_groupDilationPerm g⁻¹ : Equiv.Perm ((G × G) × A))⁻¹ = cvqcPrivate6_groupDilationPerm g := by
    apply Equiv.ext
    rintro ⟨⟨t, u⟩, a⟩
    change (((g⁻¹)⁻¹ * t, u), a) = ((g * t, u), a)
    rw [inv_inv]
  rw [groupDilationAction, Matrix.conjTranspose_permMatrix, hi, groupDilationAction, inv_inv]

/-- If all candidate group words use the same signed phase convention, the
regular-representation dilation lies exactly in the corresponding sector. -/
theorem groupDilation_central_sign {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (c : G)
    (hSign : ∀ g, f (g * c) = -f g) :
    groupDilationAction c * groupDilation f = -groupDilation f := by
  have hPerm : groupDilationAction c * groupDilation f =
      (groupDilation f).submatrix (cvqcPrivate6_groupDilationPerm c⁻¹) id :=
    PEquiv.toMatrix_toPEquiv_mul (cvqcPrivate6_groupDilationPerm c⁻¹) (groupDilation f)
  rw [hPerm]
  ext ⟨⟨t, u⟩, k⟩ j
  change ((Fintype.card G : ℝ)⁻¹ • f (u * (c⁻¹ * t)⁻¹)) k j =
    -(((Fintype.card G : ℝ)⁻¹ • f (u * t⁻¹)) k j)
  have hArg : u * (c⁻¹ * t)⁻¹ = (u * t⁻¹) * c := by simp [_root_.mul_inv_rev, mul_assoc]
  rw [hArg, hSign, smul_neg, Matrix.neg_apply]

/-- The minus sector of a central involution on the regular-representation
register, with both spectator registers retained. -/
noncomputable def groupDilationMinusSector {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (c : G) : Matrix ((G × G) × A) ((G × G) × A) ℂ :=
  (1 / 2 : ℂ) • (1 - groupDilationAction c)

theorem groupDilationMinusSector_adjoint {G A : Type*} [Group G] [DecidableEq G] [DecidableEq A]
    (c : G) (hc : c * c = 1) :
    ((groupDilationMinusSector c : Matrix ((G × G) × A) ((G × G) × A) ℂ))ᴴ =
      groupDilationMinusSector c := by
  have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  simp [groupDilationMinusSector, Matrix.conjTranspose_smul, groupDilationAction_adjoint, hi]

theorem groupDilationMinusSector_square {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (c : G) (hc : c * c = 1) :
    (groupDilationMinusSector c : Matrix ((G × G) × A) ((G × G) × A) ℂ) *
      groupDilationMinusSector c = groupDilationMinusSector c := by
  let L : Matrix ((G × G) × A) ((G × G) × A) ℂ := groupDilationAction c
  have hL : L * L = 1 := by
    dsimp only [L]
    rw [← groupDilationAction_mul, hc, groupDilationAction_one]
  change ((1 / 2 : ℂ) • (1 - L)) * ((1 / 2 : ℂ) • (1 - L)) = (1 / 2 : ℂ) • (1 - L)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hL]
  module

theorem groupDilationMinusSector_commutes {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (c g : G) (hc : c * g = g * c) :
    (groupDilationMinusSector c : Matrix ((G × G) × A) ((G × G) × A) ℂ) *
      groupDilationAction g = groupDilationAction g * groupDilationMinusSector c := by
  simp only [groupDilationMinusSector, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, ← groupDilationAction_mul, hc]

theorem groupDilationMinusSector_fixes {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (c : G)
    (hSign : ∀ g, f (g * c) = -f g) :
    groupDilationMinusSector c * groupDilation f = groupDilation f := by
  let B := (G × G) × A
  let R : Matrix B B ℂ := groupDilationAction c
  let V := groupDilation f
  ext p q
  have hRow : (∑ i, R p i * V i q) = -V p q :=
    congrFun (congrFun (groupDilation_central_sign f c hSign) p) q
  have hId : (∑ i, (1 : Matrix B B ℂ) p i * V i q) = V p q := by
    simp [Matrix.one_apply]
  change (∑ i, (1 / 2 : ℂ) * ((1 : Matrix B B ℂ) p i - R p i) * V i q) = V p q
  simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hRow, hId]
  ring

/-- The squared intertwining error of the explicit dilation equals the uniform
average multiplication defect on the input density, without a square-root loss.
This is the regular-representation form of Holler–Natarajan Theorem 3.1. -/
theorem groupDilation_intertwining_mass {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (g : G) (ρ : Matrix A A ℂ) :
    refMass ρ (groupDilation f * f g - groupDilationAction g * groupDilation f) =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, refMass ρ (f h * f g - f (h * g)) := by
  let c : ℝ := (Fintype.card G : ℝ)⁻¹
  have hCard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAction : groupDilation f * f g - groupDilationAction g * groupDilation f =
      cvqcPrivate6_stackRows fun p : G × G => c • (f (p.2 * p.1⁻¹) * f g - f ((p.2 * p.1⁻¹) * g)) := by
    have hPerm : groupDilationAction g * groupDilation f =
        (groupDilation f).submatrix (cvqcPrivate6_groupDilationPerm g⁻¹) id :=
      PEquiv.toMatrix_toPEquiv_mul (cvqcPrivate6_groupDilationPerm g⁻¹) (groupDilation f)
    rw [hPerm]
    ext ⟨⟨t, u⟩, k⟩ j
    have hArg : u * (g⁻¹ * t)⁻¹ = (u * t⁻¹) * g := by
      simp [_root_.mul_inv_rev, mul_assoc]
    have hPermAt : (cvqcPrivate6_groupDilationPerm g⁻¹ : Equiv.Perm ((G × G) × A)) ((t, u), k) =
        ((g⁻¹ * t, u), k) := rfl
    simp only [groupDilation, Matrix.submatrix_apply, hPermAt, id_eq, cvqcPrivate6_stackRows, Matrix.sub_apply,
      Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_sub, Complex.real_smul, Finset.mul_sum,
      hArg]
    congr 1
    apply Finset.sum_congr rfl
    intro _ _
    ring
  rw [hAction, cvqcPrivate6_refMass_stackRows, Fintype.sum_prod_type]
  simp only [cvqcPrivate6_refMass_real_smul_operator, ← Finset.mul_sum]
  have hReindex (t : G) : (∑ u : G, refMass ρ (f (u * t⁻¹) * f g - f ((u * t⁻¹) * g))) =
      ∑ h, refMass ρ (f h * f g - f (h * g)) :=
    Fintype.sum_equiv (Equiv.mulRight t⁻¹) _ _ (fun _ => rfl)
  simp only [hReindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
  rw [← mul_assoc]
  have hs : ((Fintype.card G : ℝ)⁻¹) ^ 2 * (Fintype.card G : ℝ) = (Fintype.card G : ℝ)⁻¹ := by
    field_simp
  rw [hs]

/-- The intertwining identity persists after the unitary change of basis used in
the noncommutative Fourier transform. The hypothesis is precisely unitarity of
the full transformation, including its identity action on the untouched registers. -/
theorem groupDilation_fourier_intertwining {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (f : G → Matrix A A ℂ) (g : G) (ρ : Matrix A A ℂ)
    (Q : Matrix ((G × G) × A) ((G × G) × A) ℂ) (hQ : Qᴴ * Q = 1) :
    let V := Q * groupDilation f
    let R := Q * groupDilationAction g * Qᴴ
    refMass ρ (V * f g - R * V) = (Fintype.card G : ℝ)⁻¹ * ∑ h, refMass ρ (f h * f g - f (h * g)) := by
  let V := Q * groupDilation f
  let L : Matrix ((G × G) × A) ((G × G) × A) ℂ := groupDilationAction g
  let R := Q * L * Qᴴ
  let D := groupDilation f * f g - L * groupDilation f
  have hFrame : R * V = Q * (L * groupDilation f) := by
    calc
      _ = Q * (L * ((Qᴴ * Q) * groupDilation f)) := by simp only [R, V, Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.one_mul]
  have hKey : V * f g - R * V = Q * D := by
    simp only [hFrame, D, V, Matrix.mul_sub, Matrix.mul_assoc]
  have hTrace : refMass ρ (Q * D) = refMass ρ D := by
    have hMatrix : (Q * D) * ρ * (Q * D)ᴴ = Q * (D * ρ * Dᴴ) * Qᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [refMass, refMass, hMatrix, Matrix.trace_mul_comm (Q * (D * ρ * Dᴴ)),
      ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  change refMass ρ (V * f g - R * V) = _
  rw [hKey, hTrace]
  exact groupDilation_intertwining_mass f g ρ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationCounting


set_option autoImplicit false

namespace QSampVerif

/-- A complete distillation tree with a plaintext-fault label at each node. The node label
records the fault status after its block has been processed on an accepting branch. -/
inductive DistillationTree (arity : ℕ) : ℕ → Type
  | leaf (bad : Bool) : DistillationTree arity 0
  | node {height : ℕ} (bad : Bool) (children : Fin arity → DistillationTree arity height) :
      DistillationTree arity (height + 1)

namespace DistillationTree

variable {arity height : ℕ}

/-- Fault status of the root. -/
def rootBad : DistillationTree arity height → Bool
  | .leaf bad => bad
  | .node bad _ => bad

/-- The original number of bad leaf copies. -/
def badLeafCount : {h : ℕ} → DistillationTree arity h → ℕ
  | _, .leaf bad => if bad then 1 else 0
  | _, .node _ children => ∑ i, (children i).badLeafCount

/-- The local accepted-block rule. A surviving bad parent requires at least two bad children. -/
def obeysFaultRule : {h : ℕ} → DistillationTree arity h → Prop
  | _, .leaf _ => True
  | _, .node bad children =>
      (bad = true → 2 ≤ (Finset.univ.filter fun i => (children i).rootBad).card) ∧
        ∀ i, (children i).obeysFaultRule

/-- The counting lemmas of Sections 7 and 10 apply to both the four-input and fourteen-input
trees. From the local fault rule, a bad root at depth `height` requires `2^height` bad leaves. -/
theorem pow_le_badLeafCount (T : DistillationTree arity height) (hRule : T.obeysFaultRule)
    (hRoot : T.rootBad = true) : 2 ^ height ≤ T.badLeafCount := by
  induction T with
  | leaf bad =>
    have hBad : bad = true := hRoot
    simp [badLeafCount, hBad]
  | @node h bad children ih =>
    obtain ⟨hNode, hChildren⟩ := hRule
    let badChildren := (Finset.univ : Finset (Fin arity)).filter (fun i => (children i).rootBad)
    have hCard : 2 ≤ badChildren.card := hNode hRoot
    calc
      _ ≤ badChildren.card * 2 ^ h := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hCard
      _ = ∑ _i ∈ badChildren, 2 ^ h := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ badChildren, (children i).badLeafCount := by
        apply Finset.sum_le_sum
        intro i hi
        exact ih i (hChildren i) (Finset.mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- In the four-input case the same bound is the square root of the number of leaves. -/
theorem sqrt_le_badLeafCount (T : DistillationTree 4 height) (hRule : T.obeysFaultRule)
    (hRoot : T.rootBad = true) : (4 ^ height).sqrt ≤ T.badLeafCount := by
  rw [show (4 : ℕ) ^ height = (2 ^ height) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; rfl,
    Nat.sqrt_eq']
  exact pow_le_badLeafCount T hRule hRoot

end DistillationTree

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HighWeightRejection


set_option autoImplicit false

namespace QSampVerif

private theorem cvqcPrivate8_choose_half_bound (n m : ℕ) :
    (n.choose m : ℝ) ≤ (1 / 2 : ℝ) ^ m * ((2 * n).choose m : ℕ) := by
  have hNat : 2 ^ m * n.descFactorial m ≤ (2 * n).descFactorial m := by
    have hPow : (2 : ℕ) ^ m = ∏ _i ∈ Finset.range m, 2 := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      hPow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i _
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hNat
  have hReal : (2 : ℝ) ^ m * ((m.factorial : ℝ) * n.choose m) ≤
      (m.factorial : ℝ) * (2 * n).choose m := by exact_mod_cast hNat
  have hFactorial : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hChoose : (2 : ℝ) ^ m * n.choose m ≤ ((2 * n).choose m : ℕ) := by
    apply (mul_le_mul_iff_right₀ hFactorial).mp
    simpa [mul_left_comm, mul_assoc] using hReal
  rw [one_div, inv_pow, inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hChoose)

/-- A uniformly chosen half of `U` contains a fixed subset `A` with probability at most
`2^(-|A|)`. This bounds the probability that every detectable attacked copy is real. -/
theorem uniform_half_contains_le {V : Type*} [DecidableEq V] (U A : Finset V) (n : ℕ)
    (hU : U.card = 2 * n) (hA : A ⊆ U) :
    (((U.powersetCard n).filter (A ⊆ ·)).card : ℝ) / (U.powersetCard n).card ≤
      (1 / 2 : ℝ) ^ A.card := by
  by_cases hm : A.card ≤ n
  · rw [Finset.card_filter_powersetCard_subset A U n hA hm, Finset.card_powersetCard, hU]
    have hm' : A.card ≤ 2 * n := by omega
    have hn : n ≤ 2 * n := by omega
    have hIdentity : ((2 * n).choose n : ℝ) * (n.choose A.card : ℝ) =
        ((2 * n).choose A.card : ℝ) * ((2 * n - A.card).choose (n - A.card) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := 2 * n) hm
    have hM : (0 : ℝ) < (2 * n).choose A.card := by exact_mod_cast Nat.choose_pos hm'
    have hN : (0 : ℝ) < (2 * n).choose n := by exact_mod_cast Nat.choose_pos hn
    have hRatio : (((2 * n - A.card).choose (n - A.card) : ℝ) / (2 * n).choose n) =
        ((n.choose A.card : ℝ) / (2 * n).choose A.card) := by
      apply (div_eq_div_iff hN.ne' hM.ne').mpr
      simpa [mul_comm] using hIdentity.symm
    rw [hRatio]
    exact (div_le_iff₀ hM).mpr (cvqcPrivate8_choose_half_bound n A.card)
  · have hEmpty : (U.powersetCard n).filter (A ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hSize, hSub⟩ := Finset.mem_filter.mp hS
      exact hm ((Finset.card_le_card hSub).trans_eq (Finset.mem_powersetCard.mp hSize).2)
    simp only [hEmpty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private theorem cvqcPrivate8_powerset_weight_sum {V : Type*} [DecidableEq V] (A : Finset V) (a : ℝ) :
    (∑ S ∈ A.powerset, a ^ S.card) = (1 + a) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert v A hNotMem ih =>
    rw [Finset.sum_powerset_insert hNotMem, Finset.card_insert_of_notMem hNotMem]
    have hInsert (S : Finset V) (hS : S ∈ A.powerset) : a ^ (insert v S).card = a * a ^ S.card := by
      rw [Finset.card_insert_of_notMem (fun hv => hNotMem ((Finset.mem_powerset.mp hS) hv)), pow_succ']
    rw [Finset.sum_congr rfl hInsert, ← Finset.mul_sum, ih, pow_succ']
    ring

/-- In the cut-and-choose counting experiment, `A` is the fixed set of attacked copies.
Presampling independent detectable colors makes their detectable subset uniform in `A.powerset`.
Acceptance requires that every detectable copy lie in the real half, giving the stronger
`(3/4)^|A|` estimate before the paper's exponential relaxation. -/
theorem cutAndChoose_accept_le {V : Type*} [DecidableEq V] (U A : Finset V) (n : ℕ)
    (hU : U.card = 2 * n) (hA : A ⊆ U) :
    (1 / 2 : ℝ) ^ A.card * (∑ S ∈ A.powerset,
      (((U.powersetCard n).filter (S ⊆ ·)).card : ℝ) / (U.powersetCard n).card) ≤
      (3 / 4 : ℝ) ^ A.card := by
  calc
    _ ≤ (1 / 2 : ℝ) ^ A.card * ∑ S ∈ A.powerset, (1 / 2 : ℝ) ^ S.card := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun S hS => uniform_half_contains_le U S n hU
        ((Finset.mem_powerset.mp hS).trans hA)
    _ = _ := by rw [cvqcPrivate8_powerset_weight_sum, ← mul_pow]; norm_num

/-- The counting model for a fixed high-weight Pauli history gives the rejection estimate in
Section 6. The detectable color at each attacked copy may be chosen as either color that
forces rejection. If both colors reject, designating just one only enlarges acceptance. -/
theorem cutAndChoose_highWeight_accept_le {V : Type*} [DecidableEq V] (U A : Finset V)
    (n : ℕ) (h : ℝ) (hh : h ≤ A.card) (hU : U.card = 2 * n) (hA : A ⊆ U) :
    (1 / 2 : ℝ) ^ A.card * (∑ S ∈ A.powerset,
      (((U.powersetCard n).filter (S ⊆ ·)).card : ℝ) / (U.powersetCard n).card) ≤
      2 * Real.exp (-h / 16) := by
  have hBase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  calc
    _ ≤ (3 / 4 : ℝ) ^ A.card := cutAndChoose_accept_le U A n hU hA
    _ ≤ Real.exp (-(1 / 4)) ^ A.card := pow_le_pow_left₀ (by norm_num) hBase _
    _ = Real.exp (-(A.card : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-h / 16) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) A.card])
    _ ≤ _ := by linarith [Real.exp_pos (-h / 16)]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PaddedEvalTest


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

noncomputable section

/-- Ordered report padding is an embedding of the exact ciphertext outcomes. -/
def paddedOutcome {m reports : ℕ} (hFit : m ≤ reports) : Qubits m ↪ Qubits reports where
  toFun := fun a i => if h : i.val < m then a ⟨i.val, h⟩ else false
  inj' := by
    intro a b hab
    funext i
    have h := congrFun hab (Fin.castLEEmb hFit i)
    change (if hm : i.val < m then a ⟨i.val, hm⟩ else false) =
      (if hm : i.val < m then b ⟨i.val, hm⟩ else false) at h
    simpa only [dif_pos i.isLt, Fin.eta] using h

theorem paddedOutcome_take {m reports : ℕ} (hFit : m ≤ reports) (a : Qubits m) :
    (List.ofFn (paddedOutcome hFit a)).take m = List.ofFn a := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hFit]
  · intro i hi hj
    have h : i < m := by simpa using hj
    simp only [List.getElem_take, List.getElem_ofFn]
    change (if hm : i < m then a ⟨i, hm⟩ else false) = a ⟨i, h⟩
    rw [dif_pos h]

/-- Measuring the copy of the Eval report on a padded ciphertext bank induces
this projection on the original joint Eval and reference vector. -/
def paddedProject {reports r : ℕ} (E : EvalCircuit) (hFit : E.outW.length ≤ reports)
    (a : Qubits reports) (φ : JVec E.N r) : JVec E.N r :=
  fun p => if paddedOutcome hFit (fun i => p.1 (E.outW.get i)) = a then φ p else 0

theorem paddedProject_on_image {reports r : ℕ} (E : EvalCircuit) (hFit : E.outW.length ≤ reports)
    (a : Qubits E.outW.length) (φ : JVec E.N r) :
    paddedProject E hFit (paddedOutcome hFit a) φ = jproject E.outW a φ := by
  funext p
  apply if_congr ?_ rfl rfl
  exact (paddedOutcome hFit).injective.eq_iff.trans funext_iff

theorem paddedProject_outside {reports r : ℕ} (E : EvalCircuit) (hFit : E.outW.length ≤ reports)
    (a : Qubits reports) (φ : JVec E.N r) (ha : a ∉ Set.range (paddedOutcome hFit)) :
    paddedProject E hFit a φ = 0 := by
  funext p
  have h : paddedOutcome hFit (fun i => p.1 (E.outW.get i)) ≠ a := fun h => ha ⟨_, h⟩
  exact if_neg h

/-- Removing the fixed zero suffix before decryption exactly preserves each
test on the classical label and retained reference. -/
theorem padded_reference_test {reports r : ℕ} (E : EvalCircuit) (hFit : E.outW.length ≤ reports)
    (φ : JVec E.N r) (M : Str → Matrix (Qubits r) (Qubits r) ℂ) :
    (∑ a : Qubits reports,
      expR (paddedProject E hFit a φ) (M ((List.ofFn a).take E.outW.length))) =
    ∑ a : Qubits E.outW.length, expR (jproject E.outW a φ) (M (List.ofFn a)) := by
  classical
  let F (a : Qubits reports) := expR (paddedProject E hFit a φ) (M ((List.ofFn a).take E.outW.length))
  let image := Finset.univ.map (paddedOutcome hFit)
  change ∑ a, F a = _
  have hSum : (∑ a ∈ image, F a) = ∑ a, F a := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro a _ ha
    have hOutside : a ∉ Set.range (paddedOutcome hFit) := by
      rintro ⟨u, rfl⟩
      exact ha (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩)
    change expR (paddedProject E hFit a φ) _ = 0
    rw [paddedProject_outside E hFit a φ hOutside]
    simp [expR]
  rw [← hSum]
  change (∑ a ∈ Finset.univ.map (paddedOutcome hFit), F a) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  change expR (paddedProject E hFit (paddedOutcome hFit a) φ)
    (M ((List.ofFn (paddedOutcome hFit a)).take E.outW.length)) = _
  rw [paddedProject_on_image, paddedOutcome_take]

/-- Specialize the padding identity to the exact correctness test of a scheme. -/
theorem padded_evalTest {reports k r : ℕ} (S : QFHEScheme) (E : EvalCircuit)
    (hFit : E.outW.length ≤ reports) (ψ : JVec k r) (sk : Str)
    (M : Str → Matrix (Qubits r) (Qubits r) ℂ) :
    (∑ a : Qubits reports,
      expR (paddedProject E hFit a (liftRun E.circ (initEval E k ψ)))
        (M (S.dec sk ((List.ofFn a).take E.outW.length)))) =
    evalTest S E k ψ sk M :=
  padded_reference_test E hFit _ (M ∘ S.dec sk)

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ShuffleSampling


set_option autoImplicit false

namespace QSampVerif

/-- A permutation rank using mixed radices. The outer digit chooses the image of zero;
the remaining digits encode the permutation on the remaining elements after the swap. -/
def permutationRank : (n : ℕ) → Equiv.Perm (Fin n) ≃ Fin n.factorial
  | 0 => by
    change Equiv.Perm (Fin 0) ≃ Fin 1
    exact
      { toFun := fun _ => 0
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
  | n + 1 => Equiv.Perm.decomposeFin.trans
      ((Equiv.prodCongr (Equiv.refl _) (permutationRank n)).trans
        (finProdFinEquiv.trans (finCongr (Nat.factorial_succ n).symm)))

/-- Use a fixed fair-bit ticket to sample a permutation. `extra` counts the bits beyond the
ceiling base-two logarithm of the number of permutations. -/
def approximateShuffle (n extra : ℕ) (i : Fin (2 ^ (Nat.clog 2 n.factorial + extra))) :
    Equiv.Perm (Fin n) :=
  haveI : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  (permutationRank n).symm (residueTicket i)

private theorem cvqcPrivate10_ticketLaw_equiv {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} [NeZero n] (rank : α ≃ Fin n) :
    finiteTvDist (fun x : α => (Fintype.card {i : Fin (2 ^ k) // rank.symm (residueTicket i) = x} : ℝ) /
      (2 ^ k : ℕ)) (fun _ => 1 / n) ≤ (n : ℝ) / (2 * 2 ^ k) := by
  have hCard (j : Fin n) : Fintype.card {i : Fin (2 ^ k) // rank.symm (residueTicket i) = rank.symm j} =
      Fintype.card {i : Fin (2 ^ k) // residueTicket i = j} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ : Fin (2 ^ k) => rank.symm.apply_eq_iff_eq)
  unfold finiteTvDist
  rw [← rank.symm.sum_comp]
  simp_rw [hCard]
  exact residueTicket_totalVariation_le k n

private theorem cvqcPrivate10_ticket_precision {n extra : ℕ} :
    (n : ℝ) / (2 * 2 ^ (Nat.clog 2 n + extra)) ≤ (2 ^ (extra + 1) : ℝ)⁻¹ := by
  have hn : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide) n
  calc
    _ ≤ (2 : ℝ) ^ Nat.clog 2 n / (2 * 2 ^ (Nat.clog 2 n + extra)) :=
      div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by rw [pow_add, pow_succ]; field_simp

/-- The fixed-bit implementation of the secret shuffle in Protocol 14.1 is within
`2^(-extra-1)` total variation of an exact uniform shuffle. -/
theorem approximateShuffle_tv_le (n extra : ℕ) :
    finiteTvDist (fun π : Equiv.Perm (Fin n) =>
      (Fintype.card {i : Fin (2 ^ (Nat.clog 2 n.factorial + extra)) // approximateShuffle n extra i = π} : ℝ) /
        (2 ^ (Nat.clog 2 n.factorial + extra) : ℕ)) (fun _ => 1 / (n.factorial : ℝ)) ≤
      (2 ^ (extra + 1) : ℝ)⁻¹ := by
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  exact (cvqcPrivate10_ticketLaw_equiv (k := Nat.clog 2 n.factorial + extra) (permutationRank n)).trans cvqcPrivate10_ticket_precision

/-- Count selected entries of a binary word, starting at its first coordinate. -/
def selectionCount : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w => (if w 0 then 1 else 0) + selectionCount n (Fin.tail w)

theorem selectionCount_eq_card (n : ℕ) (w : Fin n → Bool) :
    selectionCount n w = (Finset.univ.filter fun i => w i).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp [selectionCount]
  | succ n ih =>
    rw [selectionCount, ih, Fin.sum_univ_succ]
    rfl

/-- A subset of `Fin n` of fixed size `k`, represented by its membership bits. -/
abbrev FixedSelection (n k : ℕ) := {w : Fin n → Bool // selectionCount n w = k}

private theorem cvqcPrivate10_selectionCount_zero (n : ℕ) (w : Fin n → Bool) (h : selectionCount n w = 0) :
    w = fun _ => false := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [selectionCount] at h
    have hHead : w 0 = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hw
      simp [hw] at h
    have hTail : Fin.tail w = fun _ => false := ih _ (by simpa [hHead] using h)
    rw [← Fin.cons_self_tail w, hHead, hTail]
    exact funext (Fin.cases rfl fun _ => rfl)

private theorem cvqcPrivate10_selectionCount_empty (n : ℕ) : selectionCount n (fun _ => false) = 0 := by
  rw [selectionCount_eq_card]
  simp

private def cvqcPrivate10_splitSelection (n k : ℕ) : FixedSelection (n + 1) (k + 1) ≃
    FixedSelection n k ⊕ FixedSelection n (k + 1) where
  toFun w :=
    if h : w.val 0 = true then
      .inl ⟨Fin.tail w.val, by
        have hw := w.property
        simp only [selectionCount, h, if_true] at hw
        omega⟩
    else
      .inr ⟨Fin.tail w.val, by simpa [selectionCount, Bool.eq_false_of_not_eq_true h] using w.property⟩
  invFun
    | .inl w => ⟨Fin.cons true w.val, by simp [selectionCount, w.property, Nat.add_comm]⟩
    | .inr w => ⟨Fin.cons false w.val, by simp [selectionCount, w.property]⟩
  left_inv w := by
    dsimp
    by_cases h : w.val 0 = true
    · simp only [dif_pos h]
      apply Subtype.ext
      exact (congrArg (fun bit => Fin.cons bit (Fin.tail w.val)) h.symm).trans (Fin.cons_self_tail _)
    · simp only [dif_neg h]
      apply Subtype.ext
      exact (congrArg (fun bit => Fin.cons bit (Fin.tail w.val))
        (Bool.eq_false_of_not_eq_true h).symm).trans (Fin.cons_self_tail _)
  right_inv w := by
    cases w <;> simp

/-- Binomial ranking records whether the first element is present, then ranks the tail. -/
def selectionRank : (n k : ℕ) → FixedSelection n k ≃ Fin (n.choose k)
  | n, 0 => by
    rw [Nat.choose_zero_right]
    exact
      { toFun := fun _ => 0
        invFun := fun _ => ⟨fun _ => false, cvqcPrivate10_selectionCount_empty n⟩
        left_inv := fun w => Subtype.ext (cvqcPrivate10_selectionCount_zero n w.val w.property).symm
        right_inv := fun _ => Subsingleton.elim _ _ }
  | 0, k + 1 => by
    rw [Nat.choose_zero_succ]
    exact
      { toFun := fun w => False.elim (Nat.succ_ne_zero k w.property.symm)
        invFun := Fin.elim0
        left_inv := fun w => False.elim (Nat.succ_ne_zero k w.property.symm)
        right_inv := fun i => Fin.elim0 i }
  | n + 1, k + 1 => (cvqcPrivate10_splitSelection n k).trans
      ((Equiv.sumCongr (selectionRank n k) (selectionRank n (k + 1))).trans
        (finSumFinEquiv.trans (finCongr (Nat.choose_succ_succ n k).symm)))

/-- Sample a fixed-size subset from a fair-bit ticket by unranking its residue. -/
def approximateSelection (n k extra : ℕ) (hk : k ≤ n)
    (i : Fin (2 ^ (Nat.clog 2 (n.choose k) + extra))) : FixedSelection n k :=
  haveI : NeZero (n.choose k) := ⟨(Nat.choose_pos hk).ne'⟩
  (selectionRank n k).symm (residueTicket i)

/-- The secret trap-set draw, with `k = n / 2`, is a special case of this fixed-bit sampler
and its total variation estimate. -/
theorem approximateSelection_tv_le (n k extra : ℕ) (hk : k ≤ n) :
    finiteTvDist (fun w : FixedSelection n k =>
      (Fintype.card {i : Fin (2 ^ (Nat.clog 2 (n.choose k) + extra)) // approximateSelection n k extra hk i = w} : ℝ) /
        (2 ^ (Nat.clog 2 (n.choose k) + extra) : ℕ)) (fun _ => 1 / (n.choose k : ℝ)) ≤
      (2 ^ (extra + 1) : ℝ)⁻¹ := by
  have : NeZero (n.choose k) := ⟨(Nat.choose_pos hk).ne'⟩
  exact (cvqcPrivate10_ticketLaw_equiv (k := Nat.clog 2 (n.choose k) + extra) (selectionRank n k)).trans cvqcPrivate10_ticket_precision

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PriorityShuffle


set_option autoImplicit false

namespace QSampVerif

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Break priority collisions by the original position, so every tape
defines a permutation. -/
def priorityBefore (a : Fin n → α) (i j : Fin n) : Prop :=
  a i < a j ∨ a i = a j ∧ i < j

instance (a : Fin n → α) (i j : Fin n) : Decidable (priorityBefore a i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

theorem priorityBefore_irrefl (a : Fin n → α) (i : Fin n) : ¬ priorityBefore a i i := by
  simp [priorityBefore]

theorem priorityBefore_trans (a : Fin n → α) {i j k : Fin n} (h : priorityBefore a i j)
    (h' : priorityBefore a j k) : priorityBefore a i k := by
  rcases h with h | ⟨h,e⟩
  · rcases h' with h' | ⟨h',_⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl (h.trans_le h'.le)
  · rcases h' with h' | ⟨h',e'⟩
    · exact Or.inl (h.le.trans_lt h')
    · exact Or.inr ⟨h.trans h',e.trans e'⟩

theorem priorityBefore_total (a : Fin n → α) {i j : Fin n} (h : i ≠ j) :
    priorityBefore a i j ∨ priorityBefore a j i := by
  rcases lt_trichotomy (a i) (a j) with hA | hA | hA
  · exact Or.inl (Or.inl hA)
  · exact (lt_or_gt_of_ne h).imp (fun h => Or.inr ⟨hA,h⟩) (fun h => Or.inr ⟨hA.symm,h⟩)
  · exact Or.inr (Or.inl hA)

def priorityRank (a : Fin n → α) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => priorityBefore a j i)).card

theorem priorityRank_lt_of_before (a : Fin n → α) {i j : Fin n} (h : priorityBefore a i j) :
    priorityRank a i < priorityRank a j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact priorityBefore_trans a hk h
  · intro heq
    have hj : i ∈ Finset.univ.filter (fun k => priorityBefore a k j) := by simpa using h
    rw [← heq] at hj
    exact priorityBefore_irrefl a i (by simpa using hj)

theorem priorityRank_lt (a : Fin n → α) (i : Fin n) : priorityRank a i < n := by
  have h := Finset.card_lt_card (s := Finset.univ.filter (fun j => priorityBefore a j i))
    (t := Finset.univ) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun he =>
      priorityBefore_irrefl a i (by have h := Finset.mem_univ i; rw [← he] at h; simpa using h)⟩)
  simpa [priorityRank] using h

/-- The permutation sends each position to its rank among the priorities. -/
noncomputable def priorityOrder (a : Fin n → α) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨priorityRank a i,priorityRank_lt a i⟩) (Finite.injective_iff_bijective.mp (by
    intro i j he
    by_contra h
    have hv : priorityRank a i = priorityRank a j := congrArg Fin.val he
    rcases priorityBefore_total a h with hi | hj
    · exact (priorityRank_lt_of_before a hi).ne hv
    · exact (priorityRank_lt_of_before a hj).ne hv.symm))

@[simp] theorem priorityOrder_val (a : Fin n → α) (i : Fin n) : (priorityOrder a i).val = priorityRank a i := rfl

private theorem cvqcPrivate11_priorityBefore_of_injective {a : Fin n → α} (ha : Function.Injective a) (i j : Fin n) :
    priorityBefore a i j ↔ a i < a j := by
  constructor
  · rintro (h | ⟨he,h⟩)
    · exact h
    · exact (h.ne (ha he)).elim
  · exact Or.inl

theorem priorityOrder_precomp {a : Fin n → α} (ha : Function.Injective a) (π : Equiv.Perm (Fin n)) :
    priorityOrder (a ∘ π) = π.trans (priorityOrder a) := by
  ext i
  simp only [priorityOrder_val,Equiv.trans_apply,priorityRank]
  apply Finset.card_bijective π π.bijective
  intro j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,cvqcPrivate11_priorityBefore_of_injective (ha.comp π.injective),
    cvqcPrivate11_priorityBefore_of_injective ha,Function.comp_apply]

private def cvqcPrivate11_distinctPriorityFiber (α : Type*) [LinearOrder α] (π : Equiv.Perm (Fin n)) :=
  {a : Fin n → α // Function.Injective a ∧ priorityOrder a = π}

private def cvqcPrivate11_distinctPriorityFiberEquiv (π ρ : Equiv.Perm (Fin n)) :
    cvqcPrivate11_distinctPriorityFiber α π ≃ cvqcPrivate11_distinctPriorityFiber α ρ where
  toFun a := ⟨a.val ∘ (ρ.trans π.symm),a.property.1.comp (ρ.trans π.symm).injective,by
    rw [priorityOrder_precomp a.property.1,a.property.2,Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.trans_refl]⟩
  invFun a := ⟨a.val ∘ (π.trans ρ.symm),a.property.1.comp (π.trans ρ.symm).injective,by
    rw [priorityOrder_precomp a.property.1,a.property.2,Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.trans_refl]⟩
  left_inv a := by apply Subtype.ext; funext i; simp [Function.comp_def]
  right_inv a := by apply Subtype.ext; funext i; simp [Function.comp_def]

theorem distinctPriority_count_eq [Fintype α] (π ρ : Equiv.Perm (Fin n)) :
    Nat.card {a : Fin n → α // Function.Injective a ∧ priorityOrder a = π} =
      Nat.card {a : Fin n → α // Function.Injective a ∧ priorityOrder a = ρ} :=
  Nat.card_congr (cvqcPrivate11_distinctPriorityFiberEquiv π ρ)

section Distribution

variable [Fintype α]

open scoped BigOperators

noncomputable def priorityCollision (α : Type*) [LinearOrder α] [Fintype α] (n : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin n → α => ¬ Function.Injective a)).card : ℝ) / Fintype.card (Fin n → α)

noncomputable def priorityLaw (α : Type*) [LinearOrder α] [Fintype α] (n : ℕ) (π : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin n → α => priorityOrder a = π)).card : ℝ) / Fintype.card (Fin n → α)

/-- Away from collisions every permutation receives the same mass.
The colliding tapes account for the entire deviation from a uniform shuffle. -/
theorem priorityLaw_tv_le [Nonempty α] :
    finiteTvDist (priorityLaw α n) (fun _ => 1/(Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ≤ priorityCollision α n := by
  classical
  let good := Finset.univ.filter (fun a : Fin n → α => Function.Injective a)
  let bad := Finset.univ.filter (fun a : Fin n → α => ¬ Function.Injective a)
  let c (s : Finset (Fin n → α)) (π : Equiv.Perm (Fin n)) := (s.filter (fun a => priorityOrder a = π)).card
  let total := (Fintype.card (Fin n → α) : ℝ)
  let k := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hTotal : 0 < total := by dsimp [total]; exact_mod_cast Fintype.card_pos
  have hK : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  have hSum (s : Finset (Fin n → α)) : (∑ π : Equiv.Perm (Fin n), (c s π : ℝ)) = s.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := priorityOrder) (s := s) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hEq (π ρ : Equiv.Perm (Fin n)) : c good π = c good ρ := by
    have h := distinctPriority_count_eq (α := α) π ρ
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    simpa only [c,good,Finset.filter_filter,and_comm] using h
  have hGood (π : Equiv.Perm (Fin n)) : (c good π : ℝ) = good.card/k := by
    apply (eq_div_iff hK.ne').mpr
    rw [← hSum good]
    simp only [hEq _ π,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,k,mul_comm]
  have hSplit (s : Finset (Fin n → α)) :
      (s.filter (fun a => Function.Injective a)).card + (s.filter (fun a => ¬ Function.Injective a)).card = s.card :=
    Finset.card_filter_add_card_filter_not (fun a => Function.Injective a)
  have hGB : (good.card : ℝ) + bad.card = total := by
    change (good.card : ℝ) + bad.card = (Fintype.card (Fin n → α) : ℝ)
    exact_mod_cast (by simpa only [Finset.card_univ] using hSplit (Finset.univ : Finset (Fin n → α)))
  have hLaw (π : Equiv.Perm (Fin n)) : priorityLaw α n π = (c good π+c bad π : ℝ)/total := by
    unfold priorityLaw
    congr 1
    exact_mod_cast (by
      simpa only [c,good,bad,Finset.filter_filter,and_comm] using (hSplit (Finset.univ.filter (fun a => priorityOrder a = π))).symm)
  have hUniform : 1/k = (good.card/k+bad.card/k)/total := by
    rw [← add_div,hGB]
    field_simp
  have hPoint (π : Equiv.Perm (Fin n)) : |priorityLaw α n π - 1/k| ≤ (c bad π : ℝ)/total + bad.card/k/total := by
    rw [hLaw π,hGood π,hUniform]
    have hCancel : (good.card/k+c bad π)/total - (good.card/k+bad.card/k)/total =
        (c bad π : ℝ)/total - bad.card/k/total := by ring
    rw [hCancel]
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (c bad π : ℝ)/total by positivity,show 0 ≤ (bad.card : ℝ)/k/total by positivity]
  rw [finiteTvDist,one_div_mul_eq_div]
  change (∑ π, |priorityLaw α n π - 1/k|) / 2 ≤ (bad.card : ℝ)/total
  calc
    _ ≤ (∑ π : Equiv.Perm (Fin n), ((c bad π : ℝ)/total + bad.card/k/total)) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => hPoint π) (by norm_num)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,hSum bad,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change (bad.card / total + k * (bad.card / k / total)) / 2 = _
      field_simp
      ring

private def cvqcPrivate11_priorityPairEquiv (i j : Fin n) (h : i ≠ j) :
    (Fin n → α) ≃ {a : Fin n → α // a i = a j} × α where
  toFun a := ⟨⟨Function.update a j (a i),by simp [h]⟩,a j⟩
  invFun a := Function.update a.1.val j a.2
  left_inv a := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  right_inv a := by
    apply Prod.ext
    · apply Subtype.ext
      funext k
      by_cases hk : k = j <;> simp [hk,h,a.1.property]
    · simp

private theorem cvqcPrivate11_priorityPair_card (i j : Fin n) (h : i ≠ j) :
    (Fintype.card {a : Fin n → α // a i = a j} : ℝ) * Fintype.card α = Fintype.card (Fin n → α) := by
  have he := Fintype.card_congr (cvqcPrivate11_priorityPairEquiv (α := α) i j h)
  rw [Fintype.card_prod] at he
  exact_mod_cast he.symm

/-- Each distinct pair collides with probability `1 / card α`.
The quadratic union bound will use `α = Fin (2^b)` on independent fair words. -/
theorem priorityCollision_le [Nonempty α] : priorityCollision α n ≤ (n : ℝ)^2 / Fintype.card α := by
  classical
  let bad := Finset.univ.filter (fun a : Fin n → α => ¬ Function.Injective a)
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let fiber (p : Fin n × Fin n) := Finset.univ.filter (fun a : Fin n → α => a p.1 = a p.2)
  let T := (Fintype.card (Fin n → α) : ℝ)
  let m := (Fintype.card α : ℝ)
  have hT : 0 < T := by dsimp [T]; exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have hSub : bad ⊆ pairs.biUnion fiber := by
    intro a ha
    have hInj := (Finset.mem_filter.mp ha).2
    simp only [Function.Injective,not_forall] at hInj
    obtain ⟨i,j,he,hn⟩ := hInj
    exact Finset.mem_biUnion.mpr ⟨(i,j),by simp [pairs,hn],by simp [fiber,he]⟩
  have hFiber (p : Fin n × Fin n) (hp : p ∈ pairs) : (fiber p).card / T = 1/m := by
    have hd : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have h := cvqcPrivate11_priorityPair_card (α := α) p.1 p.2 hd
    rw [Fintype.card_subtype] at h
    change (fiber p).card * m = T at h
    apply (div_eq_iff hT.ne').mpr
    rw [← h]
    field_simp
  have hPair : pairs.card ≤ n^2 := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p => p.1 ≠ p.2)
    simpa only [pairs,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,pow_two] using h
  change (bad.card : ℝ)/T ≤ (n : ℝ)^2/m
  calc
    _ ≤ (∑ p ∈ pairs, ((fiber p).card : ℝ))/T :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_biUnion_le)) hT.le
    _ = (pairs.card : ℝ)/m := by
      rw [Finset.sum_div,Finset.sum_congr rfl hFiber,Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hPair) hm.le

end Distribution

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FixedAdjacentPermutation


set_option autoImplicit false

namespace QSampVerif

/-- One neighboring switch on the list of wire positions. -/
def adjacentSwitch {α : Type*} : ℕ → List α → List α
  | 0,a::b::rest => b::a::rest
  | i+1,a::rest => a :: adjacentSwitch i rest
  | _,rest => rest

def runAdjacentSwitches {α : Type*} (steps : List (ℕ × Bool)) (wires : List α) : List α :=
  steps.foldl (fun w s => if s.2 then adjacentSwitch s.1 w else w) wires

private def cvqcPrivate12_shiftSwitch (s : ℕ × Bool) : ℕ × Bool := (s.1+1,s.2)

private theorem cvqcPrivate12_runAdjacentShift {α : Type*} (steps : List (ℕ × Bool)) (a : α) (xs : List α) :
    runAdjacentSwitches (steps.map cvqcPrivate12_shiftSwitch) (a::xs) = a :: runAdjacentSwitches steps xs := by
  induction steps generalizing xs with
  | nil => rfl
  | cons s steps ih =>
    cases s with
    | mk i b =>
      cases b <;> simp only [runAdjacentSwitches,List.map_cons,List.foldl_cons,cvqcPrivate12_shiftSwitch,
        Bool.false_eq_true,if_true,if_false,adjacentSwitch] <;> exact ih _

private def cvqcPrivate12_insertionSwitches (n stops : ℕ) : List (ℕ × Bool) :=
  (List.range n).map fun j => (j,decide (j < stops))

private theorem cvqcPrivate12_allSwitchesOff {α : Type*} (positions : List ℕ) (xs : List α) :
    runAdjacentSwitches (positions.map fun j => (j,false)) xs = xs := by
  induction positions with
  | nil => rfl
  | cons j rest ih => exact ih

private theorem cvqcPrivate12_runInsertionSwitches {α : Type*} (a : α) (xs : List α) (stops : ℕ) (h : stops ≤ xs.length) :
    runAdjacentSwitches (cvqcPrivate12_insertionSwitches xs.length stops) (a::xs) = xs.take stops ++ a :: xs.drop stops := by
  induction xs generalizing stops with
  | nil => simp [cvqcPrivate12_insertionSwitches,runAdjacentSwitches]
  | cons b xs ih =>
    cases stops with
    | zero =>
      simpa only [cvqcPrivate12_insertionSwitches,Nat.not_lt_zero,decide_false,List.take_zero,List.nil_append,List.drop_zero] using
        cvqcPrivate12_allSwitchesOff (List.range (b::xs).length) (a::b::xs)
    | succ k =>
      have hK : k ≤ xs.length := by simpa using h
      have hTail : ((List.range xs.length).map Nat.succ).map (fun j => (j,decide (j < k+1))) =
          (cvqcPrivate12_insertionSwitches xs.length k).map cvqcPrivate12_shiftSwitch := by
        simp only [cvqcPrivate12_insertionSwitches,List.map_map,Function.comp_def,cvqcPrivate12_shiftSwitch,Nat.succ_lt_succ_iff]
      unfold cvqcPrivate12_insertionSwitches
      rw [List.length_cons,List.range_succ_eq_map,List.map_cons,hTail]
      change runAdjacentSwitches ((cvqcPrivate12_insertionSwitches xs.length k).map cvqcPrivate12_shiftSwitch) (b::a::xs) = _
      rw [cvqcPrivate12_runAdjacentShift,ih k hK]
      rfl

private theorem cvqcPrivate12_orderedInsert_eq_position {α : Type*} [LinearOrder α] (a : α) (xs : List α)
    (h : xs.Pairwise (· ≤ ·)) :
    let rank := (xs.filter fun b => decide (b < a)).length
    xs.orderedInsert (· ≤ ·) a = xs.take rank ++ a :: xs.drop rank := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hs := List.pairwise_cons.mp h
    by_cases hab : a ≤ b
    · have hTail : xs.filter (fun c => decide (c < a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc hc'
        exact (not_lt_of_ge (hab.trans (hs.1 c hc))) (of_decide_eq_true hc')
      simp [List.orderedInsert_cons_of_le _ _ hab,not_lt_of_ge hab,hTail]
    · have hba : b < a := lt_of_not_ge hab
      simp only [List.orderedInsert_cons,hab,if_false,List.filter_cons,decide_eq_true_eq,hba,if_true,
        List.length_cons,List.take_succ_cons,List.drop_succ_cons,List.cons_append]
      exact congrArg (b::·) (ih hs.2)

/-- Fixed insertion-sort network. The left wire at each slot follows only
the public register size. Enable bits use the secret destination ranks in
the original order, even though preceding switches have already run. -/
def fixedAdjacentSwitches {α : Type*} [LinearOrder α] : List α → List (ℕ × Bool)
  | [] => []
  | a::xs => (fixedAdjacentSwitches xs).map cvqcPrivate12_shiftSwitch ++
      cvqcPrivate12_insertionSwitches xs.length (xs.filter fun b => decide (b < a)).length

def fixedAdjacentPositions : ℕ → List ℕ
  | 0 => []
  | n+1 => (fixedAdjacentPositions n).map (·+1) ++ List.range n

theorem fixedAdjacentSwitches_positions {α : Type*} [LinearOrder α] (xs : List α) :
    (fixedAdjacentSwitches xs).map Prod.fst = fixedAdjacentPositions xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [fixedAdjacentSwitches,List.map_append,List.map_map,Function.comp_def,cvqcPrivate12_shiftSwitch,
      cvqcPrivate12_insertionSwitches,List.length_cons,fixedAdjacentPositions]
    rw [← ih,List.map_map]
    simp [Function.comp_def]

theorem fixedAdjacentPositions_length_le (n : ℕ) : (fixedAdjacentPositions n).length ≤ n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [fixedAdjacentPositions,List.length_append,List.length_map,List.length_range]
    nlinarith

theorem runFixedAdjacentSwitches {α : Type*} [LinearOrder α] (xs : List α) :
    runAdjacentSwitches (fixedAdjacentSwitches xs) xs = xs.insertionSort (· ≤ ·) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let sorted := xs.insertionSort (· ≤ ·)
    have hPerm : sorted.Perm xs := List.perm_insertionSort (· ≤ ·) xs
    have hOrder : sorted.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) xs
    have hCount : (xs.filter fun b => decide (b < a)).length = (sorted.filter fun b => decide (b < a)).length :=
      (hPerm.filter _).length_eq.symm
    have hLen : (xs.filter fun b => decide (b < a)).length ≤ sorted.length := by
      rw [hCount]
      exact List.length_filter_le _ _
    have hCut : runAdjacentSwitches ((fixedAdjacentSwitches xs).map cvqcPrivate12_shiftSwitch ++
        cvqcPrivate12_insertionSwitches xs.length (xs.filter fun b => decide (b < a)).length) (a::xs) =
        runAdjacentSwitches (cvqcPrivate12_insertionSwitches xs.length (xs.filter fun b => decide (b < a)).length)
          (runAdjacentSwitches ((fixedAdjacentSwitches xs).map cvqcPrivate12_shiftSwitch) (a::xs)) := by
      simp only [runAdjacentSwitches,List.foldl_append]
    unfold fixedAdjacentSwitches
    rw [hCut,cvqcPrivate12_runAdjacentShift,ih,← hPerm.length_eq]
    change runAdjacentSwitches (cvqcPrivate12_insertionSwitches sorted.length _) (a::sorted) = _
    rw [cvqcPrivate12_runInsertionSwitches a sorted _ hLen,hCount,List.insertionSort_cons]
    exact (cvqcPrivate12_orderedInsert_eq_position a sorted hOrder).symm

theorem fixedAdjacentPositions_inBounds (n i : ℕ) (hi : i ∈ fixedAdjacentPositions n) : i+1 < n := by
  induction n generalizing i with
  | zero => simp [fixedAdjacentPositions] at hi
  | succ n ih =>
    simp only [fixedAdjacentPositions,List.mem_append,List.mem_map,List.mem_range] at hi
    rcases hi with ⟨j,hj,rfl⟩ | hi
    · have h := ih j hj
      omega
    · omega

private theorem cvqcPrivate12_adjacentSwitch_map {α β : Type*} (f : α → β) (i : ℕ) (xs : List α) :
    (adjacentSwitch i xs).map f = adjacentSwitch i (xs.map f) := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ i ih => cases xs with
    | nil => rfl
    | cons a xs => simp only [adjacentSwitch,List.map_cons,ih]

theorem runAdjacentSwitches_map {α β : Type*} (f : α → β) (steps : List (ℕ × Bool)) (xs : List α) :
    (runAdjacentSwitches steps xs).map f = runAdjacentSwitches steps (xs.map f) := by
  induction steps generalizing xs with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : s.2 = true
    · simp only [runAdjacentSwitches,List.foldl_cons,h,if_true] at ih ⊢
      rw [← cvqcPrivate12_adjacentSwitch_map]
      exact ih _
    · simp only [runAdjacentSwitches,List.foldl_cons,h] at ih ⊢
      exact ih _

/-- The fixed switch settings move the original wire `i` to physical
position `π i`. Thus reading the final register uses `π.symm`. -/
theorem runFixedAdjacentPermutation {n : ℕ} (π : Equiv.Perm (Fin n)) :
    runAdjacentSwitches (fixedAdjacentSwitches (List.ofFn π)) (List.finRange n) = List.ofFn π.symm := by
  let src := List.finRange n
  let settings := fixedAdjacentSwitches (List.ofFn π)
  have hSrc : src.map π = List.ofFn π := List.ofFn_eq_map.symm
  have hSorted : (List.ofFn π).insertionSort (· ≤ ·) = src := by
    have hp : ((List.ofFn π).insertionSort (· ≤ ·)).Perm src :=
      (List.perm_insertionSort (· ≤ ·) _).trans (hSrc ▸ π.map_finRange_perm)
    exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _) (List.sortedLT_finRange n).sortedLE.pairwise hp
  have hApplied : (runAdjacentSwitches settings src).map π = src := by
    rw [runAdjacentSwitches_map,hSrc]
    exact (runFixedAdjacentSwitches (List.ofFn π)).trans hSorted
  have hBack := congrArg (List.map π.symm) hApplied
  have hId : (π.symm : Fin n → Fin n) ∘ π = id := funext π.symm_apply_apply
  change ((runAdjacentSwitches settings src).map π).map π.symm = src.map π.symm at hBack
  rw [List.map_map,hId,List.map_id] at hBack
  exact hBack.trans List.ofFn_eq_map.symm

private theorem cvqcPrivate12_insertionSwitches_mask (n k : ℕ) (hk : k ≤ n) :
    (cvqcPrivate12_insertionSwitches n k).map Prod.snd = List.replicate k true ++ List.replicate (n-k) false := by
  have hN : List.range n = List.range k ++ (List.range (n-k)).map (k+·) := by
    conv_lhs => rw [show n = k+(n-k) by omega]
    rw [List.range_add]
  unfold cvqcPrivate12_insertionSwitches
  rw [hN]
  simp only [List.map_map,List.map_append,Function.comp_def]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi _
      have hk' : i < k := by simpa using hi
      simp only [List.getElem_map,List.getElem_range,List.getElem_replicate,decide_eq_true_eq]
      exact hk'
  · apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_replicate,decide_eq_false_iff_not]
      omega

def fixedAdjacentMaskPass (ranks : List ℕ) (i : ℕ) : List Bool :=
  let rest := ranks.drop (i+1)
  let left := (rest.filter fun r => decide (r < ranks.getD i 0)).length
  List.replicate left true ++ List.replicate (rest.length-left) false

/-- Compute the chronological control list directly from the unmodified
rank table. Each pass counts smaller destinations in its original suffix. -/
def fixedAdjacentMaskWord (ranks : List ℕ) : List Bool :=
  (List.range ranks.length).reverse.flatMap (fixedAdjacentMaskPass ranks)

theorem fixedAdjacentMaskWord_eq (ranks : List ℕ) :
    fixedAdjacentMaskWord ranks = (fixedAdjacentSwitches ranks).map Prod.snd := by
  induction ranks with
  | nil => rfl
  | cons r rs ih =>
    have hShift (j : ℕ) : fixedAdjacentMaskPass (r::rs) (j+1) = fixedAdjacentMaskPass rs j := by
      simp only [fixedAdjacentMaskPass,List.drop_succ_cons]
      rfl
    have atHead : fixedAdjacentMaskPass (r::rs) 0 = (cvqcPrivate12_insertionSwitches rs.length (rs.filter fun t => decide (t < r)).length).map Prod.snd := by
      rw [cvqcPrivate12_insertionSwitches_mask _ _ (List.length_filter_le _ _)]
      rfl
    simp only [fixedAdjacentMaskWord,List.length_cons,List.range_succ_eq_map,List.reverse_cons,← List.map_reverse,
      List.flatMap_append,List.flatMap_map,List.flatMap_singleton,Function.comp_def,hShift,atHead,fixedAdjacentSwitches,List.map_append,
      List.map_map,cvqcPrivate12_shiftSwitch]
    change fixedAdjacentMaskWord rs ++ _ = _
    rw [ih]

end QSampVerif

end


