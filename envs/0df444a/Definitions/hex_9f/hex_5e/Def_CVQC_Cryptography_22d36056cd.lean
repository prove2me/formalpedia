-- Prove2me | Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
-- name    : CVQC_Cryptography_22d36056cd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:54:46.477627+00:00
-- url     : https://prove2.me/theorems/9f5ef8ec-76f9-55a4-9259-3021a93e3c4c
-- title:
--   QFHE evaluation bounds and encrypted Bell routing
-- statement:
--   - **QFHE Encoding Bounds.** The number of evaluation wires, gates and reported ciphertext bits is bounded by the encoded size of the evaluation circuit itself.
--   - **Compiled CHSH.** The real trace pairing of a CHSH observable and a subnormalized answer state.
--   - **CHSH Interference.** Conjugating a controlled gate uses the change of basis on every target branch. This identity permits a controlled report reflection to use the ordinary response unitary and its inverse, with only the diagonal parity gate controlled.
--   - **Compiled CHSH Reports.** The actual winning mass in Protocol 11's CHSH subtest. Each incoming vector already carries its key, first-round coins, and answer branch normalization.
--
--   The corresponding formal source files are [Lem_QSampVerif_QFHEEncodingBounds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_QFHEEncodingBounds.lean), [Lem_QSampVerif_CompiledCHSH](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledCHSH.lean), [Lem_QSampVerif_CHSHInterference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CHSHInterference.lean), [Lem_QSampVerif_CompiledCHSHReports](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledCHSHReports.lean), [Lem_QSampVerif_DistillationKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationKeys.lean), [Lem_QSampVerif_EncryptedBellMeasurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedBellMeasurement.lean), [Lem_QSampVerif_EncryptedBellComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedBellComposition.lean), [Lem_QSampVerif_GardenHoseRouting](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GardenHoseRouting.lean), [Lem_QSampVerif_ParallelEncryptedBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ParallelEncryptedBell.lean), [Lem_QSampVerif_EncryptedGardenHoseLayer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedGardenHoseLayer.lean), [Lem_QSampVerif_EncryptedGardenHose](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedGardenHose.lean), [Lem_QSampVerif_EncryptedGardenHoseFrames](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedGardenHoseFrames.lean), [Lem_QSampVerif_EncryptedGardenHoseTrace](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedGardenHoseTrace.lean), [Lem_QSampVerif_EncryptedHadamard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_EncryptedHadamard.lean), [Lem_QSampVerif_QFHEEvaluationWidth](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_QFHEEvaluationWidth.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_QFHEEncodingBounds.lean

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

import Definitions.hex_04.hex_eb.Def_QSampVerif_QFHEScheme
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_e1.hex_39.Def_CVQC_Authentication_2ec33d642b
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_0a.hex_6d.Def_QSampVerif_CorrectWithin
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_QFHEEncodingBounds


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

theorem selfDelim_length (s : Str) : (selfDelim s).length = 2 * s.length + 1 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (true :: b :: selfDelim s).length = _
    simp [ih]
    omega

private theorem cvqcPrivate1_tup_cons (s : Str) (ss : List Str) : tup (s :: ss) = selfDelim s ++ tup ss := rfl

private theorem cvqcPrivate1_tup_pair_length (s t : Str) :
    (tup [s, t]).length = 2 * (s.length + t.length) + 2 := by
  simp only [cvqcPrivate1_tup_cons, List.length_append, selfDelim_length]
  change 2 * s.length + 1 + (2 * t.length + 1 + 0) = _
  omega

theorem tup_triple_length (s t u : Str) :
    (tup [s, t, u]).length = 2 * (s.length + t.length + u.length) + 3 := by
  rw [cvqcPrivate1_tup_cons, List.length_append, selfDelim_length, cvqcPrivate1_tup_pair_length]
  omega

private theorem cvqcPrivate1_encStr_count_le (ss : List Str) : ss.length ≤ (encStr ss).length := by
  simp [encStr, encNat]

private theorem cvqcPrivate1_numInstr_le_circFlatCode {n : ℕ} (c : Layered n) :
    numInstr c ≤ (c.map encLayer).flatten.length := by
  induction c with
  | nil => simp [numInstr]
  | cons l c ih =>
    change l.length + numInstr c ≤ (encLayer l ++ (c.map encLayer).flatten).length
    have h : l.length ≤ (encLayer l).length := by
      simpa only [List.length_map, encLayer] using cvqcPrivate1_encStr_count_le (l.map encInstr)
    simpa only [List.length_append] using Nat.add_le_add h ih

private theorem cvqcPrivate1_numInstr_le_encCirc {n : ℕ} (c : Layered n) :
    numInstr c ≤ (encCirc c).length := by
  exact (cvqcPrivate1_numInstr_le_circFlatCode c).trans (by simp [encCirc, encStr])

private theorem cvqcPrivate1_wireList_count_le {n : ℕ} (w : List (Fin n)) :
    w.length ≤ (wireList w).length := by
  induction w with
  | nil => simp [wireList, tup]
  | cons i w ih =>
    change w.length + 1 ≤ (selfDelim (unary i.val) ++ wireList w).length
    simp only [List.length_append, selfDelim_length]
    omega

theorem evalNat_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

/-- The number of evaluation wires, gates and reported ciphertext bits is bounded by
the encoded size of the evaluation circuit itself. -/
theorem EvalCircuit.size_le_encode_length (E : EvalCircuit) :
    E.N + numInstr E.circ + E.outW.length ≤ E.encode.length := by
  rw [EvalCircuit.encode, tup_triple_length]
  have hG := cvqcPrivate1_numInstr_le_encCirc E.circ
  have hOut := cvqcPrivate1_wireList_count_le E.outW
  simp only [unary, List.length_replicate]
  omega

/-- The efficiency assumption supplies a polynomial bound on the actual number of
qubits, instructions and measured wires in each homomorphic evaluation. -/
theorem QFHEScheme.Efficient.eval_size_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ p : Polynomial ℕ, ∀ ek c ct : Str,
      let E := S.eval ek c ct
      E.N + numInstr E.circ + E.outW.length ≤ p.eval (ek.length + c.length + ct.length) := by
  obtain ⟨_, _, _, _, _, _, ⟨f, hf, hEval⟩, _, _⟩ := hS
  obtain ⟨p, hp⟩ := hf.output_length_polynomial
  refine ⟨p.comp (2 * Polynomial.X + 3), fun ek c ct => ?_⟩
  have h := hp (tup [ek, c, ct])
  rw [hEval, tup_triple_length] at h
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  exact (S.eval ek c ct).size_le_encode_length.trans h

/-- Both key lengths are polynomially bounded in the unary security and depth parameters. -/
theorem QFHEScheme.Efficient.key_lengths_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ p : Polynomial ℕ, ∀ κ L (g : Str), g.length = S.genCoins κ L →
      (S.gen κ L g).1.length + (S.gen κ L g).2.length ≤ p.eval (κ + L) := by
  obtain ⟨⟨bound, hBound⟩, _, _, _, ⟨f, hf, hGen⟩, _, _, _, _⟩ := hS
  obtain ⟨p, hp⟩ := hf.output_length_polynomial
  refine ⟨p.comp (2 * (Polynomial.X + bound) + 3), fun κ L g hg => ?_⟩
  have h := hp (tup [unary κ, unary L, g])
  rw [hGen, cvqcPrivate1_tup_pair_length, tup_triple_length] at h
  simp only [unary, List.length_replicate] at h
  have hLen := hBound κ L
  have hComp := evalNat_monotone p (show 2 * (κ + L + g.length) + 3 ≤ 2 * (κ + L + bound.eval (κ + L)) + 3 by omega)
  dsimp only at hComp
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

/-- The encryption algorithm produces polynomial-length ciphertexts when its
randomness has the prescribed length. This bound holds on all messages and keys. -/
theorem QFHEScheme.Efficient.encryption_length_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ p : Polynomial ℕ, ∀ κ (sk x e : Str), e.length = S.encCoins κ x.length →
      (S.enc κ sk x e).length ≤ p.eval (κ + sk.length + x.length) := by
  obtain ⟨_, ⟨bound, hBound⟩, _, _, _, ⟨f, hf, hEnc⟩, _, _, _⟩ := hS
  obtain ⟨p, hp⟩ := hf.output_length_polynomial
  refine ⟨p.comp (2 * (Polynomial.X + bound) + 4), fun κ sk x e he => ?_⟩
  have h := hp (tup [unary κ, sk, x, e])
  rw [hEnc, cvqcPrivate1_tup_cons, List.length_append, selfDelim_length, tup_triple_length] at h
  simp only [unary, List.length_replicate] at h
  have hEncCoins := (hBound κ x.length).trans
    (evalNat_monotone bound (show κ + x.length ≤ κ + sk.length + x.length by omega))
  dsimp only at hEncCoins
  have hComp := evalNat_monotone p (show
    (2 * κ + 1) + (2 * (sk.length + x.length + e.length) + 3) ≤
      2 * (κ + sk.length + x.length + bound.eval (κ + sk.length + x.length)) + 4 by omega)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  exact h.trans hComp

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledCHSH


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder

/-- The real trace pairing of a CHSH observable and a subnormalized answer state. -/
noncomputable def chshExpect {A : Type*} [Fintype A]
    (X ρ : Matrix A A ℂ) : ℝ := (X * ρ).trace.re

private theorem cvqcPrivate2_chshExpect_add {A : Type*} [Fintype A] (X Y ρ : Matrix A A ℂ) :
    chshExpect (X + Y) ρ = chshExpect X ρ + chshExpect Y ρ := by
  simp [chshExpect, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private theorem cvqcPrivate2_chshExpect_smul {A : Type*} [Fintype A] (r : ℝ) (X ρ : Matrix A A ℂ) :
    chshExpect (r • X) ρ = r * chshExpect X ρ := by
  simp [chshExpect, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]

theorem chshExpect_sum {A I : Type*} [Fintype A] [Fintype I]
    (X : Matrix A A ℂ) (ρ : I → Matrix A A ℂ) :
    chshExpect X (∑ i, ρ i) = ∑ i, chshExpect X (ρ i) := by
  simp only [chshExpect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem cvqcPrivate2_chshExpect_one {A : Type*} [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ) :
    chshExpect 1 ρ = ρ.trace.re := by simp [chshExpect]

private theorem cvqcPrivate2_chshCombination_square {A : Type*} [Fintype A] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF : F * F = 1) (hG : G * G = 1)
    (e : ℝ) (he : e * e = 1) :
    (G + e • F) * (G + e • F) = (2 : ℝ) • (1 : Matrix A A ℂ) + e • (G * F + F * G) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    hF, hG, he, one_smul, smul_add]
  module

/-- The anticommutator in the compiled CHSH sum of squares is the signed payoff
of an effect. The plus and minus squares certify both matrix inequalities. -/
theorem compiledCHSH_anticommutator_effect {A : Type*} [Fintype A] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) :
    let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G))
    0 ≤ E ∧ E ≤ 1 := by
  let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G))
  have hPos (e : ℝ) (he : e * e = 1) :
      ((1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + e • (G * F + F * G))).PosSemidef := by
    rw [← cvqcPrivate2_chshCombination_square F G hF hG e he]
    have h := (Matrix.posSemidef_conjTranspose_mul_self (G + e • F)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hF', hG'] using h
  refine ⟨(by simpa only [E, one_smul] using (hPos 1 (by norm_num)).nonneg), Matrix.le_iff.mpr ?_⟩
  have hc : (1 : Matrix A A ℂ) - E =
      (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (-1 : ℝ) • (G * F + F * G)) := by
    dsimp only [E]
    module
  rw [hc]
  exact hPos (-1) (by norm_num)

/-- The deviation of a rotated observable from the sign of the decoded answer. -/
noncomputable def chshResidual {A : Type*} [DecidableEq A]
    (F G : Matrix A A ℂ) (e s : ℝ) : Matrix A A ℂ :=
  (Real.sqrt 2)⁻¹ • (G + e • F) - s • 1

private theorem cvqcPrivate2_chshResidual_square {A : Type*} [Fintype A] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) (e s : ℝ) (he : e * e = 1) (hs : s * s = 1) :
    (chshResidual F G e s)ᴴ * chshResidual F G e s =
      (2 : ℝ) • (1 : Matrix A A ℂ) + (e / 2) • (G * F + F * G) +
        (-(Real.sqrt 2 * s)) • (G + e • F) := by
  have hScale : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  have hTwice : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))]
    nlinarith
  simp only [chshResidual, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, hF', hG']
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul,
    hs, one_smul, hScale, cvqcPrivate2_chshCombination_square F G hF hG e he]
  rw [show -(Real.sqrt 2 * s) = -((2 * (Real.sqrt 2)⁻¹) * s) by rw [hTwice]]
  module

/-- The sum-of-squares identity for the two sets of encrypted CHSH answers. The
answer signs may be tracked at any level of classical refinement. -/
theorem compiledCHSH_sum_of_squares {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) (ρ σ : I → Matrix A A ℂ)
    (s t : I → ℝ) (hs : ∀ i, s i * s i = 1) (ht : ∀ i, t i * t i = 1)
    (hρ : (∑ i, ρ i).trace.re = 1) (hσ : (∑ i, σ i).trace.re = 1) :
    let C := G * F + F * G
    let corr := (∑ i, s i * chshExpect (G + F) (ρ i)) + (∑ i, t i * chshExpect (G - F) (σ i))
    (∑ i, refMass (ρ i) (chshResidual F G 1 (s i))) +
      (∑ i, refMass (σ i) (chshResidual F G (-1) (t i))) =
      4 + (chshExpect C (∑ i, ρ i) - chshExpect C (∑ i, σ i)) / 2 - Real.sqrt 2 * corr := by
  let C := G * F + F * G
  have h (X : Matrix A A ℂ) (e r : ℝ) (he : e * e = 1) (hr : r * r = 1) :
      refMass X (chshResidual F G e r) = 2 * X.trace.re + (e / 2) * chshExpect C X +
        (-(Real.sqrt 2 * r)) * chshExpect (G + e • F) X := by
    unfold refMass
    rw [Matrix.trace_mul_comm (chshResidual F G e r * X), ← Matrix.mul_assoc,
      cvqcPrivate2_chshResidual_square F G hF' hG' hF hG e r he hr]
    change chshExpect _ X = _
    rw [cvqcPrivate2_chshExpect_add, cvqcPrivate2_chshExpect_add, cvqcPrivate2_chshExpect_smul, cvqcPrivate2_chshExpect_smul, cvqcPrivate2_chshExpect_smul, cvqcPrivate2_chshExpect_one]
  simp_rw [h _ (1 : ℝ) _ (by norm_num) (hs _), h _ (-1 : ℝ) _ (by norm_num) (ht _)]
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← chshExpect_sum, ← Complex.re_sum, ← Matrix.trace_sum, hρ, hσ]
  simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- The compiled parity game's winning probability from the answer ensembles for
Alice's two questions and Bob's two sign observables. -/
noncomputable def compiledCHSHWin {A I : Type*} [Fintype A] [Fintype I]
    (F G : Matrix A A ℂ) (ρ σ : I → Matrix A A ℂ) (s t : I → ℝ) : ℝ :=
  1 / 2 + ((∑ i, s i * chshExpect (G + F) (ρ i)) +
    (∑ i, t i * chshExpect (G - F) (σ i))) / 8

/-- An indistinguishability bound for the single anticommutator effect implies the
compiled Tsirelson bound. Positivity applies to every physical answer refinement. -/
theorem compiledCHSH_win_le {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) (ρ σ : I → Matrix A A ℂ)
    (s t : I → ℝ) (hs : ∀ i, s i * s i = 1) (ht : ∀ i, t i * t i = 1)
    (hρ : (∑ i, ρ i).trace.re = 1) (hσ : (∑ i, σ i).trace.re = 1)
    (hρpos : ∀ i, (ρ i).PosSemidef) (hσpos : ∀ i, (σ i).PosSemidef) (η : ℝ)
    (hHide :
      let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G))
      |chshExpect E (∑ i, ρ i) - chshExpect E (∑ i, σ i)| ≤ η) :
    compiledCHSHWin F G ρ σ s t ≤ 1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  let C := G * F + F * G
  let corr := (∑ i, s i * chshExpect (G + F) (ρ i)) + (∑ i, t i * chshExpect (G - F) (σ i))
  have hSquare := compiledCHSH_sum_of_squares F G hF' hG' hF hG ρ σ s t hs ht hρ hσ
  have hNonneg (X : Matrix A A ℂ) (hX : X.PosSemidef) (K : Matrix A A ℂ) : 0 ≤ refMass X K := by
    exact (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same K).trace_nonneg).1
  have hBound : 0 ≤ 4 + (chshExpect C (∑ i, ρ i) - chshExpect C (∑ i, σ i)) / 2 -
      Real.sqrt 2 * corr := by
    rw [← hSquare]
    exact add_nonneg (Finset.sum_nonneg fun i _ => hNonneg _ (hρpos i) _)
      (Finset.sum_nonneg fun i _ => hNonneg _ (hσpos i) _)
  simp only [cvqcPrivate2_chshExpect_smul, cvqcPrivate2_chshExpect_add, cvqcPrivate2_chshExpect_one, hρ, hσ] at hHide
  have hDiff : (chshExpect C (∑ i, ρ i) - chshExpect C (∑ i, σ i)) / 2 ≤ 2 * η := by
    have h := (le_abs_self _).trans hHide
    change (chshExpect (G * F + F * G) (∑ i, ρ i) -
      chshExpect (G * F + F * G) (∑ i, σ i)) / 2 ≤ 2 * η
    simp only [cvqcPrivate2_chshExpect_add]
    linarith
  have hRoot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hCorr : corr ≤ (4 + 2 * η) / Real.sqrt 2 :=
    (le_div_iff₀ hRoot).2 (by nlinarith only [hBound, hDiff])
  change 1 / 2 + corr / 8 ≤ _
  calc
    _ ≤ 1 / 2 + ((4 + 2 * η) / Real.sqrt 2) / 8 := by linarith
    _ = _ := by
      field_simp [hRoot.ne']
      nlinarith only [hsqrt]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CHSHInterference


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- Conjugating a controlled gate uses the change of basis on every target branch.
This identity permits a controlled report reflection to use the ordinary response
unitary and its inverse, with only the diagonal parity gate controlled. -/
theorem controlled_conjugate {A : Type*} [Fintype A] [DecidableEq A]
    (U Z : Matrix A A ℂ) (hU : Uᴴ * U = 1) :
    (1 : Matrix Bool Bool ℂ) ⊗ₖ Uᴴ * controlled Z * ((1 : Matrix Bool Bool ℂ) ⊗ₖ U) =
      controlled (Uᴴ * Z * U) := by
  let p (bit : Bool) : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b = bit then 1 else 0
  have hCtrl (T : Matrix A A ℂ) : controlled T =
      p false ⊗ₖ (1 : Matrix A A ℂ) + p true ⊗ₖ T := by
    ext ⟨a, x⟩ ⟨b, y⟩
    cases a <;> cases b <;> simp [controlled, p, Matrix.kronecker_apply]
  rw [hCtrl Z, hCtrl (Uᴴ * Z * U)]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hU]

/-- The accepting amplitude of the one-qubit interference circuit for `W` is
`(I + W) / 2`, with both Hadamards and the selected outcome represented literally. -/
theorem controlled_hadamard_readout {A : Type*} [Fintype A] [DecidableEq A]
    (W : Matrix A A ℂ) (ψ : A → ℂ) (x : A) :
    ((hadamard ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ (controlled W *ᵥ
      ((hadamard ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ (fun p : Bool × A => if p.1 then 0 else ψ p.2)))) (false, x) =
      (((1 / 2 : ℝ) • ((1 : Matrix A A ℂ) + W)) *ᵥ ψ) x := by
  let f : Bool × A → ℂ := fun p => if p.1 then 0 else ψ p.2
  let H := hadamard ⊗ₖ (1 : Matrix A A ℂ)
  have hH (v : Bool × A → ℂ) (b : Bool) (y : A) :
      (H *ᵥ v) (b, y) = ∑ c : Bool, hadamard b c * v (c, y) := by
    simp only [H, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hFirst (b : Bool) (y : A) : (H *ᵥ f) (b, y) = (Real.sqrt 2 : ℂ)⁻¹ * ψ y := by
    cases b <;> simp [hH, f, hadamard]
  have hInput : H *ᵥ f = fun p : Bool × A => (Real.sqrt 2 : ℂ)⁻¹ * ψ p.2 := by
    funext p
    exact hFirst p.1 p.2
  have hCtrl (b : Bool) (y : A) :
      (controlled W *ᵥ (H *ᵥ f)) (b, y) =
        (Real.sqrt 2 : ℂ)⁻¹ * (if b then (W *ᵥ ψ) y else ψ y) := by
    rw [hInput]
    cases b <;> simp [Matrix.mulVec, dotProduct, controlled, Fintype.sum_prod_type,
      Matrix.one_apply, Finset.mul_sum, mul_left_comm]
  have hHalf : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    have hc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast h
    rw [inv_pow, hc, one_div]
  change (H *ᵥ (controlled W *ᵥ (H *ᵥ f))) (false, x) = _
  simp only [hH, Fintype.sum_bool, hadamard, Matrix.of_apply, Bool.false_and, hCtrl, Bool.false_eq_true, if_false, if_true,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, ← hHalf]
  ring

/-- The one-qubit zero-outcome effect of the controlled `G F` Hadamard test is the
anticommutator effect used to bound the hidden-question difference. -/
theorem compiledCHSH_interference_effect {A : Type*} [Fintype A] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) :
    let K := (1 / 2 : ℝ) • ((1 : Matrix A A ℂ) + G * F)
    Kᴴ * K = (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G)) := by
  have hUnit : (F * G) * (G * F) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc F, hG, Matrix.mul_one, hF]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, hF', hG', Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, hUnit]
  module

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledCHSHReports


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private def cvqcPrivate4_bitSign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def selectedReportWeight {n : ℕ} (step : RoundStep n)
    (msg : Str) (select : Str → Bool) (ψ : QState n) : ℝ :=
  ∑ a : Qubits step.outW.length, if select (List.ofFn a) then
    bornWeight (project step.outW a (runLayered step.circ (loadX step.inW (padEnc msg) ψ))) else 0

private theorem cvqcPrivate4_selectedReportWeight_bit {n : ℕ} (step : RoundStep n) (msg : Str)
    (readBit : Str → Bool) (v : Bool) (ψ : QState n) :
    selectedReportWeight step msg (fun r => decide (readBit r = v)) ψ =
      (bornWeight ψ + cvqcPrivate4_bitSign v * chshExpect (step.responseSign msg readBit)
        (Matrix.vecMulVec ψ (star ψ))) / 2 := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  let φ := runLayered step.circ (loadX step.inW (padEnc msg) ψ)
  have hTrace : ρ.trace.re = bornWeight ψ := by
    have h := refMass_ket ψ (1 : Matrix (Qubits n) (Qubits n) ℂ)
    simpa only [ρ, refMass, bornWeight, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
      Matrix.one_mulVec] using h
  have hTrue := step.responseEffect_trace msg readBit ψ
  change ((step.responseEffect msg readBit * ρ).trace).re = selectedReportWeight step msg readBit ψ at hTrue
  have hSign : chshExpect (step.responseSign msg readBit) ρ =
      bornWeight ψ - 2 * selectedReportWeight step msg readBit ψ := by
    unfold chshExpect RoundStep.responseSign
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, hTrace, hTrue]
  rw [show Matrix.vecMulVec ψ (star ψ) = ρ from rfl, hSign]
  cases v
  · have hAll : (∑ a : Qubits step.outW.length, bornWeight (project step.outW a φ)) = bornWeight ψ := by
      rw [bornWeight_sum_project]
      change bornWeight (runLayered step.circ (loadX step.inW (padEnc msg) ψ)) = bornWeight ψ
      exact (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)
    have hSplit : selectedReportWeight step msg (fun r => decide (readBit r = false)) ψ +
        selectedReportWeight step msg readBit ψ = bornWeight ψ := by
      refine Eq.trans ?_ hAll
      unfold selectedReportWeight
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      cases hb : readBit (List.ofFn a) <;> simp [hb, φ]
    simp only [cvqcPrivate4_bitSign, Bool.false_eq_true, if_false, one_mul]
    linarith
  · simp only [cvqcPrivate4_bitSign, if_true]
    have he : (fun r => decide (readBit r = true)) = readBit := by funext r; cases readBit r <;> rfl
    rw [he]
    ring

/-- The actual winning mass in Protocol 11's CHSH subtest. Each incoming vector
already carries its key, first-round coins, and answer branch normalization. Bob
is asked F on `false` and G on `true`. -/
noncomputable def compiledCHSHReportWin {n : ℕ} {I : Type*} [Fintype I]
    (second : RoundStep n) (q : Bool → Str) (readBit : Str → Bool)
    (alice : Bool → I → Bool) (ψ : Bool → I → QState n) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ i,
    selectedReportWeight second (q y)
      (fun report => decide (readBit report = xor (alice x i) (x && !y))) (ψ x i)

/-- The CHSH correlator formula for the physical second-response circuit and its
recorded output. The two settings can act on different subnormalized ensembles. -/
theorem compiledCHSHReportWin_eq {n : ℕ} {I : Type*} [Fintype I]
    (second : RoundStep n) (q : Bool → Str) (readBit : Str → Bool)
    (alice : Bool → I → Bool) (ψ : Bool → I → QState n)
    (hTotal : ∀ x, (∑ i, bornWeight (ψ x i)) = 1) :
    let F := second.responseSign (q false) readBit
    let G := second.responseSign (q true) readBit
    let ρ (x : Bool) (i : I) := Matrix.vecMulVec (ψ x i) (star (ψ x i))
    compiledCHSHReportWin second q readBit alice ψ =
      compiledCHSHWin F G (ρ false) (ρ true) (fun i => cvqcPrivate4_bitSign (alice false i)) (fun i => cvqcPrivate4_bitSign (alice true i)) := by
  have hXor (b : Bool) : cvqcPrivate4_bitSign (xor b true) = -cvqcPrivate4_bitSign b := by cases b <;> simp [cvqcPrivate4_bitSign]
  have hPair (X Y : Matrix (Qubits n) (Qubits n) ℂ) (φ : QState n) :
      chshExpect (X + Y) (Matrix.vecMulVec φ (star φ)) =
        chshExpect X (Matrix.vecMulVec φ (star φ)) + chshExpect Y (Matrix.vecMulVec φ (star φ)) := by
    simp [chshExpect, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have hSub (X Y : Matrix (Qubits n) (Qubits n) ℂ) (φ : QState n) :
      chshExpect (X - Y) (Matrix.vecMulVec φ (star φ)) =
        chshExpect X (Matrix.vecMulVec φ (star φ)) - chshExpect Y (Matrix.vecMulVec φ (star φ)) := by
    simp [chshExpect, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  simp only [compiledCHSHReportWin, compiledCHSHWin, cvqcPrivate4_selectedReportWeight_bit, Fintype.sum_bool,
    Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.xor_false, hXor, hPair, hSub,
    mul_add, mul_sub, neg_mul, add_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_div, hTotal]
  ring

open scoped MatrixOrder ComplexOrder in
/-- The compiled CHSH bound for the actual measured reports. The only security
premise is the outcome-forgotten indistinguishability of the two first questions
under the indicated anticommutator effect. -/
theorem compiledCHSHReportWin_le {n : ℕ} {I : Type*} [Fintype I]
    (second : RoundStep n) (q : Bool → Str) (readBit : Str → Bool)
    (alice : Bool → I → Bool) (ψ : Bool → I → QState n)
    (hTotal : ∀ x, (∑ i, bornWeight (ψ x i)) = 1) (η : ℝ)
    (hHide :
      let F := second.responseSign (q false) readBit
      let G := second.responseSign (q true) readBit
      let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
      let ρ (x : Bool) := ∑ i, Matrix.vecMulVec (ψ x i) (star (ψ x i))
      |chshExpect E (ρ false) - chshExpect E (ρ true)| ≤ η) :
    compiledCHSHReportWin second q readBit alice ψ ≤ 1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  let F := second.responseSign (q false) readBit
  let G := second.responseSign (q true) readBit
  let ρ (x : Bool) (i : I) := Matrix.vecMulVec (ψ x i) (star (ψ x i))
  have hTrace (x : Bool) (i : I) : (ρ x i).trace.re = bornWeight (ψ x i) := by
    have h := refMass_ket (ψ x i) (1 : Matrix (Qubits n) (Qubits n) ℂ)
    simpa only [ρ, refMass, bornWeight, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
      Matrix.one_mulVec] using h
  have hSum (x : Bool) : (∑ i, ρ x i).trace.re = 1 := by
    simp only [Matrix.trace_sum, Complex.re_sum, hTrace, hTotal]
  have hPos (x : Bool) (i : I) : (ρ x i).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hS (b : Bool) : cvqcPrivate4_bitSign b * cvqcPrivate4_bitSign b = 1 := by cases b <;> norm_num [cvqcPrivate4_bitSign]
  rw [compiledCHSHReportWin_eq second q readBit alice ψ hTotal]
  exact compiledCHSH_win_le F G (second.responseSign_hermitian _ _) (second.responseSign_hermitian _ _)
    (second.responseSign_square _ _) (second.responseSign_square _ _) (ρ false) (ρ true) _ _
    (fun i => hS (alice false i)) (fun i => hS (alice true i)) (hSum false) (hSum true)
    (hPos false) (hPos true) η hHide

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationKeys


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

private abbrev cvqcPrivate5_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate5_Masks (n : ℕ) := cvqcPrivate5_Word n × cvqcPrivate5_Word n
private abbrev cvqcPrivate5_Copies (n : ℕ) := Fin 4 → cvqcPrivate5_Word n
private abbrev cvqcPrivate5_FourPads (n : ℕ) := cvqcPrivate5_Copies n × cvqcPrivate5_Copies n

private def cvqcPrivate5_updateXEquiv (n : ℕ) : cvqcPrivate5_Copies n ≃ cvqcPrivate5_Copies n where
  toFun := propagateXLabels
  invFun := transversalBackward
  left_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]
  right_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private def cvqcPrivate5_updateZEquiv (n : ℕ) : cvqcPrivate5_Copies n ≃ cvqcPrivate5_Copies n where
  toFun := propagateZLabels
  invFun := transversalBackwardReverse
  left_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackwardReverse, propagateZLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]
  right_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackwardReverse, propagateZLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]

theorem sum_transversalBackward {n : ℕ} {T : Type*} [AddCommMonoid T] (f : cvqcPrivate5_Copies n → T) :
    (∑ x : cvqcPrivate5_Copies n, f (transversalBackward x)) = ∑ x : cvqcPrivate5_Copies n, f x :=
  Equiv.sum_comp (cvqcPrivate5_updateXEquiv n).symm f

/-- The concrete four-copy CNOT pad update permutes all input keys. -/
def distillationPadUpdate (n : ℕ) : cvqcPrivate5_FourPads n ≃ cvqcPrivate5_FourPads n :=
  (cvqcPrivate5_updateXEquiv n).prodCongr (cvqcPrivate5_updateZEquiv n)

private theorem cvqcPrivate5_transversalBackward_map_add {n : ℕ} (x y : cvqcPrivate5_Copies n) :
    transversalBackward (x + y) = transversalBackward x + transversalBackward y := by
  funext j k
  fin_cases j <;> simp [transversalBackward] <;> abel

private theorem cvqcPrivate5_transversalBackward_phaseCharacter {n : ℕ} (z y : cvqcPrivate5_Copies n) :
    (∏ j : Fin 4, PauliBinary.sign (z j ⬝ᵥ transversalBackward y j)) =
      ∏ j : Fin 4, PauliBinary.sign (propagateZLabels z j ⬝ᵥ y j) := by
  have hDot : (∑ j : Fin 4, z j ⬝ᵥ transversalBackward y j) =
      ∑ j : Fin 4, propagateZLabels z j ⬝ᵥ y j := by
    simp [transversalBackward, propagateZLabels, Fin.sum_univ_four, add_dotProduct, dotProduct_add]
    ring
  have he := congrArg PauliBinary.sign hDot
  simpa [Fin.sum_univ_four, Fin.prod_univ_four, PauliBinary.sign_add, mul_assoc] using he

/-- The paper's key update conjugates the pad exactly through the physical aligned CNOTs.
The amplitude vector may contain arbitrary entanglement. -/
theorem pauliCopies_distillationPadUpdate {n : ℕ} (p : cvqcPrivate5_FourPads n) (ψ : cvqcPrivate5_Copies n → ℂ) :
    (pauliCopies p.1 p.2 ψ ∘ transversalBackward) =
      pauliCopies (distillationPadUpdate n p).1 (distillationPadUpdate n p).2 (ψ ∘ transversalBackward) := by
  funext x
  change _ =
    pauliCopies (propagateXLabels p.1) (propagateZLabels p.2) (ψ ∘ transversalBackward) x
  have he : transversalBackward x + p.1 = transversalBackward (x + propagateXLabels p.1) := by
    rw [cvqcPrivate5_transversalBackward_map_add]
    exact congrArg (transversalBackward x + ·) ((cvqcPrivate5_updateXEquiv n).left_inv p.1).symm
  simp only [Function.comp_apply, pauliCopies]
  change (∏ j : Fin 4, PauliBinary.sign (p.2 j ⬝ᵥ (transversalBackward x + p.1) j)) *
      ψ (transversalBackward x + p.1) =
    (∏ j : Fin 4, PauliBinary.sign (propagateZLabels p.2 j ⬝ᵥ (x + propagateXLabels p.1) j)) *
      ψ (transversalBackward (x + propagateXLabels p.1))
  rw [he, cvqcPrivate5_transversalBackward_phaseCharacter]

private theorem cvqcPrivate5_trapJoin_trapBlock {n : ℕ} (x : cvqcPrivate5_Word (3 * n)) : trapJoin (trapBlock x) = x := by
  funext j
  change x (finProdFinEquiv (finProdFinEquiv.symm j)) = x j
  rw [Equiv.apply_symm_apply]

/-- The first-copy key remains live. The three measured-copy keys are flattened in
measurement order, independently of the surviving key. -/
def splitDistillationKeys (n : ℕ) : cvqcPrivate5_FourPads n ≃ cvqcPrivate5_Masks n × cvqcPrivate5_Masks (3 * n) where
  toFun p := ((p.1 0, p.2 0), (trapJoin (fun j => p.1 j.succ), trapJoin (fun j => p.2 j.succ)))
  invFun p := (Fin.cons p.1.1 (trapBlock p.2.1), Fin.cons p.1.2 (trapBlock p.2.2))
  left_inv p := by
    apply Prod.ext <;> funext j <;> refine Fin.cases ?_ (fun k => ?_) j
    all_goals simp
  right_inv p := by
    apply Prod.ext
    · rfl
    · change (trapJoin (trapBlock p.2.1), trapJoin (trapBlock p.2.2)) = p.2
      rw [cvqcPrivate5_trapJoin_trapBlock, cvqcPrivate5_trapJoin_trapBlock, Prod.eta]

/-- Measuring X instead of Z exchanges the roles of the two pad bits on that coordinate. -/
def measurementPadEquiv {m : ℕ} (inX : Fin m → Bool) : cvqcPrivate5_Masks m ≃ cvqcPrivate5_Masks m where
  toFun p := (fun j => if inX j then p.2 j else p.1 j,
              fun j => if inX j then p.1 j else p.2 j)
  invFun p := (fun j => if inX j then p.2 j else p.1 j,
               fun j => if inX j then p.1 j else p.2 j)
  left_inv p := by
    apply Prod.ext <;> funext j <;>
      change (if inX j then (if inX j then _ else _) else (if inX j then _ else _)) = _
    all_goals cases inX j <;> simp
  right_inv p := by
    apply Prod.ext <;> funext j <;>
      change (if inX j then (if inX j then _ else _) else (if inX j then _ else _)) = _
    all_goals cases inX j <;> simp

/-- Reindex a joint uniform key sum after the honest CNOTs and the public basis choice.
The test may read the live key and any consumed key simultaneously. -/
theorem distillation_uniformKeys_reindex {n : ℕ} {T : Type*} [AddCommMonoid T]
    (inX : Fin (3 * n) → Bool) (f : cvqcPrivate5_Masks n → cvqcPrivate5_Masks (3 * n) → T) :
    (∑ p : cvqcPrivate5_FourPads n, f (splitDistillationKeys n (distillationPadUpdate n p)).1
      (measurementPadEquiv inX (splitDistillationKeys n (distillationPadUpdate n p)).2)) =
      ∑ live : cvqcPrivate5_Masks n, ∑ consumed : cvqcPrivate5_Masks (3 * n), f live consumed := by
  let e := ((distillationPadUpdate n).trans (splitDistillationKeys n)).trans
    ((Equiv.refl (cvqcPrivate5_Masks n)).prodCongr (measurementPadEquiv inX))
  calc
    _ = ∑ p : cvqcPrivate5_Masks n × cvqcPrivate5_Masks (3 * n), f p.1 p.2 := Equiv.sum_comp e _
    _ = _ := Fintype.sum_prod_type _

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedBellMeasurement


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

abbrev Positions (v : ℕ) := Fin 3 × Fin (7 ^ v)
abbrev Report (v : ℕ) := BinaryWord (Positions v)

/-- The ideal Bell measurement applies CNOT followed by X/Z reports on its first/second wire. -/
noncomputable def logicalBell {Ref : Type*} (ψ : Bool × Bool → Ref → ℂ)
    (xz : Bool × Bool) (r : Ref) : ℂ :=
  ∑ d, hadamard xz.1 d * ψ (d, xor d xz.2) r

/-- Literal encrypted Bell measurement, indexed by the two fine-grained reported strings. -/
noncomputable def encryptedBell {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (r : Ref) : ℂ :=
  fourier (fun a (br : Report v × Ref) =>
    cnot (encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ))) a br.1 br.2)
      raw.1 (raw.2, r)

/-- Both trap/code checks must accept before a logical Bell report is produced. -/
noncomputable def decodeBell (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : Report v × Report v) : Option (Bool × Bool) := do
  let x ← decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1
  let z ← decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2
  return (x, z)

private noncomputable def cvqcPrivate6_encryptedBlock {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (ψ : Bool → Ref → ℂ) : Report v → Ref → ℂ :=
  encrypt π p (encodeWithTraps v ψ)

theorem steanePairAmplitude_apply {Ref : Type*} (v : ℕ)
    (ψ : Bool × Bool → Ref → ℂ) (a b : BinaryWord (Fin (7 ^ v))) (r : Ref) :
    steanePairAmplitude v ψ a b r =
      ∑ d : Bool, (CSS.logicalState v d).ofLp (bitsOfZMod a) *
        ∑ e : Bool, (CSS.logicalState v e).ofLp (bitsOfZMod b) * ψ (d, e) r := by
  simp only [steanePairAmplitude, encodeSteanePair, QAlgorithms.tensorVec, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem encryptPair_attachTrapsPair {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (ψ : Bool × Bool → Ref → ℂ) (a b : Report v) (r : Ref) :
    encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ)) a b r =
      cvqcPrivate6_encryptedBlock v π p (fun d (br : Report v × Ref) =>
        cvqcPrivate6_encryptedBlock v π q (fun e t => ψ (d, e) t) br.1 br.2) a (b, r) := by
  unfold cvqcPrivate6_encryptedBlock encryptPair encrypt encodeWithTraps attachTrapsPair
  simp only [sign_add, steanePairAmplitude_apply]
  by_cases ha : zeroTraps (rawZIndex π p a)
  · by_cases hb : zeroTraps (rawZIndex π q b)
    · simp only [ha, hb, true_and, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      ring
    · simp [ha, hb]
  · simp [ha]

/-- Each accepted raw pair has precisely the matching ideal Bell amplitude times two scalars.
Rejection has zero amplitude for every reference basis entry. -/
theorem encryptedBell_branch {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (r : Ref) :
    encryptedBell v π p q ψ raw r = match decodeBell v π p q raw with
    | none => 0
    | some xz =>
      (xBranchScale v (cnotPadUpdate p q).1 raw.1 *
        zBranchScale v (cnotPadUpdate p q).2 raw.2) * logicalBell ψ xz r := by
  let p' := (cnotPadUpdate p q).1
  let q' := (cnotPadUpdate p q).2
  let φ (d : Bool) (br : Report v × Ref) :=
    cvqcPrivate6_encryptedBlock v π q' (fun e t => ψ (d, xor d e) t) br.1 br.2
  unfold encryptedBell
  have hCnot : (fun a (br : Report v × Ref) =>
      cnot (encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ))) a br.1 br.2) =
      cvqcPrivate6_encryptedBlock v π p' φ := by
    funext a br
    rw [homomorphicCNOT_encoded, encryptPair_attachTrapsPair]
  rw [hCnot]
  unfold cvqcPrivate6_encryptedBlock
  rw [decodeRawX_branch]
  change _ = match (do
    let x ← decodeRawX (strictDecX (Steane.checks v)) π p' raw.1
    let z ← decodeRawZ (strictDecZ (Steane.checks v)) π q' raw.2
    pure (x, z)) with
    | none => 0
    | some xz => (xBranchScale v p' raw.1 * zBranchScale v q' raw.2) * logicalBell ψ xz r
  cases hx : decodeRawX (strictDecX (Steane.checks v)) π p' raw.1 with
  | none => rfl
  | some x =>
    have hZ (d : Bool) : φ d (raw.2, r) =
        match decodeRawZ (strictDecZ (Steane.checks v)) π q' raw.2 with
        | none => 0
        | some z => zBranchScale v q' raw.2 * ψ (d, xor d z) r := by
      exact decodeRawZ_branch v π q' (fun e t => ψ (d, xor d e) t) raw.2 r
    simp only [hZ]
    cases hz : decodeRawZ (strictDecZ (Steane.checks v)) π q' raw.2 with
    | none => simp
    | some z =>
      change xBranchScale v p' raw.1 * (∑ d, hadamard x d *
        (zBranchScale v q' raw.2 * ψ (d, xor d z) r)) = _
      simp only [logicalBell, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring

private theorem cvqcPrivate6_decodeBell_eq_some_iff (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : Report v × Report v) (xz : Bool × Bool) :
    decodeBell v π p q raw = some xz ↔
      decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1 = some xz.1 ∧
      decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2 = some xz.2 := by
  rcases raw with ⟨a, b⟩
  rcases xz with ⟨x, z⟩
  unfold decodeBell
  dsimp only
  cases decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 a <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 b <;> simp

/-- Erase both raw records after using the decoded Bell bits for the continuation. -/
theorem reportDensity_encryptedBell {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (xz : Bool × Bool) (r s : Ref) :
    reportDensity (decodeBell v π p q) (encryptedBell v π p q ψ) xz r s =
      logicalBell ψ xz r * star (logicalBell ψ xz s) := by
  let sx := xBranchScale v (cnotPadUpdate p q).1
  let sz := zBranchScale v (cnotPadUpdate p q).2
  let dx := decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1
  let dz := decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2
  refine reportDensity_of_scalars _ _ (fun raw => sx raw.1 * sz raw.2) (logicalBell ψ) xz ?_ ?_ r s
  · intro raw h t
    rw [encryptedBell_branch, h]
  · have he (raw : Report v × Report v) :
        decodeBell v π p q raw = some xz ↔ dx raw.1 = some xz.1 ∧ dz raw.2 = some xz.2 :=
      cvqcPrivate6_decodeBell_eq_some_iff v π p q raw xz
    simp only [reportWeight, Finset.sum_filter, Fintype.sum_prod_type, he, norm_mul, mul_pow]
    have hs (a b : Report v) :
        (if dx a = some xz.1 ∧ dz b = some xz.2 then ‖sx a‖ ^ 2 * ‖sz b‖ ^ 2 else 0) =
          (if dx a = some xz.1 then ‖sx a‖ ^ 2 else 0) *
          (if dz b = some xz.2 then ‖sz b‖ ^ 2 else 0) := by
      by_cases hx : dx a = some xz.1 <;> by_cases hz : dz b = some xz.2 <;> simp [hx, hz]
    simp only [hs, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← reportWeight_eq_sum_ite dx sx xz.1, ← reportWeight_eq_sum_ite dz sz xz.2,
      show reportWeight dx sx xz.1 = 1 from xBranchScale_weight v π (cnotPadUpdate p q).1 xz.1,
      show reportWeight dz sz xz.2 = 1 from zBranchScale_weight v π (cnotPadUpdate p q).2 xz.2,
      one_mul]

private noncomputable def cvqcPrivate6_encryptedResourceInput {Ref : Type*}
    (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (U : Matrix Bool Bool ℂ) (ψ : Bool → Ref → ℂ)
    (ij : Bool × Bool) (or : Report v × Ref) : ℂ :=
  cvqcPrivate6_encryptedBlock v π k (fun o r => (↑(Real.sqrt 2) : ℂ)⁻¹ * U o ij.2 * ψ ij.1 r) or.1 or.2

/-- The third register (the second endpoint) stays encrypted when consuming an encoded
Choi resource. Its reference carries the output ciphertext coordinates and any spectator. -/
theorem reportDensity_encryptedBell_resource {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q k : Pad (Positions v))
    (U : Matrix Bool Bool ℂ) (ψ : Bool → Ref → ℂ) (xz : Bool × Bool)
    (a b : Report v) (r s : Ref) :
    reportDensity (decodeBell v π p q)
      (encryptedBell v π p q (cvqcPrivate6_encryptedResourceInput v π k U ψ)) xz (a, r) (b, s) =
      let φ o t := ∑ d, hadamard xz.1 d *
        ((↑(Real.sqrt 2) : ℂ)⁻¹ * U o (xor d xz.2) * ψ d t)
      encrypt π k (encodeWithTraps v φ) a r * star (encrypt π k (encodeWithTraps v φ) b s) := by
  rw [reportDensity_encryptedBell]
  dsimp only
  have h (c : Report v) (t : Ref) :
      logicalBell (cvqcPrivate6_encryptedResourceInput v π k U ψ) xz (c, t) =
        encrypt π k (encodeWithTraps v (fun o t => ∑ d, hadamard xz.1 d *
          ((↑(Real.sqrt 2) : ℂ)⁻¹ * U o (xor d xz.2) * ψ d t))) c t := by
    unfold logicalBell cvqcPrivate6_encryptedResourceInput cvqcPrivate6_encryptedBlock encrypt encodeWithTraps
    by_cases ht : zeroTraps (rawZIndex π k c)
    · simp only [if_pos ht, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      ring
    · simp [ht]
  rw [h, h]

private noncomputable def cvqcPrivate6_boolPhase (x d : Bool) : ℂ := if x && d then -1 else 1

/-- A single Bell branch through an EPR pair with a gate on the output endpoint. -/
theorem logicalBell_chosenResource {Ref : Type*}
    (U : Matrix Bool Bool ℂ) (ψ : Bool → Ref → ℂ) (x z o : Bool) (r : Ref) :
    (∑ d, hadamard x d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * U o (xor d z) * ψ d r)) =
      (2 : ℂ)⁻¹ * ∑ d, U o d * (cvqcPrivate6_boolPhase x (xor d z) * ψ (xor d z) r) := by
  have hhalf : ((↑(Real.sqrt 2) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change _ = _
  rw [← hhalf]
  cases x <;> cases z <;>
    simp [hadamard, cvqcPrivate6_boolPhase] <;> ring

/-- Applying H to the teleported frame exchanges the report labels and contributes a
global sign when both bits are set. This sign disappears from the density matrix. -/
theorem logicalBell_hadamardResource {Ref : Type*}
    (ψ : Bool → Ref → ℂ) (x z o : Bool) (r : Ref) :
    (∑ d, hadamard x d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o (xor d z) * ψ d r)) =
      ((2 : ℂ)⁻¹ * cvqcPrivate6_boolPhase x z) *
        (cvqcPrivate6_boolPhase z (xor o x) * ∑ d, hadamard (xor o x) d * ψ d r) := by
  rw [logicalBell_chosenResource]
  cases x <;> cases z <;> cases o <;>
    simp [hadamard, cvqcPrivate6_boolPhase] <;> ring

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedBellComposition


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The literal physical Bell operation on a pair of already encoded blocks. -/
noncomputable def measureRawPair {v : ℕ} {Ref : Type*}
    (ψ : Report v → Report v → Ref → ℂ) (raw : Report v × Report v) (r : Ref) : ℂ :=
  fourier (fun a (br : Report v × Ref) => ψ a (br.1 + a) br.2) raw.1 (raw.2, r)

private theorem cvqcPrivate7_measureRawPair_smul {v : ℕ} {Ref : Type*}
    (s : ℂ) (ψ : Report v → Report v → Ref → ℂ) (raw : Report v × Report v) (r : Ref) :
    measureRawPair (fun a b u => s * ψ a b u) raw r = s * measureRawPair ψ raw r := by
  unfold measureRawPair fourier
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem cvqcPrivate7_measureRawPair_zero {v : ℕ} {Ref : Type*} (raw : Report v × Report v) (r : Ref) :
    measureRawPair (fun _ _ _ => 0) raw r = 0 := by
  simp [measureRawPair, TrapCode.fourier]

/-- Pair of independently padded Steane blocks whose logical amplitudes may be entangled. -/
noncomputable def encodedPair {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (a b : Report v) (r : Ref) : ℂ :=
  encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ)) a b r

noncomputable def encodedPairKernel (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) (u : Bool × Bool) : ℂ :=
  sign (p.z ⬝ᵥ (a + p.x) + q.z ⬝ᵥ (b + q.x)) *
    if zeroTraps (rawZIndex π p a) ∧ zeroTraps (rawZIndex π q b) then
      plusTrapScale (Fin (7 ^ v)) ^ 2 *
      ((CSS.logicalState v u.1).ofLp (bitsOfZMod (dataPart (rawZIndex π p a))) *
        (CSS.logicalState v u.2).ofLp (bitsOfZMod (dataPart (rawZIndex π q b)))) else 0

theorem encodedPair_as_kernel {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (a b : Report v) (r : Ref) :
    encodedPair v π p q ψ a b r = ∑ u, encodedPairKernel v π p q a b u * ψ u r := by
  unfold encodedPair encodedPairKernel encryptPair attachTrapsPair
  by_cases h : zeroTraps (rawZIndex π p a) ∧ zeroTraps (rawZIndex π q b)
  · simp only [if_pos h, steanePairAmplitude, encodeSteanePair, QAlgorithms.tensorVec,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [h]

/-- One logical Bell contraction commutes with the actual ciphertext encoding
on an arbitrary jointly prepared second pair. -/
theorem logicalBell_encodedPair {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : (Bool × Bool) → (Bool × Bool) → Ref → ℂ)
    (xz : Bool × Bool) (a b : Report v) (r : Ref) :
    logicalBell (fun u (br : (Report v × Report v) × Ref) =>
      encodedPair v π p q (ψ u) br.1.1 br.1.2 br.2) xz ((a, b), r) =
      encodedPair v π p q (fun d t => logicalBell (fun c s => ψ c d s) xz t) a b r := by
  simp only [logicalBell, encodedPair_as_kernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

noncomputable def bellScale (v : ℕ) (p q : Pad (Positions v))
    (raw : Report v × Report v) : ℂ :=
  xBranchScale v (cnotPadUpdate p q).1 raw.1 * zBranchScale v (cnotPadUpdate p q).2 raw.2

/-- Two literal encrypted Bell consumptions on different jointly prepared pairs. -/
noncomputable def encryptedBellTwice {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q k l : Pad (Positions v)) (ψ : (Bool × Bool) → (Bool × Bool) → Ref → ℂ)
    (raw : (Report v × Report v) × (Report v × Report v)) (r : Ref) : ℂ :=
  measureRawPair (fun a b r => encryptedBell v π p q
    (fun u (br : (Report v × Report v) × Ref) =>
      encodedPair v π k l (ψ u) br.1.1 br.1.2 br.2) raw.1 ((a, b), r)) raw.2 r

/-- Pair two accepted labels when neither constituent measurement rejects. -/
def decodeBoth {A B U V : Type*} (d : A → Option U) (e : B → Option V)
    (r : A × B) : Option (U × V) :=
  match d r.1 with
  | none => none
  | some u =>
    match e r.2 with
    | none => none
    | some v => some (u, v)

private theorem cvqcPrivate7_decodeBoth_eq_some {A B U V : Type*} (d : A → Option U) (e : B → Option V)
    (r : A × B) (uv : U × V) :
    decodeBoth d e r = some uv ↔ d r.1 = some uv.1 ∧ e r.2 = some uv.2 := by
  rcases r with ⟨a, b⟩
  rcases uv with ⟨u, v⟩
  unfold decodeBoth
  dsimp only
  cases d a <;> cases e b <;> simp

/-- Each pair of accepted raw Bell records yields its sequential ideal Bell branch.
The two raw-dependent factors are independent of the retained quantum state. -/
theorem encryptedBellTwice_branch {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q k l : Pad (Positions v)) (ψ : (Bool × Bool) → (Bool × Bool) → Ref → ℂ)
    (raw : (Report v × Report v) × (Report v × Report v)) (r : Ref) :
    encryptedBellTwice v π p q k l ψ raw r =
      match decodeBoth (decodeBell v π p q) (decodeBell v π k l) raw with
      | none => 0
      | some (d, e) => (bellScale v p q raw.1 * bellScale v k l raw.2) *
          logicalBell (fun b t => logicalBell (fun a s => ψ a b s) d t) e r := by
  unfold encryptedBellTwice decodeBoth
  cases hd : decodeBell v π p q raw.1 with
  | none =>
    have h : (fun a b r => encryptedBell v π p q
        (fun u (br : (Report v × Report v) × Ref) =>
          encodedPair v π k l (ψ u) br.1.1 br.1.2 br.2) raw.1 ((a, b), r)) =
        (fun _ _ _ => 0) := by
      funext a b t
      rw [encryptedBell_branch, hd]
    rw [h, cvqcPrivate7_measureRawPair_zero]
  | some d =>
    let φ (b : Bool × Bool) (t : Ref) := logicalBell (fun a s => ψ a b s) d t
    have h : (fun a b r => encryptedBell v π p q
        (fun u (br : (Report v × Report v) × Ref) =>
          encodedPair v π k l (ψ u) br.1.1 br.1.2 br.2) raw.1 ((a, b), r)) =
        (fun a b t => bellScale v p q raw.1 * encodedPair v π k l φ a b t) := by
      funext a b t
      rw [encryptedBell_branch, hd]
      dsimp only
      rw [logicalBell_encodedPair]
      rfl
    rw [h, cvqcPrivate7_measureRawPair_smul]
    change bellScale v p q raw.1 * encryptedBell v π k l φ raw.2 r = _
    rw [encryptedBell_branch]
    cases he : decodeBell v π k l raw.2 <;> simp [bellScale, mul_assoc, φ]

theorem reportWeight_decodeBoth {A B U V : Type*}
    [Fintype A] [Fintype B] [DecidableEq U] [DecidableEq V]
    (d : A → Option U) (e : B → Option V) (σ : A → ℂ) (τ : B → ℂ) (uv : U × V) :
    reportWeight (decodeBoth d e) (fun r => σ r.1 * τ r.2) uv =
      reportWeight d σ uv.1 * reportWeight e τ uv.2 := by
  simp only [reportWeight_eq_sum_ite, Fintype.sum_prod_type, norm_mul, mul_pow]
  have h (a : A) (b : B) :
      (if decodeBoth d e (a, b) = some uv then ‖σ a‖ ^ 2 * ‖τ b‖ ^ 2 else 0) =
        (if d a = some uv.1 then ‖σ a‖ ^ 2 else 0) *
        (if e b = some uv.2 then ‖τ b‖ ^ 2 else 0) := by
    by_cases ha : d a = some uv.1 <;> by_cases hb : e b = some uv.2 <;>
      simp [cvqcPrivate7_decodeBoth_eq_some, ha, hb]
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem cvqcPrivate7_decodeBell_eq_decodeBoth (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) :
    decodeBell v π p q = decodeBoth
      (decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1)
      (decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2) := by
  funext raw
  unfold decodeBell decodeBoth
  cases decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2 <;> rfl

theorem reportWeight_bellScale (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (xz : Bool × Bool) :
    reportWeight (decodeBell v π p q) (bellScale v p q) xz = 1 := by
  unfold bellScale
  rw [cvqcPrivate7_decodeBell_eq_decodeBoth, reportWeight_decodeBoth, xBranchScale_weight, zBranchScale_weight, one_mul]

/-- The joint decoded record instrument for two literal encrypted Bell measurements,
including on an input entangled across both pairs and an arbitrary reference. -/
theorem reportDensity_encryptedBellTwice {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q k l : Pad (Positions v))
    (ψ : (Bool × Bool) → (Bool × Bool) → Ref → ℂ) (de : (Bool × Bool) × (Bool × Bool))
    (r s : Ref) :
    reportDensity (decodeBoth (decodeBell v π p q) (decodeBell v π k l))
      (encryptedBellTwice v π p q k l ψ) de r s =
      let φ (t : Ref) := logicalBell
        (fun b y => logicalBell (fun a x => ψ a b x) de.1 y) de.2 t
      φ r * star (φ s) := by
  let D := decodeBoth (decodeBell v π p q) (decodeBell v π k l)
  let B (u : (Bool × Bool) × (Bool × Bool)) (t : Ref) :=
    logicalBell (fun b y => logicalBell (fun a x => ψ a b x) u.1 y) u.2 t
  let S (raw : (Report v × Report v) × (Report v × Report v)) :=
    bellScale v p q raw.1 * bellScale v k l raw.2
  have hraw (raw : (Report v × Report v) × (Report v × Report v))
      (hd : D raw = some de) (t : Ref) :
      encryptedBellTwice v π p q k l ψ raw t = S raw * B de t := by
    rw [encryptedBellTwice_branch]
    change decodeBoth (decodeBell v π p q) (decodeBell v π k l) raw = some de at hd
    rw [hd]
  have hweight : reportWeight D S de = 1 := by
    dsimp only [D, S]
    rw [reportWeight_decodeBoth, reportWeight_bellScale, reportWeight_bellScale, one_mul]
  exact reportDensity_of_scalars D (encryptedBellTwice v π p q k l ψ) S B de hraw hweight r s

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GardenHoseRouting


set_option autoImplicit false

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary
open TrapCode
open scoped Matrix Classical

/-- Positions holding the basis words on the upper and lower tracks. -/
abbrev Tracks (ι : Type*) := BinaryWord ι × BinaryWord ι

/-- First and second components of a Bell record are the X- and Z-basis reports. -/
abbrev BellReports (ι : Type*) := Tracks ι × Tracks ι

/-- The routing bit swaps the two endpoint bundles simultaneously. -/
def route {A : Type*} (c : Bool) (a : A × A) : A × A := if c then a.swap else a

private theorem cvqcPrivate8_route_involutive {A : Type*} (c : Bool) : Function.Involutive (@route A c) := by
  intro a
  cases c <;> cases a <;> rfl

/-- The member at the public masked selector uses exactly the verifier's private routing bit. -/
theorem maskedRoute (c γ : Bool) : xor (xor c γ) γ = c := by
  cases c <;> cases γ <;> rfl

/-- The input resource is the product of the track EPR states with second endpoints routed,
then decorated by the lower-track gate. An output resource uses the identity for that gate.
Rows index second endpoints, columns index first endpoints. -/
noncomputable def resourceLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) :
    Matrix (Tracks ι) (Tracks ι) ℂ :=
  fun out endpoint => if out.1 = (route c endpoint).1 then
    plusTrapScale ι ^ 2 * E out.2 (route c endpoint).2 else 0

/-- Componentwise addition controls two bundles of transversal CNOTs and reports. -/
def addTracks {ι : Type*} (a b : Tracks ι) : Tracks ι :=
  (a.1 + b.1, a.2 + b.2)

/-- Binary phase exponent across the two tracks. -/
def trackDot {ι : Type*} [Fintype ι] (a b : Tracks ι) : ZMod 2 :=
  (a.1 ⬝ᵥ b.1) + (a.2 ⬝ᵥ b.2)

private theorem cvqcPrivate8_addTracks_cancel {ι : Type*} (a b : Tracks ι) :
    addTracks (addTracks a b) b = a := by
  have h (x y : ZMod 2) : x + y + y = x := by decide +revert
  exact Prod.ext (funext fun i => h (a.1 i) (b.1 i)) (funext fun i => h (a.2 i) (b.2 i))

private def cvqcPrivate8_addTracksEquiv {ι : Type*} (a : Tracks ι) : Tracks ι ≃ Tracks ι :=
  Function.Involutive.toPerm (fun b => addTracks b a) (fun b => cvqcPrivate8_addTracks_cancel b a)

/-- The logical Pauli frame induced by the two Bell outcomes, in X-then-Z order. -/
noncomputable def teleportFrame {ι Ref : Type*} [Fintype ι]
    (reports : BellReports ι) (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) : ℂ :=
  sign (trackDot reports.1 (addTracks out reports.2)) * ψ (addTracks out reports.2) r

/-- Measuring CNOT targets in Z fixes their pre-CNOT values. The remaining sum is the
X-basis transform on the CNOT controls, one over each of the two tracks. -/
noncomputable def measureLayer {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (resource : Matrix (Tracks ι) (Tracks ι) ℂ) (reports : BellReports ι)
    (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) : ℂ :=
  plusTrapScale ι ^ 2 * ∑ a : Tracks ι,
    sign (trackDot reports.1 a) * ψ a r * resource out (addTracks a reports.2)

/-- The routed ideal action within a layer. The upper output track has no gate decoration. -/
noncomputable def applyLayer {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (ψ : Tracks ι → Ref → ℂ)
    (out : Tracks ι) (r : Ref) : ℂ :=
  ∑ w, E out.2 w * ψ (route c (out.1, w)) r

/-- Exact branch of one garden-hose layer, including its Bell probability amplitude. -/
theorem measureLayer_resourceLayer {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (reports : BellReports ι)
    (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureLayer (resourceLayer c E) reports ψ out r =
      plusTrapScale ι ^ 4 * applyLayer c E (teleportFrame reports ψ) out r := by
  unfold measureLayer
  let e := cvqcPrivate8_addTracksEquiv reports.2
  rw [← Equiv.sum_comp e]
  change _ * (∑ a : Tracks ι,
    sign (trackDot reports.1 (addTracks a reports.2)) *
      ψ (addTracks a reports.2) r * resourceLayer c E out
        (addTracks (addTracks a reports.2) reports.2)) = _
  simp only [cvqcPrivate8_addTracks_cancel]
  change _ * (∑ a, _ * resourceLayer c E out a) = _
  let f := (cvqcPrivate8_route_involutive (A := BinaryWord ι) c).toPerm
  rw [← Equiv.sum_comp f]
  change _ * (∑ a : Tracks ι,
    teleportFrame reports ψ (route c a) r * resourceLayer c E out (route c a)) = _
  unfold resourceLayer applyLayer
  have hroute (a : Tracks ι) : route c (route c a) = a := cvqcPrivate8_route_involutive c a
  simp only [hroute, Fintype.sum_prod_type_right, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem applyLayer_identity {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    applyLayer c (1 : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) ψ out r = ψ (route c out) r := by
  simp [applyLayer, Matrix.one_apply, ite_mul]

/-- One-track frame, parametrized by the X and Z measurement reports in that order. -/
noncomputable def frame {ι Ref : Type*} [Fintype ι] (report : BinaryWord ι × BinaryWord ι)
    (ψ : BinaryWord ι → Ref → ℂ) (o : BinaryWord ι) (r : Ref) : ℂ :=
  sign (report.1 ⬝ᵥ (o + report.2)) * ψ (o + report.2) r

/-- Select the upper track's two Bell reports. -/
def upperReports {ι : Type*} (m : BellReports ι) : BinaryWord ι × BinaryWord ι :=
  (m.1.1, m.2.1)

/-- Select the lower track's two Bell reports. -/
def lowerReports {ι : Type*} (m : BellReports ι) : BinaryWord ι × BinaryWord ι :=
  (m.1.2, m.2.2)

/-- Tensor product of the input with the independent lower-track ancilla. -/
def tensorTracks {ι Ref : Type*} (ψ χ : BinaryWord ι → Ref → ℂ)
    (a : Tracks ι) (r : Ref) : ℂ := ψ a.1 r * χ a.2 r

private theorem cvqcPrivate8_teleportFrame_tensor {ι Ref : Type*} [Fintype ι]
    (reports : BellReports ι) (ψ χ : BinaryWord ι → Ref → ℂ) :
    teleportFrame reports (tensorTracks ψ χ) =
      tensorTracks (frame (upperReports reports) ψ) (frame (lowerReports reports) χ) := by
  funext o r
  simp only [teleportFrame, tensorTracks, frame, upperReports, lowerReports, trackDot,
    addTracks, sign_add]
  ring

/-- Action of a gate on one track, leaving all reference coordinates intact. -/
noncomputable def trackGate {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (ψ : BinaryWord ι → Ref → ℂ)
    (o : BinaryWord ι) (r : Ref) : ℂ := ∑ a, E o a * ψ a r

private theorem cvqcPrivate8_applyLayer_tensor_false {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (ψ χ : BinaryWord ι → Ref → ℂ) :
    applyLayer false E (tensorTracks ψ χ) = tensorTracks ψ (trackGate E χ) := by
  funext o r
  simp only [applyLayer, route, Bool.false_eq_true, if_false, tensorTracks, trackGate,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem cvqcPrivate8_applyLayer_tensor_true {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (ψ χ : BinaryWord ι → Ref → ℂ) :
    applyLayer true E (tensorTracks ψ χ) = tensorTracks χ (trackGate E ψ) := by
  funext o r
  simp only [applyLayer, route, if_true, tensorTracks, trackGate, Prod.swap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Literal contraction of the selected input resource followed by the output resource. -/
noncomputable def measureGadget {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) : ℂ :=
  measureLayer (resourceLayer c 1) o (measureLayer (resourceLayer c E) i ψ) out r

private theorem cvqcPrivate8_measureGadget_eq {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ : Tracks ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget c E i o ψ out r = plusTrapScale ι ^ 8 *
      teleportFrame o (applyLayer c E (teleportFrame i ψ)) (route c out) r := by
  unfold measureGadget
  rw [measureLayer_resourceLayer, applyLayer_identity]
  unfold teleportFrame
  rw [measureLayer_resourceLayer]
  ring_nf
  rfl

/-- Straight routing sends the lower input through the decorated gate. The live data is
on the upper track throughout and its Bell frame is updated in that track. -/
theorem measureGadget_straight {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget false E i o (tensorTracks ψ χ) out r = plusTrapScale ι ^ 8 *
      tensorTracks (frame (upperReports o) (frame (upperReports i) ψ))
        (frame (lowerReports o) (trackGate E (frame (lowerReports i) χ))) out r := by
  rw [cvqcPrivate8_measureGadget_eq, cvqcPrivate8_teleportFrame_tensor, cvqcPrivate8_applyLayer_tensor_false, cvqcPrivate8_teleportFrame_tensor]
  rfl

/-- Crossed routing sends the live data through the decorated gate and back to the upper
track, while the other input returns to the lower track. -/
theorem measureGadget_crossed {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget true E i o (tensorTracks ψ χ) out r = plusTrapScale ι ^ 8 *
      tensorTracks (frame (lowerReports o) (trackGate E (frame (upperReports i) ψ)))
        (frame (upperReports o) (frame (lowerReports i) χ)) out r := by
  rw [cvqcPrivate8_measureGadget_eq, cvqcPrivate8_teleportFrame_tensor, cvqcPrivate8_applyLayer_tensor_true, cvqcPrivate8_teleportFrame_tensor]
  unfold tensorTracks
  rw [mul_comm (frame (upperReports o) (frame (lowerReports i) χ) _ _)]
  rfl

/-- Frame addition is exact after accounting for the phase from commuting X and Z. -/
theorem frame_merge {ι Ref : Type*} [Fintype ι]
    (p q : BinaryWord ι × BinaryWord ι) (ψ : BinaryWord ι → Ref → ℂ)
    (out : BinaryWord ι) (r : Ref) :
    frame p (frame q ψ) out r =
      sign (p.1 ⬝ᵥ q.2) * frame (p.1 + q.1, p.2 + q.2) ψ out r := by
  have hdouble (a : ZMod 2) : a + a = 0 := by decide +revert
  have hexp :
      p.1 ⬝ᵥ (out + p.2) + q.1 ⬝ᵥ (out + p.2 + q.2) =
        p.1 ⬝ᵥ q.2 + (p.1 + q.1) ⬝ᵥ (out + (p.2 + q.2)) := by
    rw [add_dotProduct, ← add_assoc out p.2 q.2,
      dotProduct_add p.1 (out + p.2) q.2]
    rw [← add_assoc (p.1 ⬝ᵥ q.2), add_left_comm (p.1 ⬝ᵥ q.2),
      hdouble, add_zero]
  simp only [frame, ← mul_assoc, ← sign_add, hexp]
  rw [add_assoc out p.2 q.2]

/-- Transversal H swaps the two frame labels, with the specified global phase. -/
theorem fourier_frame {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (p : BinaryWord ι × BinaryWord ι) (ψ : BinaryWord ι → Ref → ℂ)
    (out : BinaryWord ι) (r : Ref) :
    fourier (frame p ψ) out r =
      sign (p.2 ⬝ᵥ p.1) * frame p.swap (fourier ψ) out r := by
  change fourier (encrypt (Equiv.refl ι) ⟨p.2, p.1⟩ ψ) out r = _
  rw [fourier_encrypt]
  have hdouble (a : ZMod 2) : a + a = 0 := by decide +revert
  have hexp : out ⬝ᵥ p.2 = p.2 ⬝ᵥ p.1 + p.2 ⬝ᵥ (out + p.1) := by
    rw [dotProduct_add, dotProduct_comm p.2 out,
      ← add_assoc, add_comm (p.2 ⬝ᵥ p.1) (out ⬝ᵥ p.2), add_assoc, hdouble, add_zero]
  change sign (out ⬝ᵥ p.2) * fourier ψ (out + p.1) r =
    sign (p.2 ⬝ᵥ p.1) * (sign (p.2 ⬝ᵥ (out + p.1)) * fourier ψ (out + p.1) r)
  rw [← mul_assoc, ← sign_add, hexp]

/-- Matrix of the tensor product of Hadamards on a track. -/
noncomputable def bundleH {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix (BinaryWord ι) (BinaryWord ι) ℂ := fun a b => plusTrapScale ι * sign (a ⬝ᵥ b)

theorem trackGate_bundleH {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : BinaryWord ι → Ref → ℂ) :
    trackGate bundleH ψ = fourier ψ := by
  funext a r
  simp only [trackGate, bundleH, TrapCode.fourier, Finset.mul_sum, mul_assoc]

/-- CNOT on the two positions of a two-qubit track. -/
def bundleCNOTWord (w : BinaryWord (Fin 2)) : BinaryWord (Fin 2) :=
  ![w 0, w 1 + w 0]

private theorem cvqcPrivate8_bundleCNOTWord_involutive : Function.Involutive bundleCNOTWord := by
  intro w
  have h (a b : ZMod 2) : a + b + b = a := by decide +revert
  funext j
  fin_cases j <;> simp [bundleCNOTWord, h]

/-- Basis permutation matrix of a gate decorating a two-qubit lower track. -/
noncomputable def bundleCNOT : Matrix (BinaryWord (Fin 2)) (BinaryWord (Fin 2)) ℂ :=
  fun a b => if bundleCNOTWord b = a then 1 else 0

theorem trackGate_bundleCNOT {Ref : Type*} (ψ : BinaryWord (Fin 2) → Ref → ℂ)
    (a : BinaryWord (Fin 2)) (r : Ref) :
    trackGate bundleCNOT ψ a r = ψ (bundleCNOTWord a) r := by
  have h (b : BinaryWord (Fin 2)) : bundleCNOTWord b = a ↔ b = bundleCNOTWord a :=
    ⟨fun hb => by rw [← hb, cvqcPrivate8_bundleCNOTWord_involutive b],
      fun hb => by rw [hb, cvqcPrivate8_bundleCNOTWord_involutive a]⟩
  simp [trackGate, bundleCNOT, h, ite_mul]

/-- In X/Z report order the phase covector and bit-flip vector update contravariantly. -/
def cnotFrameUpdate (p : BinaryWord (Fin 2) × BinaryWord (Fin 2)) :
    BinaryWord (Fin 2) × BinaryWord (Fin 2) :=
  (![p.1 0 + p.1 1, p.1 1], bundleCNOTWord p.2)

theorem bundleCNOT_frame {Ref : Type*}
    (p : BinaryWord (Fin 2) × BinaryWord (Fin 2))
    (ψ : BinaryWord (Fin 2) → Ref → ℂ) (a : BinaryWord (Fin 2)) (r : Ref) :
    trackGate bundleCNOT (frame p ψ) a r =
      frame (cnotFrameUpdate p) (trackGate bundleCNOT ψ) a r := by
  rw [trackGate_bundleCNOT]
  unfold frame
  rw [trackGate_bundleCNOT]
  have hw : bundleCNOTWord a + p.2 = bundleCNOTWord (a + (cnotFrameUpdate p).2) := by
    have h (x y z w : ZMod 2) : y + x + w = y + (w + z) + (x + z) := by decide +revert
    funext j
    fin_cases j
    · rfl
    · change a 1 + a 0 + p.2 1 = a 1 + (p.2 1 + p.2 0) + (a 0 + p.2 0)
      exact h (a 0) (a 1) (p.2 0) (p.2 1)
  rw [hw]
  congr 2
  let b := a + (cnotFrameUpdate p).2
  change p.1 ⬝ᵥ bundleCNOTWord b = (cnotFrameUpdate p).1 ⬝ᵥ b
  simp only [dotProduct, Fin.sum_univ_two, bundleCNOTWord, cnotFrameUpdate]
  change p.1 0 * b 0 + p.1 1 * (b 1 + b 0) =
    (p.1 0 + p.1 1) * b 0 + p.1 1 * b 1
  ring

/-- Merge Bell frames in the paper's X-report/Z-report order. -/
def addFrame {ι : Type*} (p q : BinaryWord ι × BinaryWord ι) :
    BinaryWord ι × BinaryWord ι :=
  (p.1 + q.1, p.2 + q.2)

/-- Global phase when applying one Pauli frame after another. -/
noncomputable def frameMergePhase {ι : Type*} [Fintype ι] (p q : BinaryWord ι × BinaryWord ι) : ℂ :=
  sign (p.1 ⬝ᵥ q.2)

/-- Frame update for the live upper track when routing is straight. -/
theorem measureGadget_straight_upperFrame {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget false E i o (tensorTracks ψ χ) out r =
      (plusTrapScale ι ^ 8 * frameMergePhase (upperReports o) (upperReports i)) *
      tensorTracks (frame (addFrame (upperReports o) (upperReports i)) ψ)
        (frame (lowerReports o) (trackGate E (frame (lowerReports i) χ))) out r := by
  rw [measureGadget_straight]
  unfold tensorTracks
  rw [frame_merge]
  unfold addFrame frameMergePhase
  ring

/-- Frame update for the live upper output when routing is crossed. The two concrete
Clifford covariance laws below discharge the premise. -/
theorem measureGadget_crossed_upperFrame {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) (i o : BellReports ι)
    (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref)
    (updated : BinaryWord ι × BinaryWord ι) (phase : ℂ)
    (h : ∀ a, trackGate E (frame (upperReports i) ψ) a r =
      phase * frame updated (trackGate E ψ) a r) :
    measureGadget true E i o (tensorTracks ψ χ) out r =
      (plusTrapScale ι ^ 8 * phase * frameMergePhase (lowerReports o) updated) *
      tensorTracks (frame (addFrame (lowerReports o) updated) (trackGate E ψ))
        (frame (upperReports o) (frame (lowerReports i) χ)) out r := by
  rw [measureGadget_crossed]
  unfold tensorTracks
  have ho : frame (lowerReports o) (trackGate E (frame (upperReports i) ψ)) out.1 r =
      phase * frame (lowerReports o) (frame updated (trackGate E ψ)) out.1 r := by
    let a := out.1 + (lowerReports o).2
    let s := sign ((lowerReports o).1 ⬝ᵥ a)
    change s * trackGate E (frame (upperReports i) ψ) a r =
      phase * (s * frame updated (trackGate E ψ) a r)
    rw [h]
    ring
  rw [ho, frame_merge]
  unfold addFrame frameMergePhase
  ring

theorem bundleH_frame {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (p : BinaryWord ι × BinaryWord ι) (ψ : BinaryWord ι → Ref → ℂ)
    (a : BinaryWord ι) (r : Ref) :
    trackGate bundleH (frame p ψ) a r =
      sign (p.2 ⬝ᵥ p.1) * frame p.swap (trackGate bundleH ψ) a r := by
  rw [trackGate_bundleH, trackGate_bundleH, fourier_frame]

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ParallelEncryptedBell


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

abbrev BellRecord (v : ℕ) := Report v × Report v
abbrev BellLabel := Bool × Bool

/-- Independent encoding of all input pairs, retaining arbitrary entanglement across them. -/
noncomputable def encodeBellPairs {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (words : Fin n → BellRecord v) (r : Ref) : ℂ :=
  ∑ labels : Fin n → BellLabel,
    (∏ i, encodedPairKernel v π (p i) (q i) (words i).1 (words i).2 (labels i)) * ψ labels r

private noncomputable def cvqcPrivate9_xCoefficient {v : ℕ} (a b : Report v) : ℂ :=
  plusTrapScale (Positions v) * sign (a ⬝ᵥ b)

/-- Multiple parallel transversal CNOTs followed by separate physical X/Z measurements. -/
noncomputable def measureRawPairs {Ref : Type*} (v n : ℕ)
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) : ℂ :=
  ∑ a : Fin n → Report v,
    (∏ i, cvqcPrivate9_xCoefficient (raw i).1 (a i)) *
      ψ (fun i => (a i, (raw i).2 + a i)) r

private noncomputable def cvqcPrivate9_rawBellKernel (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : BellRecord v) (label : BellLabel) : ℂ :=
  ∑ a : Report v, cvqcPrivate9_xCoefficient raw.1 a *
    encodedPairKernel v π p q a (raw.2 + a) label

private theorem cvqcPrivate9_measureRawPairs_encodeBellPairs {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    measureRawPairs v n (encodeBellPairs v n π p q ψ) raw r =
      ∑ labels : Fin n → BellLabel,
        (∏ i, cvqcPrivate9_rawBellKernel v π (p i) (q i) (raw i) (labels i)) * ψ labels r := by
  unfold measureRawPairs encodeBellPairs cvqcPrivate9_rawBellKernel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, mul_assoc]

private noncomputable def cvqcPrivate9_bellBasis (l k : BellLabel) (_ : Unit) : ℂ :=
  if k = l then 1 else 0

/-- The logical kernel for CNOT followed by X/Z measurement. -/
noncomputable def logicalBellKernel (report label : BellLabel) : ℂ :=
  if label.2 = xor label.1 report.2 then hadamard report.1 label.1 else 0

private theorem cvqcPrivate9_logicalBell_basis (report label : BellLabel) :
    logicalBell (cvqcPrivate9_bellBasis label) report () = logicalBellKernel report label := by
  rcases report with ⟨x, z⟩
  rcases label with ⟨a, b⟩
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [logicalBell, cvqcPrivate9_bellBasis, logicalBellKernel]

private theorem cvqcPrivate9_rawBellKernel_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : BellRecord v) (label : BellLabel) :
    cvqcPrivate9_rawBellKernel v π p q raw label =
      match decodeBell v π p q raw with
      | none => 0
      | some b => bellScale v p q raw * logicalBellKernel b label := by
  have h := encryptedBell_branch v π p q (cvqcPrivate9_bellBasis label) raw ()
  have hEnc (a b : Report v) :
      encodedPair v π p q (cvqcPrivate9_bellBasis label) a b () =
        encodedPairKernel v π p q a b label := by
    rw [encodedPair_as_kernel]
    simp only [cvqcPrivate9_bellBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hRaw : encryptedBell v π p q (cvqcPrivate9_bellBasis label) raw () =
      cvqcPrivate9_rawBellKernel v π p q raw label := by
    change measureRawPair (encodedPair v π p q (cvqcPrivate9_bellBasis label)) raw () = _
    unfold measureRawPair cvqcPrivate9_rawBellKernel
    simp only [fourier, hEnc, cvqcPrivate9_xCoefficient, Finset.mul_sum, mul_assoc]
  rw [hRaw] at h
  cases hd : decodeBell v π p q raw <;> simpa [hd, cvqcPrivate9_logicalBell_basis, bellScale] using h

/-- Store all logical measurement outcomes only if every physical Bell report is accepted. -/
noncomputable def decodeBellPairs (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) :
    Option (Fin n → BellLabel) :=
  if h : ∀ i, (decodeBell v π (p i) (q i) (raw i)).isSome then
    some (fun i => (decodeBell v π (p i) (q i) (raw i)).get (h i)) else none

theorem decodeBellPairs_eq_some (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) :
    decodeBellPairs v n π p q raw = some b ↔
      ∀ i, decodeBell v π (p i) (q i) (raw i) = some (b i) := by
  unfold decodeBellPairs
  by_cases h : ∀ i, (decodeBell v π (p i) (q i) (raw i)).isSome
  · rw [dif_pos h, Option.some.injEq, funext_iff]
    apply forall_congr'
    intro i
    exact ⟨fun hi => (Option.some_get (h i)).symm.trans (congrArg some hi),
      fun hi => Option.some.inj ((Option.some_get (h i)).trans hi)⟩
  · rw [dif_neg h]
    simp only [reduceCtorEq, false_iff]
    intro hb
    apply h
    intro i
    simp [hb i]

/-- Any malformed physical Bell report removes the entire branch for honest ciphertexts. -/
theorem measureRawPairs_reject_zero {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref)
    (h : decodeBellPairs v n π p q raw = none) :
    measureRawPairs v n (encodeBellPairs v n π p q ψ) raw r = 0 := by
  have hbad : ∃ i, decodeBell v π (p i) (q i) (raw i) = none := by
    by_contra! hv
    have hs (i : Fin n) : (decodeBell v π (p i) (q i) (raw i)).isSome := by
      cases hd : decodeBell v π (p i) (q i) (raw i) with
      | none => exact (hv i hd).elim
      | some bi => rfl
    unfold decodeBellPairs at h
    rw [dif_pos hs] at h
    cases h
  obtain ⟨i, hi⟩ := hbad
  rw [cvqcPrivate9_measureRawPairs_encodeBellPairs]
  apply Finset.sum_eq_zero
  intro b _
  have hz : cvqcPrivate9_rawBellKernel v π (p i) (q i) (raw i) (b i) = 0 := by
    rw [cvqcPrivate9_rawBellKernel_eq, hi]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]

/-- Ideal decoded multi-pair Bell branch, retaining every reference coordinate. -/
noncomputable def logicalBellPairs {Ref : Type*} (n : ℕ)
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (reports : Fin n → BellLabel) (r : Ref) : ℂ :=
  ∑ labels : Fin n → BellLabel,
    (∏ i, logicalBellKernel (reports i) (labels i)) * ψ labels r

/-- The exact amplitude on a retained raw and decoded table of Bell outcomes. -/
theorem parallelEncryptedBell_branch {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v)
    (b : Fin n → BellLabel) (h : decodeBellPairs v n π p q raw = some b) (r : Ref) :
    measureRawPairs v n (encodeBellPairs v n π p q ψ) raw r =
      (∏ i, bellScale v (p i) (q i) (raw i)) * logicalBellPairs n ψ b r := by
  have hi := (decodeBellPairs_eq_some v n π p q raw b).1 h
  simp only [cvqcPrivate9_measureRawPairs_encodeBellPairs, cvqcPrivate9_rawBellKernel_eq, hi, logicalBellPairs,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

/-- Accepted physical reports for a fixed logical Bell label have total
squared scalar weight one, with every original pad held fixed. -/
theorem reportWeight_parallelBellScale (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (b : Fin n → BellLabel) :
    reportWeight (decodeBellPairs v n π p q)
        (fun raw : Fin n → BellRecord v => ∏ i, bellScale v (p i) (q i) (raw i)) b = 1 := by
  let D := decodeBellPairs v n π p q
  let S (raw : Fin n → BellRecord v) := ∏ i, bellScale v (p i) (q i) (raw i)
  change reportWeight D S b = 1
  rw [reportWeight_eq_sum_ite]
  have hi (raw : Fin n → BellRecord v) :
      (if D raw = some b then ‖S raw‖ ^ 2 else 0) =
        ∏ i, if decodeBell v π (p i) (q i) (raw i) = some (b i) then
          ‖bellScale v (p i) (q i) (raw i)‖ ^ 2 else 0 := by
    by_cases h : D raw = some b
    · have hb := (decodeBellPairs_eq_some v n π p q raw b).1 h
      simp only [h, hb, if_true, S, norm_prod, Finset.prod_pow]
    · have hn : ∃ i, decodeBell v π (p i) (q i) (raw i) ≠ some (b i) := by
        simpa only [D, decodeBellPairs_eq_some, not_forall] using h
      obtain ⟨i, hi⟩ := hn
      rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
  simp only [hi]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : BellRecord v) =>
    if decodeBell v π (p i) (q i) a = some (b i) then
      ‖bellScale v (p i) (q i) a‖ ^ 2 else 0)]
  have hOne (i : Fin n) :
      (∑ a : BellRecord v, if decodeBell v π (p i) (q i) a = some (b i) then
        ‖bellScale v (p i) (q i) a‖ ^ 2 else 0) = 1 := by
    rw [← reportWeight_eq_sum_ite (decodeBell v π (p i) (q i)) (bellScale v (p i) (q i)) (b i)]
    exact reportWeight_bellScale v π (p i) (q i) (b i)
  simp only [hOne, Finset.prod_const_one]

/-- Exact retained density for parallel physical consumption of arbitrarily many entangled
encrypted pairs, including each upper and lower track of a garden-hose layer. -/
theorem reportDensity_parallelEncryptedBell {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (b : Fin n → BellLabel) (r s : Ref) :
    reportDensity (decodeBellPairs v n π p q)
      (measureRawPairs v n (encodeBellPairs v n π p q ψ)) b r s =
      logicalBellPairs n ψ b r * star (logicalBellPairs n ψ b s) := by
  let D := decodeBellPairs v n π p q
  let A := measureRawPairs v n (encodeBellPairs v n π p q ψ)
  let S (raw : Fin n → BellRecord v) := ∏ i, bellScale v (p i) (q i) (raw i)
  have hw : reportWeight D S b = 1 := reportWeight_parallelBellScale v n π p q b
  exact reportDensity_of_scalars D A S (logicalBellPairs n ψ) b
    (fun raw h t => parallelEncryptedBell_branch v n π p q ψ raw b h t) hw r s

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedGardenHoseLayer


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Identify the two bundles with the chosen physical arrangement of their wire positions. -/
def trackWordEquiv {n m : ℕ} (e : Fin n ≃ Bool × Fin m) :
    Tracks (Fin m) ≃ BinaryWord (Fin n) where
  toFun w i := if (e i).1 then w.2 (e i).2 else w.1 (e i).2
  invFun w := (fun i => w (e.symm (false, i)), fun i => w (e.symm (true, i)))
  left_inv w := by
    apply Prod.ext <;> funext i <;> simp
  right_inv w := by
    funext i
    have h := e.symm_apply_apply i
    rcases he : e i with ⟨b, j⟩
    rw [he] at h
    cases b <;> simp [he, h]

/-- Label the two tracks with Boolean wire indices for the multi-pair Bell operation. -/
def trackBitsEquiv {n m : ℕ} (e : Fin n ≃ Bool × Fin m) : Tracks (Fin m) ≃ (Fin n → Bool) :=
  (trackWordEquiv e).trans (bitsEquiv n)

private theorem cvqcPrivate10_trackWordEquiv_apply {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a : Tracks (Fin m)) (i : Fin n) :
    trackWordEquiv e a i = if (e i).1 then a.2 (e i).2 else a.1 (e i).2 := rfl

private theorem cvqcPrivate10_bits_add (a b : ZMod 2) : decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  decide +revert

private theorem cvqcPrivate10_trackBitsEquiv_add {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a b : Tracks (Fin m)) (i : Fin n) :
    trackBitsEquiv e (addTracks a b) i = xor (trackBitsEquiv e a i) (trackBitsEquiv e b i) := by
  unfold trackBitsEquiv
  simp only [Equiv.trans_apply, bitsEquiv_apply, bitsOfZMod, cvqcPrivate10_trackWordEquiv_apply]
  by_cases h : (e i).1 = true
  · simp only [if_pos h, addTracks, Pi.add_apply]
    exact cvqcPrivate10_bits_add (a.2 (e i).2) (b.2 (e i).2)
  · simp only [if_neg h, addTracks, Pi.add_apply]
    exact cvqcPrivate10_bits_add (a.1 (e i).2) (b.1 (e i).2)

private theorem cvqcPrivate10_sign_sum_eq_prod {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    sign (∑ i ∈ s, a i) = ∏ i ∈ s, sign (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t h ht => simp [Finset.sum_insert, Finset.prod_insert, h, sign_add, ht]

private theorem cvqcPrivate10_trackWordEquiv_dot {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a b : Tracks (Fin m)) :
    (∑ i : Fin n, trackWordEquiv e a i * trackWordEquiv e b i) = trackDot a b := by
  simp only [cvqcPrivate10_trackWordEquiv_apply]
  rw [Equiv.sum_comp e (fun j => (if j.1 then a.2 j.2 else a.1 j.2) *
    (if j.1 then b.2 j.2 else b.1 j.2))]
  simp [Fintype.sum_prod_type, trackDot, dotProduct, add_comm]

private theorem cvqcPrivate10_track_hadamard_product {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (x a : Tracks (Fin m)) :
    (∏ i : Fin n, hadamard (trackBitsEquiv e x i) (trackBitsEquiv e a i)) =
      plusTrapScale (Fin m) ^ 2 * sign (trackDot x a) := by
  have hh (u v : ZMod 2) : hadamard (decide (u = 1)) (decide (v = 1)) =
      (↑(Real.sqrt 2) : ℂ)⁻¹ * sign (u * v) := by
    have h (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
    rcases h u with rfl | rfl <;> rcases h v with rfl | rfl <;>
      simp [hadamard]
  change (∏ i : Fin n, hadamard (decide (trackWordEquiv e x i = 1))
    (decide (trackWordEquiv e a i = 1))) = _
  simp only [hh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← cvqcPrivate10_sign_sum_eq_prod, cvqcPrivate10_trackWordEquiv_dot, plusTrapScale, ← pow_mul]
  have he := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at he
  rw [he, Nat.mul_comm]

private theorem cvqcPrivate10_logicalBellPairs_sum_controls {Ref : Type*} (n : ℕ)
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (b : Fin n → BellLabel) (r : Ref) :
    logicalBellPairs n ψ b r =
      ∑ a : Fin n → Bool, (∏ i, hadamard (b i).1 (a i)) *
        ψ (fun i => (a i, xor (a i) (b i).2)) r := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)
  unfold logicalBellPairs
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have h (g : Fin n → Bool) :
      (∏ i, logicalBellKernel (b i) (a i, g i)) =
        if g = (fun i => xor (a i) (b i).2) then ∏ i, hadamard (b i).1 (a i) else 0 := by
    by_cases he : g = (fun i => xor (a i) (b i).2)
    · subst g
      simp [logicalBellKernel]
    · rw [if_neg he]
      have hn : ∃ i, g i ≠ xor (a i) (b i).2 := by
        simpa only [funext_iff, not_forall] using he
      obtain ⟨i, hi⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  change (∑ g : Fin n → Bool, (∏ i, logicalBellKernel (b i) (a i, g i)) *
    ψ (fun i => (a i, g i)) r) = _
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The logical joint input to the Bell measurements has the paper's independent
routed EPR resource on the first and second endpoints. Its second endpoints survive
as part of the reference. -/
noncomputable def layerInputs {Ref : Type*} {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (R : Matrix (Tracks (Fin m)) (Tracks (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (labels : Fin n → BellLabel)
    (or : Tracks (Fin m) × Ref) : ℂ :=
  ψ ((trackBitsEquiv e).symm (fun i => (labels i).1)) or.2 *
    R or.1 ((trackBitsEquiv e).symm (fun i => (labels i).2))

/-- Convert the reported X and Z bits into the two track labels of the gadget circuit. -/
def layerReports {n m : ℕ} (e : Fin n ≃ Bool × Fin m) (b : Fin n → BellLabel) :
    BellReports (Fin m) :=
  ((trackBitsEquiv e).symm (fun i => (b i).1), (trackBitsEquiv e).symm (fun i => (b i).2))

/-- The abstract ideal branch from the checked physical Bell instrument is exactly the
garden-hose layer's bundled resource contraction. -/
theorem logicalBellPairs_layerInputs {Ref : Type*} {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (R : Matrix (Tracks (Fin m)) (Tracks (Fin m)) ℂ) (ψ : Tracks (Fin m) → Ref → ℂ)
    (b : Fin n → BellLabel) (out : Tracks (Fin m)) (r : Ref) :
    logicalBellPairs n (layerInputs e R ψ) b (out, r) =
      measureLayer R (layerReports e b) ψ out r := by
  rw [cvqcPrivate10_logicalBellPairs_sum_controls, ← Equiv.sum_comp (trackBitsEquiv e)]
  unfold measureLayer layerInputs
  simp only [Finset.mul_sum, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro a _
  let reports := layerReports e b
  have hx (i : Fin n) : (b i).1 = trackBitsEquiv e reports.1 i := by
    exact (congrFun ((trackBitsEquiv e).apply_symm_apply (fun j => (b j).1)) i).symm
  have hz (i : Fin n) : (b i).2 = trackBitsEquiv e reports.2 i := by
    exact (congrFun ((trackBitsEquiv e).apply_symm_apply (fun j => (b j).2)) i).symm
  have hmain : (trackBitsEquiv e).symm (fun i => xor (trackBitsEquiv e a i) (b i).2) =
      addTracks a reports.2 := by
    apply (trackBitsEquiv e).injective
    rw [Equiv.apply_symm_apply]
    funext i
    rw [hz, cvqcPrivate10_trackBitsEquiv_add]
  simp_rw [hx, cvqcPrivate10_track_hadamard_product, hmain]
  ring

/-- One complete routed layer, with literal encrypted Bell measurements and exact logical
gadget output after retaining decoded labels and discarding the individual physical strings. -/
theorem reportDensity_encryptedGardenHoseLayer {Ref : Type*} {n m v : ℕ}
    (e : Fin n ≃ Bool × Fin m) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (b : Fin n → BellLabel)
    (out out' : Tracks (Fin m)) (r s : Ref) :
    reportDensity (decodeBellPairs v n π p q)
      (measureRawPairs v n (encodeBellPairs v n π p q (layerInputs e (resourceLayer c E) ψ)))
      b (out, r) (out', s) =
      let φ := measureLayer (resourceLayer c E) (layerReports e b) ψ
      φ out r * star (φ out' s) := by
  rw [reportDensity_parallelEncryptedBell, logicalBellPairs_layerInputs, logicalBellPairs_layerInputs]

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedGardenHose


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Partition the independent Bell reports between the input and output layers. -/
def splitLayerLabels {N n : ℕ} (e : Fin N ≃ Fin n ⊕ Fin n) :
    (Fin N → BellLabel) ≃ (Fin n → BellLabel) × (Fin n → BellLabel) :=
  (Equiv.arrowCongr e (Equiv.refl BellLabel)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) BellLabel)

private theorem cvqcPrivate11_splitLayerLabels_left {N n : ℕ} (e : Fin N ≃ Fin n ⊕ Fin n)
    (b : Fin N → BellLabel) (i : Fin n) :
    (splitLayerLabels e b).1 i = b (e.symm (.inl i)) := rfl

private theorem cvqcPrivate11_splitLayerLabels_right {N n : ℕ} (e : Fin N ≃ Fin n ⊕ Fin n)
    (b : Fin N → BellLabel) (i : Fin n) :
    (splitLayerLabels e b).2 i = b (e.symm (.inr i)) := rfl

private theorem cvqcPrivate11_logicalBellPairs_split {Ref : Type*} {N n : ℕ} (e : Fin N ≃ Fin n ⊕ Fin n)
    (ψ : (Fin N → BellLabel) → Ref → ℂ) (b : Fin N → BellLabel) (r : Ref) :
    logicalBellPairs N ψ b r =
      logicalBellPairs n (fun o t => logicalBellPairs n
        (fun i s => ψ ((splitLayerLabels e).symm (i, o)) s) (splitLayerLabels e b).1 t)
        (splitLayerLabels e b).2 r := by
  unfold logicalBellPairs
  rw [← Equiv.sum_comp (splitLayerLabels e).symm]
  simp only [Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro i _
  let l := (splitLayerLabels e).symm (i, o)
  have hl : splitLayerLabels e l = (i, o) := (splitLayerLabels e).apply_symm_apply (i, o)
  have hprod : (∏ j, logicalBellKernel (b j) (l j)) =
      (∏ j, logicalBellKernel ((splitLayerLabels e b).1 j) (i j)) *
        (∏ j, logicalBellKernel ((splitLayerLabels e b).2 j) (o j)) := by
    rw [← Equiv.prod_comp e.symm (fun j => logicalBellKernel (b j) (l j)),
      Fintype.prod_sum_type]
    simp only [← cvqcPrivate11_splitLayerLabels_left e b, ← cvqcPrivate11_splitLayerLabels_left e l,
      ← cvqcPrivate11_splitLayerLabels_right e b, ← cvqcPrivate11_splitLayerLabels_right e l, hl]
  change (∏ j, logicalBellKernel (b j) (l j)) * ψ l r =
    (∏ j, logicalBellKernel ((splitLayerLabels e b).2 j) (o j)) *
      ((∏ j, logicalBellKernel ((splitLayerLabels e b).1 j) (i j)) * ψ l r)
  rw [hprod]
  ring

/-- Identify the input controls from the ordered logical amplitudes. -/
def controls {n m : ℕ} (e : Fin n ≃ Bool × Fin m) (b : Fin n → BellLabel) : Tracks (Fin m) :=
  (trackBitsEquiv e).symm (fun i => (b i).1)

/-- Identify the first EPR endpoints from the ordered logical amplitudes. -/
def endpoints {n m : ℕ} (e : Fin n ≃ Bool × Fin m) (b : Fin n → BellLabel) : Tracks (Fin m) :=
  (trackBitsEquiv e).symm (fun i => (b i).2)

/-- The joint logical input and selected garden-hose resource. The first-layer output
halves are the data controls for the second-layer Bell measurements. -/
noncomputable def gadgetInputs {Ref : Type*} {N n m : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tracks : Fin n ≃ Bool × Fin m)
    (c : Bool) (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (labels : Fin N → BellLabel)
    (r : Tracks (Fin m) × Ref) : ℂ :=
  let i := (splitLayerLabels split labels).1
  let o := (splitLayerLabels split labels).2
  layerInputs tracks (resourceLayer c E) ψ i (controls tracks o, r.2) *
    resourceLayer c 1 r.1 (endpoints tracks o)

/-- Consume both EPR layers of the selected logical gadget. -/
theorem logicalBellPairs_gadgetInputs {Ref : Type*} {N n m : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tracks : Fin n ≃ Bool × Fin m)
    (c : Bool) (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (b : Fin N → BellLabel)
    (out : Tracks (Fin m)) (r : Ref) :
    logicalBellPairs N (gadgetInputs split tracks c E ψ) b (out, r) =
      measureGadget c E (layerReports tracks (splitLayerLabels split b).1)
        (layerReports tracks (splitLayerLabels split b).2) ψ out r := by
  rw [cvqcPrivate11_logicalBellPairs_split split]
  have h (l : Fin n → BellLabel) (r : Tracks (Fin m) × Ref) :
      logicalBellPairs n (fun i s => gadgetInputs split tracks c E ψ
        ((splitLayerLabels split).symm (i, l)) s) (splitLayerLabels split b).1 r =
      layerInputs tracks (resourceLayer c 1)
        (measureLayer (resourceLayer c E) (layerReports tracks (splitLayerLabels split b).1) ψ)
        l r := by
    unfold gadgetInputs
    simp only [Equiv.apply_symm_apply]
    have hh : logicalBellPairs n
        (fun i s => layerInputs tracks (resourceLayer c E) ψ i (controls tracks l, s.2) *
          resourceLayer c 1 s.1 (endpoints tracks l)) (splitLayerLabels split b).1 r =
        logicalBellPairs n (layerInputs tracks (resourceLayer c E) ψ)
          (splitLayerLabels split b).1 (controls tracks l, r.2) *
          resourceLayer c 1 r.1 (endpoints tracks l) := by
      simp only [logicalBellPairs, Finset.sum_mul, mul_assoc]
    rw [hh, logicalBellPairs_layerInputs]
    rfl
  have he : (fun l (r : Tracks (Fin m) × Ref) =>
      logicalBellPairs n (fun i s => gadgetInputs split tracks c E ψ
        ((splitLayerLabels split).symm (i, l)) s) (splitLayerLabels split b).1 r) =
      layerInputs tracks (resourceLayer c 1)
        (measureLayer (resourceLayer c E) (layerReports tracks (splitLayerLabels split b).1) ψ) := by
    funext l r
    exact h l r
  rw [he, logicalBellPairs_layerInputs]
  rfl

/-- Tensor-product encoding of the output endpoint blocks, in terms of their independent
single-block basis encoders. -/
noncomputable def outputKernel {n m : ℕ} (tracks : Fin n ≃ Bool × Fin m)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (z : Tracks (Fin m)) (raw : Fin n → Report v) : ℂ :=
  ∏ j, encrypt π (k j) (encodeWithTraps v (fun b (_ : Unit) =>
    if b = trackBitsEquiv tracks z j then 1 else 0)) (raw j) ()

/-- Apply the physical output encoder to a two-track amplitude. -/
noncomputable def encodeTracks {Ref : Type*} {n m : ℕ} (tracks : Fin n ≃ Bool × Fin m)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (ψ : Tracks (Fin m) → Ref → ℂ) (raw : Fin n → Report v) (r : Ref) : ℂ :=
  ∑ z : Tracks (Fin m), outputKernel tracks v π k z raw * ψ z r

theorem logicalBellPairs_encodeTracks {Ref : Type*} {N n m v : ℕ}
    (tracks : Fin n ≃ Bool × Fin m) (π : Equiv.Perm (Positions v))
    (k : Fin n → Pad (Positions v)) (ψ : (Fin N → BellLabel) → Tracks (Fin m) → Ref → ℂ)
    (b : Fin N → BellLabel) (raw : Fin n → Report v) (r : Ref) :
    logicalBellPairs N (fun u (rr : (Fin n → Report v) × Ref) =>
      encodeTracks tracks v π k (ψ u) rr.1 rr.2) b (raw, r) =
      encodeTracks tracks v π k (fun z t => logicalBellPairs N (fun u s => ψ u z s) b t) raw r := by
  simp only [logicalBellPairs, encodeTracks, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Honest encrypted consumption of the entire selected garden-hose gadget. All physical
Bell checks are grouped by decoded reports, and the surviving output is exactly the
encrypted output of the two-layer logical gadget under its original physical endpoint keys. -/
theorem reportDensity_encryptedGardenHose {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tracks : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (p q : Fin N → Pad (Positions v))
    (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (b : Fin N → BellLabel)
    (raw raw' : Fin n → Report v) (r s : Ref) :
    reportDensity (decodeBellPairs v N π p q)
      (measureRawPairs v N (encodeBellPairs v N π p q (fun u (rr : (Fin n → Report v) × Ref) =>
        encodeTracks tracks v π k (fun z t => gadgetInputs split tracks c E ψ u (z, t)) rr.1 rr.2)))
      b (raw, r) (raw', s) =
      let φ := measureGadget c E (layerReports tracks (splitLayerLabels split b).1)
        (layerReports tracks (splitLayerLabels split b).2) ψ
      encodeTracks tracks v π k φ raw r * star (encodeTracks tracks v π k φ raw' s) := by
  rw [reportDensity_parallelEncryptedBell, logicalBellPairs_encodeTracks,
    logicalBellPairs_encodeTracks]
  have he : (fun z (t : Ref) => logicalBellPairs N
      (fun u s => gadgetInputs split tracks c E ψ u (z, s)) b t) =
      measureGadget c E (layerReports tracks (splitLayerLabels split b).1)
        (layerReports tracks (splitLayerLabels split b).2) ψ := by
    funext z t
    exact logicalBellPairs_gadgetInputs split tracks c E ψ b z t
  rw [he]

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedGardenHoseFrames


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

private def cvqcPrivate12_basisBit (b : Bool) : Bool → Unit → ℂ :=
  fun a _ => if a = b then 1 else 0

private def cvqcPrivate12_bitPhase (z b : Bool) : ℂ := if z && b then -1 else 1

private theorem cvqcPrivate12_logicalFrame_basisBit (x z b : Bool) :
    logicalFrame x z (cvqcPrivate12_basisBit b) = fun a t => cvqcPrivate12_bitPhase z b * cvqcPrivate12_basisBit (xor b x) a t := by
  funext a t
  cases x <;> cases z <;> cases b <;> cases a <;> simp [logicalFrame, cvqcPrivate12_basisBit, cvqcPrivate12_bitPhase]

private theorem cvqcPrivate12_encode_basisBit_scale (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (a : Report v) (c : ℂ) (b : Bool) :
    encrypt π k (encodeWithTraps v (fun a t => c * cvqcPrivate12_basisBit b a t)) a () =
      c * encrypt π k (encodeWithTraps v (cvqcPrivate12_basisBit b)) a () := by
  unfold encrypt encodeWithTraps
  by_cases ht : zeroTraps (rawZIndex π k a)
  · simp only [if_pos ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [ht]

private theorem cvqcPrivate12_shiftBasisEnc (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (x z b : Bool) (a : Report v) :
    cvqcPrivate12_bitPhase z b * encrypt π k (encodeWithTraps v (cvqcPrivate12_basisBit (xor b x))) a () =
      sign (k.z ⬝ᵥ logicalPhysicalMask π x) *
        encrypt π (absorbLogicalFrame π k x z) (encodeWithTraps v (cvqcPrivate12_basisBit b)) a () := by
  have h := encrypt_encodeWithTraps_frame v π k x z (cvqcPrivate12_basisBit b) a ()
  rw [cvqcPrivate12_logicalFrame_basisBit, cvqcPrivate12_encode_basisBit_scale] at h
  exact h

private theorem cvqcPrivate12_trackBits_add {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a b : Tracks (Fin m)) (i : Fin n) :
    trackBitsEquiv e (addTracks a b) i = xor (trackBitsEquiv e a i) (trackBitsEquiv e b i) := by
  have h (u v : ZMod 2) : decide (u + v = 1) = xor (decide (u = 1)) (decide (v = 1)) := by
    decide +revert
  unfold trackBitsEquiv
  simp only [Equiv.trans_apply, bitsEquiv_apply, bitsOfZMod, trackWordEquiv, Equiv.coe_fn_mk]
  by_cases hi : (e i).1 = true
  · simp only [if_pos hi, addTracks, Pi.add_apply]
    exact h (a.2 (e i).2) (b.2 (e i).2)
  · simp only [if_neg hi, addTracks, Pi.add_apply]
    exact h (a.1 (e i).2) (b.1 (e i).2)

private theorem cvqcPrivate12_trackPhase_eq_product {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a b : Tracks (Fin m)) :
    sign (trackDot a b) = ∏ i, cvqcPrivate12_bitPhase (trackBitsEquiv e a i) (trackBitsEquiv e b i) := by
  let f (j : Bool × Fin m) := (if j.1 then a.2 j.2 else a.1 j.2) *
    (if j.1 then b.2 j.2 else b.1 j.2)
  have hd : (∑ i : Fin n, f (e i)) = trackDot a b := by
    rw [Equiv.sum_comp e f]
    simp [f, Fintype.sum_prod_type, trackDot, dotProduct, add_comm]
  rw [← hd]
  have hsum (s : Finset (Fin n)) : sign (∑ i ∈ s, f (e i)) = ∏ i ∈ s, sign (f (e i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t h ht => simp [Finset.sum_insert, Finset.prod_insert, h, sign_add, ht]
  rw [hsum]
  apply Finset.prod_congr rfl
  intro i _
  let x := if (e i).1 then a.2 (e i).2 else a.1 (e i).2
  let y := if (e i).1 then b.2 (e i).2 else b.1 (e i).2
  change sign (x * y) = cvqcPrivate12_bitPhase (decide (x = 1)) (decide (y = 1))
  have h (u : ZMod 2) : u = 0 ∨ u = 1 := by decide +revert
  rcases h x with hx | hx <;> rcases h y with hy | hy <;> simp [hx, hy, cvqcPrivate12_bitPhase]

/-- Apply each decoded output frame to the corresponding physical Pauli key. -/
def updateOutputKeys {n m : ℕ} {v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (reports : BellReports (Fin m)) : Fin n → Pad (Positions v) :=
  fun i => absorbLogicalFrame π (k i) (trackBitsEquiv tr reports.2 i) (trackBitsEquiv tr reports.1 i)

/-- Global phase of multiplying each decoded output frame into its ciphertext key. -/
noncomputable def outputKeyPhase {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (x : Tracks (Fin m)) : ℂ :=
  ∏ i, sign ((k i).z ⬝ᵥ logicalPhysicalMask π (trackBitsEquiv tr x i))

private theorem cvqcPrivate12_outputKernel_frame {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (reports : BellReports (Fin m)) (a : Tracks (Fin m)) (raw : Fin n → Report v) :
    sign (trackDot reports.1 a) * outputKernel tr v π k (addTracks a reports.2) raw =
      outputKeyPhase tr π k reports.2 *
        outputKernel tr v π (updateOutputKeys tr π k reports) a raw := by
  rw [cvqcPrivate12_trackPhase_eq_product tr]
  unfold outputKernel outputKeyPhase updateOutputKeys
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [cvqcPrivate12_trackBits_add]
  exact cvqcPrivate12_shiftBasisEnc v π (k i) (trackBitsEquiv tr reports.2 i) (trackBitsEquiv tr reports.1 i)
    (trackBitsEquiv tr a i) (raw i)

/-- Physical endpoint keys absorb an arbitrary decoded bundle frame. This holds for
jointly encoded and entangled tracks as well as independent input and ancillary tracks. -/
theorem encodeTracks_teleportFrame {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (reports : BellReports (Fin m)) (ψ : Tracks (Fin m) → Ref → ℂ)
    (raw : Fin n → Report v) (r : Ref) :
    encodeTracks tr v π k (teleportFrame reports ψ) raw r =
      outputKeyPhase tr π k reports.2 *
        encodeTracks tr v π (updateOutputKeys tr π k reports) ψ raw r := by
  have hi : Function.Involutive (fun a : Tracks (Fin m) => addTracks a reports.2) := by
    intro a
    have h (u s : ZMod 2) : u + s + s = u := by decide +revert
    exact Prod.ext (funext fun i => h (a.1 i) (reports.2.1 i)) (funext fun i => h (a.2 i) (reports.2.2 i))
  let e := hi.toPerm
  unfold encodeTracks
  rw [← Equiv.sum_comp e]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change outputKernel tr v π k (addTracks a reports.2) raw *
      (sign (trackDot reports.1 (addTracks (addTracks a reports.2) reports.2)) *
        ψ (addTracks (addTracks a reports.2) reports.2) r) = _
  have he : addTracks (addTracks a reports.2) reports.2 = a := hi a
  rw [he, mul_left_comm, ← mul_assoc, cvqcPrivate12_outputKernel_frame]
  ring

/-- The two-key global phase has unit modulus, so the retained density matrix is exact. -/
theorem outputKeyPhase_unit {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (x : Tracks (Fin m)) :
    outputKeyPhase tr π k x * star (outputKeyPhase tr π k x) = 1 := by
  unfold outputKeyPhase
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  unfold sign
  split <;> simp

/-- The verifier's output report frames, following both tracks through the selected gadget. -/
def gadgetOutputFrames {ι : Type*}
    (f : BinaryWord ι × BinaryWord ι → BinaryWord ι × BinaryWord ι)
    (c : Bool) (i o : BellReports ι) : BellReports ι :=
  let up := if c then addFrame (lowerReports o) (f (upperReports i))
    else addFrame (upperReports o) (upperReports i)
  let down := if c then addFrame (upperReports o) (lowerReports i)
    else addFrame (lowerReports o) (f (lowerReports i))
  ((up.1, down.1), (up.2, down.2))

/-- Logical action on the two tracks, after putting both output frames into their keys. -/
noncomputable def idealControlledGadget {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ)
    (ψ χ : BinaryWord ι → Ref → ℂ) : Tracks ι → Ref → ℂ :=
  if c then tensorTracks (trackGate E ψ) χ else tensorTracks ψ (trackGate E χ)

noncomputable def gadgetFramePhase {ι : Type*} [Fintype ι]
    (f : BinaryWord ι × BinaryWord ι → BinaryWord ι × BinaryWord ι)
    (θ : BinaryWord ι × BinaryWord ι → ℂ)
    (c : Bool) (i o : BellReports ι) : ℂ :=
  if c then θ (upperReports i) *
    frameMergePhase (lowerReports o) (f (upperReports i)) *
    frameMergePhase (upperReports o) (lowerReports i)
  else θ (lowerReports i) *
    frameMergePhase (upperReports o) (upperReports i) *
    frameMergePhase (lowerReports o) (f (lowerReports i))

private theorem cvqcPrivate12_teleportFrame_tensorTracks {ι Ref : Type*} [Fintype ι]
    (p : BellReports ι) (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    teleportFrame p (tensorTracks ψ χ) out r =
      tensorTracks (frame (upperReports p) ψ) (frame (lowerReports p) χ) out r := by
  simp only [teleportFrame, tensorTracks, frame, upperReports, lowerReports, trackDot, addTracks, sign_add]
  ring

private theorem cvqcPrivate12_frame_scale {ι Ref : Type*} [Fintype ι]
    (p : BinaryWord ι × BinaryWord ι) (s : ℂ)
    (ψ : BinaryWord ι → Ref → ℂ) (out : BinaryWord ι) (r : Ref) :
    frame p (fun a t => s * ψ a t) out r = s * frame p ψ out r := by
  unfold frame
  ring

/-- Compute both output pads for a gate whose exact Pauli covariance is known. Hadamard
and CNOT discharge this premise by `bundleH_frame` and `bundleCNOT_frame`. -/
theorem measureGadget_outputFrames {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ)
    (f : BinaryWord ι × BinaryWord ι → BinaryWord ι × BinaryWord ι)
    (θ : BinaryWord ι × BinaryWord ι → ℂ)
    (hc : ∀ (p : BinaryWord ι × BinaryWord ι) (φ : BinaryWord ι → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (i o : BellReports ι) (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget c E i o (tensorTracks ψ χ) out r =
      (plusTrapScale ι ^ 8 * gadgetFramePhase f θ c i o) *
        teleportFrame (gadgetOutputFrames f c i o) (idealControlledGadget c E ψ χ) out r := by
  have hg (p : BinaryWord ι × BinaryWord ι) (φ : BinaryWord ι → Ref → ℂ) :
      trackGate E (frame p φ) = fun a t => θ p * frame (f p) (trackGate E φ) a t := by
    funext a t
    exact hc p φ a t
  cases c
  · rw [measureGadget_straight, hg]
    simp only [tensorTracks, cvqcPrivate12_frame_scale, frame_merge, gadgetFramePhase, Bool.false_eq_true,
      if_false, idealControlledGadget, cvqcPrivate12_teleportFrame_tensorTracks, gadgetOutputFrames,
      upperReports, lowerReports, addFrame, frameMergePhase]
    ring
  · rw [measureGadget_crossed, hg]
    simp only [tensorTracks, cvqcPrivate12_frame_scale, frame_merge, gadgetFramePhase, if_true,
      idealControlledGadget, cvqcPrivate12_teleportFrame_tensorTracks, gadgetOutputFrames, upperReports,
      lowerReports, addFrame, frameMergePhase]
    ring

private theorem cvqcPrivate12_sign_unit (z : ZMod 2) : sign z * star (sign z) = 1 := by
  unfold sign
  split <;> simp

theorem gadgetFramePhase_unit {ι : Type*} [Fintype ι]
    (f : BinaryWord ι × BinaryWord ι → BinaryWord ι × BinaryWord ι)
    (θ : BinaryWord ι × BinaryWord ι → ℂ)
    (hθ : ∀ p, θ p * star (θ p) = 1) (c : Bool) (i o : BellReports ι) :
    gadgetFramePhase f θ c i o * star (gadgetFramePhase f θ c i o) = 1 := by
  have hmul (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1) :
      (a * b) * star (a * b) = 1 := by
    rw [star_mul]
    calc
      _ = (a * star a) * (b * star b) := by ring
      _ = 1 := by rw [ha, hb, one_mul]
  cases c <;> unfold gadgetFramePhase <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    apply hmul (ha := hmul (ha := hθ _) (hb := cvqcPrivate12_sign_unit _)) (hb := cvqcPrivate12_sign_unit _)

theorem encodeTracks_scale {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (a : ℂ) (ψ : Tracks (Fin m) → Ref → ℂ) (raw : Fin n → Report v) (r : Ref) :
    encodeTracks tr v π k (fun z t => a * ψ z t) raw r = a * encodeTracks tr v π k ψ raw r := by
  simp only [encodeTracks, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- End-to-end decoded instrument for honest encrypted controlled-gate consumption.
The public selector chooses the ordered gadget with routing bit `c`. Both output tracks
remain encrypted under the explicit updated keys. The branch scalar is the Born weight
of its decoded Bell records, before the lower track and its keys are discarded. -/
theorem reportDensity_encryptedControlledGadget {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (p q : Fin N → Pad (Positions v))
    (k : Fin n → Pad (Positions v)) (c γ : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (hθ : ∀ p, θ p * star (θ p) = 1)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (b : Fin N → BellLabel)
    (raw raw' : Fin n → Report v) (r s : Ref) :
    reportDensity (decodeBellPairs v N π p q)
      (measureRawPairs v N (encodeBellPairs v N π p q (fun u (rr : (Fin n → Report v) × Ref) =>
        encodeTracks tr v π k (fun z t =>
          gadgetInputs split tr (xor (xor c γ) γ) E (tensorTracks ψ χ) u (z, t)) rr.1 rr.2)))
      b (raw, r) (raw', s) =
      let i := layerReports tr (splitLayerLabels split b).1
      let o := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i o)
      let φ := idealControlledGadget c E ψ χ
      let σ := plusTrapScale (Fin m) ^ 8
      (σ * star σ) * (encodeTracks tr v π k' φ raw r * star (encodeTracks tr v π k' φ raw' s)) := by
  rw [maskedRoute, reportDensity_encryptedGardenHose]
  dsimp only
  let i := layerReports tr (splitLayerLabels split b).1
  let o := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames f c i o
  let β := gadgetFramePhase f θ c i o
  let σ := plusTrapScale (Fin m) ^ 8
  let φ := idealControlledGadget c E ψ χ
  have hG : measureGadget c E i o (tensorTracks ψ χ) =
      fun z t => (σ * β) * teleportFrame α φ z t := by
    funext z t
    exact measureGadget_outputFrames c E f θ hc i o ψ χ z t
  change encodeTracks tr v π k (measureGadget c E i o (tensorTracks ψ χ)) raw r *
    star (encodeTracks tr v π k (measureGadget c E i o (tensorTracks ψ χ)) raw' s) = _
  rw [hG, encodeTracks_scale, encodeTracks_scale, encodeTracks_teleportFrame, encodeTracks_teleportFrame]
  let g := outputKeyPhase tr π k α.2
  let U := encodeTracks tr v π (updateOutputKeys tr π k α) φ raw r
  let V := encodeTracks tr v π (updateOutputKeys tr π k α) φ raw' s
  change (σ * β * (g * U)) * star (σ * β * (g * V)) = (σ * star σ) * (U * star V)
  have hβ : β * star β = 1 := gadgetFramePhase_unit f θ hθ c i o
  have hg : g * star g = 1 := outputKeyPhase_unit tr π k α.2
  calc
    _ = (β * star β) * (g * star g) * ((σ * star σ) * (U * star V)) := by
      simp only [star_mul]
      ring
    _ = _ := by rw [hβ, hg, one_mul, one_mul]

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedGardenHoseTrace


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Assemble the upper/lower ciphertext coordinates for the fixed wire arrangement. -/
def joinCipherTracks {n m : ℕ} {A : Type*} (tr : Fin n ≃ Bool × Fin m)
    (up down : Fin m → A) (i : Fin n) : A :=
  if (tr i).1 then down (tr i).2 else up (tr i).2

/-- Keys of a single output track in its original wire order. -/
def trackKeys {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (k : Fin n → Pad (Positions v)) (side : Bool) (i : Fin m) : Pad (Positions v) :=
  k (tr.symm (side, i))

private noncomputable def cvqcPrivate13_leafEncoder (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (b : Bool) (a : Report v) : ℂ :=
  encrypt π k (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0)) a ()

private noncomputable def cvqcPrivate13_singleTrackKernel {m : ℕ} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Fin m → Pad (Positions v)) (z : BinaryWord (Fin m)) (a : Fin m → Report v) : ℂ :=
  ∏ i, cvqcPrivate13_leafEncoder v π (k i) (bitsOfZMod z i) (a i)

/-- Encode the surviving data or ancillary bundle under its independently specified keys. -/
noncomputable def encodeSingleTrack {Ref : Type*} {m : ℕ} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Fin m → Pad (Positions v)) (ψ : BinaryWord (Fin m) → Ref → ℂ)
    (a : Fin m → Report v) (r : Ref) : ℂ :=
  ∑ z, cvqcPrivate13_singleTrackKernel v π k z a * ψ z r

private theorem cvqcPrivate13_outputKernel_joinCipherTracks {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (z : Tracks (Fin m)) (up down : Fin m → Report v) :
    outputKernel tr v π k z (joinCipherTracks tr up down) =
      cvqcPrivate13_singleTrackKernel v π (trackKeys tr k false) z.1 up *
        cvqcPrivate13_singleTrackKernel v π (trackKeys tr k true) z.2 down := by
  unfold outputKernel
  rw [← Equiv.prod_comp tr.symm, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [trackBitsEquiv, Equiv.trans_apply, bitsEquiv_apply, trackWordEquiv, Equiv.coe_fn_mk,
    bitsOfZMod, joinCipherTracks, Equiv.apply_symm_apply, if_true, Bool.false_eq_true, if_false,
    cvqcPrivate13_singleTrackKernel, trackKeys, cvqcPrivate13_leafEncoder]
  exact mul_comm _ _

/-- Encoding commutes with a tensor product across the independent data and ancilla tracks. -/
theorem encodeTracks_tensor {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (up down : Fin m → Report v) (r : Ref) :
    encodeTracks tr v π k (tensorTracks ψ χ) (joinCipherTracks tr up down) r =
      encodeSingleTrack v π (trackKeys tr k false) ψ up r *
        encodeSingleTrack v π (trackKeys tr k true) χ down r := by
  simp only [encodeTracks, encodeSingleTrack, Fintype.sum_prod_type, cvqcPrivate13_outputKernel_joinCipherTracks,
    tensorTracks, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem cvqcPrivate13_leafEncoder_gram (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (b c : Bool) :
    (∑ a, cvqcPrivate13_leafEncoder v π k b a * star (cvqcPrivate13_leafEncoder v π k c a)) = if b = c then 1 else 0 := by
  by_cases h : b = c
  · subst c
    rw [if_pos rfl]
    have hn : (∑ a, ‖cvqcPrivate13_leafEncoder v π k b a‖ ^ 2) = 1 := by
      unfold cvqcPrivate13_leafEncoder
      rw [encrypt_preserves_weight, encodeWithTraps_preserves_weight]
      cases b <;> simp
    have hTerm (a : Report v) :
        cvqcPrivate13_leafEncoder v π k b a * star (cvqcPrivate13_leafEncoder v π k b a) = (↑(‖cvqcPrivate13_leafEncoder v π k b a‖ ^ 2) : ℂ) := by
      rw [Complex.sq_norm]
      change _ * (starRingEnd ℂ) _ = _
      exact Complex.mul_conj _
    rw [Finset.sum_congr rfl (fun a _ => hTerm a), ← Complex.ofReal_sum, hn, Complex.ofReal_one]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    unfold cvqcPrivate13_leafEncoder
    rw [decodeRawZ_branch, decodeRawZ_branch]
    cases d : decodeRawZ (strictDecZ (Steane.checks v)) π k a with
    | none => simp
    | some u =>
      by_cases hb : u = b
      · have hc : u ≠ c := hb ▸ h
        simp [hc]
      · simp [hb]

private theorem cvqcPrivate13_singleTrackKernel_gram {m v : ℕ} (π : Equiv.Perm (Positions v))
    (k : Fin m → Pad (Positions v)) (x y : BinaryWord (Fin m)) :
    (∑ a, cvqcPrivate13_singleTrackKernel v π k x a * star (cvqcPrivate13_singleTrackKernel v π k y a)) = if x = y then 1 else 0 := by
  unfold cvqcPrivate13_singleTrackKernel
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin m) (a : Report v) =>
    cvqcPrivate13_leafEncoder v π (k i) (bitsOfZMod x i) a * star (cvqcPrivate13_leafEncoder v π (k i) (bitsOfZMod y i) a))]
  simp only [cvqcPrivate13_leafEncoder_gram]
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h]
    have hd : ∃ i, bitsOfZMod x i ≠ bitsOfZMod y i := by
      by_contra! he
      exact h ((bitsEquiv m).injective (funext he))
    obtain ⟨i, hi⟩ := hd
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem cvqcPrivate13_kernel_weight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (K : B → A → ℂ) (w : B → ℂ)
    (hG : ∀ x y, (∑ a, K x a * star (K y a)) = if x = y then 1 else 0) :
    (∑ a, (∑ x, K x a * w x) * star (∑ y, K y a * w y)) = ∑ x, w x * star (w x) := by
  calc
    _ = ∑ a, ∑ x, ∑ y, K x a * w x * (star (w y) * star (K y a)) := by
      simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ a, K x a * w x * (star (w y) * star (K y a)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ x, ∑ y, ((∑ a, K x a * star (K y a)) * (w x * star (w y))) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [hG, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem encodeSingleTrack_weight {Ref : Type*} {m v : ℕ} (π : Equiv.Perm (Positions v))
    (k : Fin m → Pad (Positions v)) (ψ : BinaryWord (Fin m) → Ref → ℂ) (r : Ref) :
    (∑ a, encodeSingleTrack v π k ψ a r * star (encodeSingleTrack v π k ψ a r)) =
      ∑ z, ψ z r * star (ψ z r) :=
  cvqcPrivate13_kernel_weight (cvqcPrivate13_singleTrackKernel v π k) (fun a => ψ a r) (cvqcPrivate13_singleTrackKernel_gram π k)

/-- Physical partial trace of a normalized, independent ancillary track leaves exactly the
ciphertext density of the upper track under its retained key. -/
theorem traceEncodedLowerTrack {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (hχ : (∑ z, χ z * star (χ z)) = 1) (up up' : Fin m → Report v) (r s : Ref) :
    (∑ down : Fin m → Report v, encodeTracks tr v π k (tensorTracks ψ (fun z _ => χ z))
      (joinCipherTracks tr up down) r * star (encodeTracks tr v π k (tensorTracks ψ (fun z _ => χ z))
        (joinCipherTracks tr up' down) s)) =
      encodeSingleTrack v π (trackKeys tr k false) ψ up r *
        star (encodeSingleTrack v π (trackKeys tr k false) ψ up' s) := by
  let U := encodeSingleTrack v π (trackKeys tr k false) ψ up r
  let V := encodeSingleTrack v π (trackKeys tr k false) ψ up' s
  let C (a : Fin m → Report v) := encodeSingleTrack v π (trackKeys tr k true) (fun z (_ : Unit) => χ z) a ()
  simp only [encodeTracks_tensor]
  change (∑ down, (U * C down) * star (V * C down)) = U * star V
  calc
    _ = (U * star V) * ∑ down, C down * star (C down) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [star_mul]
      ring
    _ = _ := by
      have h : (∑ down, C down * star (C down)) = 1 := by
        dsimp only [C]
        rw [encodeSingleTrack_weight]
        exact hχ
      rw [h, mul_one]

/-- After the lower track is discarded, the conditional gate acts only on the
retained upper ciphertext. The lower input and its decorated image must be normalized. -/
theorem traceEncodedControlledLower {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (c : Bool) (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (hχ : (∑ z, χ z * star (χ z)) = 1)
    (hE : (∑ z, trackGate E (fun a (_ : Unit) => χ a) z () *
      star (trackGate E (fun a (_ : Unit) => χ a) z ())) = 1)
    (up up' : Fin m → Report v) (r s : Ref) :
    (∑ down : Fin m → Report v, encodeTracks tr v π k (idealControlledGadget c E ψ (fun z _ => χ z))
      (joinCipherTracks tr up down) r * star (encodeTracks tr v π k (idealControlledGadget c E ψ (fun z _ => χ z))
        (joinCipherTracks tr up' down) s)) =
      let φ := if c then trackGate E ψ else ψ
      encodeSingleTrack v π (trackKeys tr k false) φ up r *
        star (encodeSingleTrack v π (trackKeys tr k false) φ up' s) := by
  cases c
  · exact traceEncodedLowerTrack tr π k ψ (fun z => trackGate E (fun a (_ : Unit) => χ a) z ()) hE up up' r s
  · exact traceEncodedLowerTrack tr π k (trackGate E ψ) χ hχ up up' r s

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_EncryptedHadamard


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- Encoded output-endpoint amplitudes of the ideal H-decorated EPR state, with arbitrary
reference on the incoming data. The other two registers are encoded by the Bell operation. -/
noncomputable def hadamardMagicInput {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (ψ : Bool → Ref → ℂ) (ij : Bool × Bool) (u : Report v × Ref) : ℂ :=
  encrypt π k (encodeWithTraps v
    (fun o r => (↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o ij.2 * ψ ij.1 r)) u.1 u.2

theorem hadamardMagicInput_eq_pair {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (ψ : Bool → Ref → ℂ) (ij : Bool × Bool) (u : Report v × Ref) :
    hadamardMagicInput v π k ψ ij u = encrypt π k (encodeWithTraps v
      (fun o r => Distillation.hadamardPair ij.2 o * ψ ij.1 r)) u.1 u.2 := by
  unfold hadamardMagicInput
  have h (i o : Bool) :
      (↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o i = Distillation.hadamardPair i o := by
    have hhalf : ((↑(Real.sqrt 2) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    cases i <;> cases o <;>
      simp [hadamard, Distillation.hadamardPair, ← pow_two, hhalf]
  simp only [h]

theorem encrypt_encoded_scale {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (c : ℂ) (ψ : Bool → Ref → ℂ) (a : Report v) (r : Ref) :
    encrypt π k (encodeWithTraps v (fun b t => c * ψ b t)) a r =
      c * encrypt π k (encodeWithTraps v ψ) a r := by
  unfold encrypt encodeWithTraps
  by_cases ht : zeroTraps (rawZIndex π k a)
  · simp only [if_pos ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp [ht]

/-- Honest Hadamard consumption gives the framed encoding of H applied to the input.
For each of the four decoded Bell records, erasing the physical record yields one quarter
of the same ideal Hadamard output encrypted under that report's updated pad. -/
theorem reportDensity_encryptedHadamard {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (xz : Bool × Bool) (a b : Report v) (r s : Ref) :
    reportDensity (decodeBell v π p q)
      (encryptedBell v π p q (hadamardMagicInput v π k ψ)) xz (a, r) (b, s) =
      let k' := absorbLogicalFrame π k xz.1 xz.2
      let φ o t := ∑ d, hadamard o d * ψ d t
      (4 : ℂ)⁻¹ * (encrypt π k' (encodeWithTraps v φ) a r *
        star (encrypt π k' (encodeWithTraps v φ) b s)) := by
  let φ (o : Bool) (t : Ref) := ∑ d, hadamard o d * ψ d t
  let k' := absorbLogicalFrame π k xz.1 xz.2
  let e := (if xz.1 && xz.2 then (-1 : ℂ) else 1)
  let f := sign (k.z ⬝ᵥ logicalPhysicalMask π xz.1)
  have hBranch (o : Bool) (t : Ref) :
      (∑ d, hadamard xz.1 d * ((↑(Real.sqrt 2) : ℂ)⁻¹ * hadamard o (xor d xz.2) * ψ d t)) =
        ((2 : ℂ)⁻¹ * e) * logicalFrame xz.1 xz.2 φ o t :=
    logicalBell_hadamardResource ψ xz.1 xz.2 o t
  have h := reportDensity_encryptedBell_resource v π p q k hadamard ψ xz a b r s
  change reportDensity (decodeBell v π p q)
      (encryptedBell v π p q (hadamardMagicInput v π k ψ)) xz (a, r) (b, s) = _ at h
  rw [h]
  dsimp only
  simp only [hBranch, encrypt_encoded_scale, encrypt_encodeWithTraps_frame]
  have he : e = 1 ∨ e = -1 := by
    by_cases h : xz.1 && xz.2 <;> simp [e, h]
  have hf : f = 1 ∨ f = -1 := by
    by_cases h : k.z ⬝ᵥ logicalPhysicalMask π xz.1 = 0 <;> simp [f, sign, h]
  change (2 : ℂ)⁻¹ * e * (f * encrypt π k' (encodeWithTraps v φ) a r) *
      star ((2 : ℂ)⁻¹ * e * (f * encrypt π k' (encodeWithTraps v φ) b s)) = _
  rcases he with he | he <;> rcases hf with hf | hf <;>
    simp only [he, hf, star_mul, star_inv₀, star_ofNat, star_one, star_neg] <;> ring

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_QFHEEvaluationWidth


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix ComplexOrder

private theorem cvqcPrivate15_expR_identity {n r : ℕ} (φ : JVec n r) :
    expR φ 1 = ∑ x : Qubits n, ∑ u : Qubits r, ‖φ (x, u)‖ ^ 2 := by
  unfold expR
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single u]
  · have hu : (1 : Matrix (Qubits r) (Qubits r) ℂ) u u = 1 := Matrix.one_apply_eq u
    rw [hu, mul_one, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  · intro v _ hv
    simp [Matrix.one_apply_ne hv.symm]
  · simp

private theorem cvqcPrivate15_traced_branch_sum {n : ℕ} (circ : Layered n) (w : List (Fin n)) (ψ : QState n) :
    (∑ a : Qubits w.length, expR (jproject w a (liftRun (r := 0) circ (fun p => ψ p.1))) 1) = bornWeight ψ := by
  have hSum (f : ℝ) : (∑ _ : Qubits 0, f) = f := by simp
  calc
    _ = ∑ a : Qubits w.length, bornWeight (project w a (runLayered circ ψ)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [cvqcPrivate15_expR_identity]
      exact Finset.sum_congr rfl fun x _ => hSum (‖project w a (runLayered circ ψ) x‖ ^ 2)
    _ = bornWeight (runLayered circ ψ) := bornWeight_sum_project _ _
    _ = _ := runLayered_preserves_born_weight _ _

private def cvqcPrivate15_zeroAux (k : ℕ) : Qubits k × Qubits 0 → ℂ := fun p => zeroState k p.1

private theorem cvqcPrivate15_zeroAux_norm (k : ℕ) : (∑ p, ‖cvqcPrivate15_zeroAux k p‖ ^ 2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [cvqcPrivate15_zeroAux, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    pow_zero, one_nsmul]
  exact bornWeight_zeroState _

private theorem cvqcPrivate15_initIdeal_zeroAux (C : COCircuit) (h : C.Valid) (x : Str) :
    initIdeal C x (cvqcPrivate15_zeroAux C.k) = fun p => basisAmplitudes (xmask C.inW x) p.1 := by
  classical
  funext p
  let w := p.1
  let aux : Qubits C.k := fun j => w ⟨j.val, lt_of_lt_of_le j.isLt h.1⟩
  let supplied := (∀ j : Fin C.inW.length, w (C.inW.get j) = x.getD j.val false)
  let blank := (∀ i : Fin C.N, C.k ≤ i.val → i ∉ C.inW → w i = false)
  have hEq : w = xmask C.inW x ↔ (supplied ∧ blank) ∧ aux = (fun _ => false) := by
    constructor
    · intro he
      refine ⟨⟨fun j => (congrFun he _).trans (loadMask_at _ h.2.1 _ _), ?_⟩, ?_⟩
      · intro i hi hn
        exact (congrFun he i).trans (loadMask_off _ _ _ (fun ⟨j, hj⟩ => hn (hj ▸ List.get_mem C.inW j)))
      · funext j
        let i : Fin C.N := ⟨j.val, lt_of_lt_of_le j.isLt h.1⟩
        exact (congrFun he i).trans (loadMask_off _ _ _ (fun ⟨l, hl⟩ => by
          have hn := h.2.2.1 i (hl ▸ List.get_mem C.inW l)
          have hj := j.isLt
          change C.k ≤ j.val at hn
          omega))
    · rintro ⟨⟨hIn, hBlank⟩, hAux⟩
      funext i
      by_cases hReg : ∃ j, C.inW.get j = i
      · obtain ⟨j, rfl⟩ := hReg
        exact (hIn j).trans (loadMask_at _ h.2.1 _ _).symm
      · rw [loadMask_off _ _ _ hReg]
        by_cases hi : i.val < C.k
        · exact congrFun hAux ⟨i.val, hi⟩
        · exact hBlank i (Nat.le_of_not_gt hi) (fun hm => hReg (List.mem_iff_get.mp hm))
  simp only [initIdeal, dif_pos h.1, cvqcPrivate15_zeroAux, zeroState, basisAmplitudes]
  change (if supplied ∧ blank then if aux = (fun _ => false) then (1 : ℂ) else 0 else 0) = _
  simp only [show p.1 = w by rfl, hEq]
  by_cases hs : supplied ∧ blank <;> by_cases ha : aux = (fun _ => false) <;> simp [hs, ha]

private theorem cvqcPrivate15_initEval_zeroAux (E : EvalCircuit) (k : ℕ) :
    initEval E k (cvqcPrivate15_zeroAux k) = fun p => if k ≤ E.N then zeroState E.N p.1 else 0 := by
  funext p
  by_cases hk : k ≤ E.N
  · let aux : Qubits k := fun j => p.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
    let blank := ∀ i : Fin E.N, k ≤ i.val → p.1 i = false
    have hEq : p.1 = (fun _ => false) ↔ blank ∧ aux = (fun _ => false) := by
      constructor
      · intro h
        exact ⟨fun i _ => congrFun h i, funext fun j => congrFun h _⟩
      · rintro ⟨hb, ha⟩
        funext i
        by_cases hi : i.val < k
        · exact congrFun ha ⟨i.val, hi⟩
        · exact hb i (Nat.le_of_not_gt hi)
    simp only [initEval, dif_pos hk, if_pos hk, cvqcPrivate15_zeroAux, zeroState]
    change (if blank then if aux = (fun _ => false) then (1 : ℂ) else 0 else 0) = _
    simp only [hEq]
    by_cases hb : blank <;> by_cases ha : aux = (fun _ => false) <;> simp [hb, ha]
  · simp [initEval, hk]

private theorem cvqcPrivate15_ideal_test_mass (C : COCircuit) (h : C.Valid) (x : Str) :
    idealTest C x (cvqcPrivate15_zeroAux C.k) (fun _ => 1) = 1 := by
  unfold idealTest
  rw [cvqcPrivate15_initIdeal_zeroAux C h x, cvqcPrivate15_traced_branch_sum]
  unfold bornWeight
  rw [Finset.sum_eq_single (xmask C.inW x)]
  · simp [basisAmplitudes]
  · intro y _ hy
    simp [basisAmplitudes, hy]
  · simp

private theorem cvqcPrivate15_eval_test_mass (S : QFHEScheme) (E : EvalCircuit) (k : ℕ) (sk : Str) :
    evalTest S E k (cvqcPrivate15_zeroAux k) sk (fun _ => 1) = if k ≤ E.N then 1 else 0 := by
  unfold evalTest
  rw [cvqcPrivate15_initEval_zeroAux]
  by_cases hk : k ≤ E.N
  · simp only [if_pos hk]
    rw [cvqcPrivate15_traced_branch_sum, bornWeight_zeroState]
  · simp only [if_neg hk]
    exact (cvqcPrivate15_traced_branch_sum E.circ E.outW (fun _ => 0)).trans (by simp [bornWeight])

/-- A QFHE evaluator with too few wires contributes at most the correctness
error in total over key generation and encryption. The identity effect reads
only the lost mass from such branches. -/
theorem QFHEScheme.CorrectWithin.undersized_probability_le {S : QFHEScheme} {κ L : ℕ} {σ ε : ℝ}
    (hS : S.CorrectWithin κ L σ ε) (C : COCircuit) (hC : C.Valid) (hDepth : depth C.circ ≤ L)
    (hSize : (C.size : ℝ) ≤ σ) (x : Str) (hLen : x.length = C.inW.length) :
    ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
      ((2 : ℝ) ^ S.encCoins κ x.length)⁻¹ * ∑ e : Qubits (S.encCoins κ x.length),
        (if (S.eval (S.gen κ L (List.ofFn g)).2 C.code
            (S.enc κ (S.gen κ L (List.ofFn g)).1 x (List.ofFn e))).N < C.k then 1 else 0) ≤ ε := by
  have h := hS C hC hDepth hSize x hLen 0 (cvqcPrivate15_zeroAux C.k) (cvqcPrivate15_zeroAux_norm C.k) (fun _ => 1)
    (fun _ => ⟨Matrix.PosSemidef.one, by simpa only [sub_self] using Matrix.PosSemidef.zero⟩)
  rw [cvqcPrivate15_ideal_test_mass C hC x] at h
  have hMass := (abs_le.mp h).1
  unfold QFHEScheme.realTest at hMass
  simp only [cvqcPrivate15_eval_test_mass] at hMass
  have hNorm (n : ℕ) : ((2 : ℝ) ^ n)⁻¹ * ∑ _ : Qubits n, (1 : ℝ) = 1 := by
    simp [Fintype.card_fin]
  have hTotal : ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
      ((2 : ℝ) ^ S.encCoins κ x.length)⁻¹ * ∑ e : Qubits (S.encCoins κ x.length), (1 : ℝ) = 1 := by
    simp only [hNorm]
  have hIdentity (N : ℕ) : (if N < C.k then (1 : ℝ) else 0) = 1 - (if C.k ≤ N then 1 else 0) := by
    by_cases hk : C.k ≤ N <;> simp [hk, not_lt_of_ge, Nat.lt_of_not_ge]
  simp only [hIdentity, Finset.sum_sub_distrib, mul_sub] at hTotal ⊢
  linarith

end QSampVerif

end


