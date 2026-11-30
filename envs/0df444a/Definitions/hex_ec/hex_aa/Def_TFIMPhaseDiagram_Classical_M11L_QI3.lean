-- Prove2me | Definitions.hex_ec.hex_aa.Def_TFIMPhaseDiagram_Classical_M11L_QI3
-- name    : TFIMPhaseDiagram_Classical_M11L_QI3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:43:36.645834+00:00
-- url     : https://prove2.me/theorems/ecaabda5-3cfb-4fdf-b08f-90e439b4f12b
-- title:
--   Theorem 11 program verification, module QI3
-- statement:
--   Library module `QI3` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_d2.hex_ab.Def_TFIMPhaseDiagram_Classical_M11L_QI1
set_option linter.all false

set_option autoImplicit false
open scoped BigOperators ComplexOrder
noncomputable section

namespace TFIMPhaseDiagram.Classical.QIc
open TFIMPhaseDiagram.Classical Matrix

variable {n : ℕ}

def flipF (F : Finset (Fin n)) (a : Bits n) : Bits n := fun i => if i ∈ F then !(a i) else a i

lemma flipF_flipF (F : Finset (Fin n)) (a : Bits n) : flipF F (flipF F a) = a := by
  funext i; unfold flipF; split_ifs <;> simp

def flipE (F : Finset (Fin n)) : Bits n ≃ Bits n := ⟨flipF F, flipF F, flipF_flipF F, flipF_flipF F⟩

lemma xSubset_apply (F : Finset (Fin n)) (a b : Bits n) :
    xSubset F a b = if b = flipF F a then 1 else 0 := by
  unfold xSubset pauliString
  by_cases hb : b = flipF F a
  · rw [if_pos hb]; subst hb; apply Finset.prod_eq_one; intro i _
    by_cases hi : i ∈ F <;> cases h : a i <;> simp [hi, h, flipF, pauliEntry, QAlgorithms.pauliX, Matrix.one_apply]
  · rw [if_neg hb]
    obtain ⟨k, hk⟩ : ∃ k, b k ≠ flipF F a k := by
      by_contra hc; push Not at hc; exact hb (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hi : k ∈ F <;> simp only [flipF, hi, if_true, if_false] at hk <;>
      cases ha : a k <;> cases hbk : b k <;> simp_all [pauliEntry, QAlgorithms.pauliX, Matrix.one_apply]

lemma trace_xF (F : Finset (Fin n)) (P : QMat n) :
    Matrix.trace (xSubset F * P) = ∑ a, P (flipF F a) a := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl; intro a _
  simp only [Matrix.diag, Matrix.mul_apply, xSubset_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

lemma psd_pair {P : QMat n} (hP : P.PosSemidef) (a b : Bits n) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (s * (P a b + P b a)).re ≤ (P a a + P b b).re := by
  have key := hP.dotProduct_mulVec_nonneg (Pi.single a 1 - s • Pi.single b 1)
  have hss : star s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have hsr : star s = s := by rcases hs with rfl | rfl <;> simp
  have e : star (Pi.single a 1 - s • Pi.single b 1 : Bits n → ℂ) ⬝ᵥ (P *ᵥ (Pi.single a 1 - s • Pi.single b 1)) =
      P a a + P b b - s * (P a b + P b a) := by
    simp only [star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, Matrix.mulVec_single,
      Pi.star_single, star_one, single_dotProduct, smul_eq_mul, hsr, mul_one, one_mul]
    simp only [op_smul_eq_mul, hsr, mul_one]
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    simp only [Matrix.col_apply, Matrix.of_apply]
    linear_combination (P b b) * hs2
  rw [e] at key
  have := (Complex.le_def.mp key).1
  simp only [Complex.zero_re, Complex.sub_re] at this
  linarith

lemma tr_bound {P : QMat n} (hP : P.PosSemidef) (F : Finset (Fin n)) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (s * Matrix.trace (xSubset F * P)).re ≤ (Matrix.trace P).re := by
  rw [trace_xF]
  have h1 : ∑ a, P a (flipF F a) = ∑ a, P (flipF F a) a := by
    rw [← (flipE F).sum_comp]; simp [flipE, flipF_flipF]
  have h2 : ∑ a, P (flipF F a) (flipF F a) = ∑ a, P a a := (flipE F).sum_comp (fun a => P a a)
  have hsum : ∑ a, (s * (P a (flipF F a) + P (flipF F a) a)).re ≤ ∑ a, (P a a + P (flipF F a) (flipF F a)).re :=
    Finset.sum_le_sum (fun a _ => psd_pair hP a _ s hs)
  rw [← Complex.re_sum, ← Complex.re_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h1, h2] at hsum
  set X := ∑ a, P (flipF F a) a
  set T := ∑ a, P a a
  have e1 : (s * (X + X)).re = 2 * (s * X).re := by rw [mul_add, Complex.add_re]; ring
  have e2 : (T + T).re = 2 * T.re := by rw [Complex.add_re]; ring
  have eT : Matrix.trace P = T := rfl
  rw [eT]; linarith

lemma flipF_eq_iff (F : Finset (Fin n)) (b c : Bits n) : c = flipF F b ↔ b = flipF F c := by
  constructor
  · intro h; rw [h, flipF_flipF]
  · intro h; rw [h, flipF_flipF]

lemma xF_Tm_comm (F : Finset (Fin n)) (θ : Fin n → ℝ) :
    xSubset F * QIa.Tm θ = QIa.Tm θ * xSubset F := by
  ext a c
  simp only [Matrix.mul_apply, xSubset_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero]
  simp only [flipF_eq_iff F _ c]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, QIa.Tm, Matrix.of_apply]
  apply Finset.prod_congr rfl; intro i _
  by_cases hi : i ∈ F <;> cases ha : a i <;> cases hc : c i <;> simp [flipF, hi, ha, hc]

lemma Tm_herm (θ : Fin n → ℝ) : (QIa.Tm θ)ᴴ = QIa.Tm θ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, QIa.Tm, Matrix.of_apply, star_prod, Complex.star_def,
    Complex.conj_ofReal]
  apply Finset.prod_congr rfl; intro i _
  by_cases h : a i = b i
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma xSubset_empty' : xSubset (∅ : Finset (Fin n)) = 1 := by
  ext a b
  rw [xSubset_apply, Matrix.one_apply]
  have : flipF ∅ a = a := by funext i; simp [flipF]
  rw [this]; by_cases h : a = b
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

lemma trotter_sim (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (M : ℕ) :
    ∃ G : QMat n, G.PosSemidef ∧ ∀ F : Finset (Fin n),
      Matrix.trace (xSubset F * trotter J h η M) = Matrix.trace (xSubset F * G ^ M) := by
  set H := QIa.Tm (fun i => η i / (2 * M)) with hH
  set Hi := QIa.Tm (fun i => -(η i / (2 * M))) with hHi
  set A : QMat n := Matrix.diagonal (fun a : Bits n =>
    ((Real.exp (potential J h (fun i => spin (a i)) / M) : ℝ) : ℂ)) with hAd
  have hA : trotter J h η M = (A * QIa.Tm (fun i => η i / M)) ^ M := by
    unfold trotter matrixExp; rw [QIa.exp_hz, QIa.exp_hx]
  have hHH : H * H = QIa.Tm (fun i => η i / M) := by
    rw [hH, QIa.Tm_mul]; congr 1; funext i; simp only [Pi.add_apply]; ring
  have hHHi : H * Hi = 1 := by
    rw [hH, hHi, QIa.Tm_mul, ← QIa.Tm_zero]; congr 1; funext i; simp
  have hHiH : Hi * H = 1 := by
    rw [hH, hHi, QIa.Tm_mul, ← QIa.Tm_zero]; congr 1; funext i; simp
  set G := H * A * H with hG
  have hAB : A * QIa.Tm (fun i => η i / M) = Hi * G * H := by
    rw [← hHH, hG]
    calc A * (H * H) = (Hi * H) * A * (H * H) := by rw [hHiH, Matrix.one_mul]
      _ = Hi * (H * A * H) * H := by simp only [Matrix.mul_assoc]
  have hpow : ∀ k : ℕ, (Hi * G * H) ^ k = Hi * G ^ k * H := by
    intro k
    induction k with
    | zero => simp [hHiH]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc Hi * G ^ k * H * (Hi * G * H) = Hi * G ^ k * (H * Hi) * G * H := by simp only [Matrix.mul_assoc]
        _ = Hi * (G ^ k * G) * H := by rw [hHHi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨G, ?_, ?_⟩
  · have hAp : A.PosSemidef := by
      rw [hAd, Matrix.posSemidef_diagonal_iff]; intro a
      exact Complex.zero_le_real.mpr (Real.exp_pos _).le
    have := hAp.conjTranspose_mul_mul_same H
    rwa [Tm_herm] at this
  · intro F
    rw [hA, hAB, hpow]
    have hc : xSubset F * Hi = Hi * xSubset F := xF_Tm_comm F _
    calc Matrix.trace (xSubset F * (Hi * G ^ M * H))
        = Matrix.trace (Hi * (xSubset F * G ^ M * H)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((xSubset F * G ^ M * H) * Hi) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (xSubset F * G ^ M) := by rw [Matrix.mul_assoc, hHHi, Matrix.mul_one]

lemma tr_xF_le (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (M : ℕ) (F : Finset (Fin n)) :
    |(Matrix.trace (xSubset F * trotter J h η M)).re| ≤ (Matrix.trace (trotter J h η M)).re := by
  obtain ⟨G, hG, hT⟩ := trotter_sim J h η M
  have h0 := hT ∅
  rw [xSubset_empty', Matrix.one_mul, Matrix.one_mul] at h0
  rw [hT F, h0]
  have hP := hG.pow M
  have a1 := tr_bound hP F 1 (Or.inl rfl)
  have a2 := tr_bound hP F (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, Complex.neg_re] at a1 a2
  exact abs_le.mpr ⟨by linarith, a1⟩

end TFIMPhaseDiagram.Classical.QIc


