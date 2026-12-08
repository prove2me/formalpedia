-- Prove2me | solution 1 for QCatCVQC.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T10:07:11.593117+00:00
-- url     : https://prove2.me/submissions/782a5c41-86f1-4997-a439-5a63ee5cc08a

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

open QCatCVQC
open scoped Matrix

lemma qcat_sum_pauli1 {M : Type*} [AddCommMonoid M] (f : Pauli1 → M) :
    ∑ p, f p = f .I + (f .X + (f .Y + f .Z)) := by
  rw [show (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} from rfl]
  simp [Finset.sum_insert]

lemma qcat_pauli1_complete (a b c d : Bool) :
    ∑ p : Pauli1, p.mat a b * star (p.mat c d) = if a = c ∧ b = d then 2 else 0 := by
  rw [qcat_sum_pauli1]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Pauli1.mat, matX, matY, matZ] <;> norm_num

lemma qcat_pauli1_symm (p : Pauli1) (hp : p ≠ .Y) (x y : Bool) : p.mat x y = p.mat y x := by
  cases p <;> simp at hp <;> cases x <;> cases y <;> simp [Pauli1.mat, matX, matZ]

lemma qcat_complete {r : ℕ} (a b c d : Bits r) :
    ∑ P : Fin r → Pauli1, pauliMat P a b * star (pauliMat P c d) =
      if a = c ∧ b = d then (2 : ℂ) ^ r else 0 := by
  have h1 : ∀ P : Fin r → Pauli1, pauliMat P a b * star (pauliMat P c d) =
      ∏ k, ((P k).mat (a k) (b k) * star ((P k).mat (c k) (d k))) := by
    intro P
    simp only [pauliMat, Matrix.of_apply, Finset.prod_mul_distrib]
    congr 1
    exact map_prod (starRingEnd ℂ) _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun k (p : Pauli1) => p.mat (a k) (b k) * star (p.mat (c k) (d k)))]
  simp_rw [qcat_pauli1_complete]
  by_cases h : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ k, ¬ (a k = c k ∧ b k = d k) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun k => (hc k).1, funext fun k => (hc k).2⟩
    obtain ⟨k, hk⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma qcat_expand {r : ℕ} (U : Matrix (Bits r) (Bits r) ℂ) (c d : Bits r) :
    ∑ P : Fin r → Pauli1, (pauliMat P * U).trace * star (pauliMat P c d) = 2 ^ r * U d c := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin r → Pauli1)]
  have : ∀ a b : Bits r, ∑ P : Fin r → Pauli1, pauliMat P a b * U b a * star (pauliMat P c d) =
      U b a * if a = c ∧ b = d then (2 : ℂ) ^ r else 0 := by
    intro a b
    rw [← qcat_complete a b c d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => by ring
  simp_rw [this]
  simp [ite_and, Finset.sum_ite_eq', mul_comm]

theorem solution (r : ℕ) (U : Matrix (Bits r) (Bits r) ℂ) (_hreal : IsRealMat U)
    (hY : YFree U) : Uᵀ = U := by
  have hterm : ∀ (c d : Bits r) (P : Fin r → Pauli1),
      (pauliMat P * U).trace * star (pauliMat P c d) =
        (pauliMat P * U).trace * star (pauliMat P d c) := by
    intro c d P
    by_cases hP : ∃ k, P k = .Y
    · have h0 := hY P hP
      simp only [pauliCoeff, div_eq_zero_iff, pow_eq_zero_iff', ne_eq] at h0
      rcases h0 with h0 | h0
      · simp [h0]
      · norm_num at h0
    · push Not at hP
      congr 2
      simp only [pauliMat, Matrix.of_apply]
      exact Finset.prod_congr rfl fun k _ => qcat_pauli1_symm _ (hP k) _ _
  ext c d
  rw [Matrix.transpose_apply]
  have e1 := qcat_expand U c d
  have e2 := qcat_expand U d c
  have hs : ∑ P : Fin r → Pauli1, (pauliMat P * U).trace * star (pauliMat P c d) =
      ∑ P : Fin r → Pauli1, (pauliMat P * U).trace * star (pauliMat P d c) :=
    Finset.sum_congr rfl fun P _ => hterm c d P
  rw [e1, e2] at hs
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hs
