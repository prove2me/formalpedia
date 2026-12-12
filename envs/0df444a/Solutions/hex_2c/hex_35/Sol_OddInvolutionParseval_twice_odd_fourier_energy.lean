-- Prove2me | solution 1 for OddInvolutionParseval.twice_odd_fourier_energy
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T16:24:55.625713+00:00
-- url     : https://prove2.me/submissions/b229e404-7374-4ee8-bc7f-5db01bfdcaa3

import Mathlib

open scoped BigOperators Classical ComplexConjugate

namespace OddInvolutionParseval

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem twice_odd_sum (t : G) (ht : t + t = 0) (a : G) :
    (2 : ℂ) * (∑ ψ : AddChar G ℂ with ψ t = -1, ψ a) =
      (if a = 0 then (Fintype.card G : ℂ) else 0) -
        (if t + a = 0 then (Fintype.card G : ℂ) else 0) := by
  rw [← AddChar.sum_apply_eq_ite, ← AddChar.sum_apply_eq_ite, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ψ _
  have hmul : ψ t * ψ t = 1 := by
    rw [← ψ.map_add_eq_mul, ht, ψ.map_zero_eq_one]
  rcases mul_self_eq_one_iff.mp hmul with h | h
  · simp [ψ.map_add_eq_mul, h, show (1 : ℂ) ≠ -1 by norm_num]
  · simp [ψ.map_add_eq_mul, h]
    ring

private theorem norm_fourier_sq (f : G → ℝ) (ψ : AddChar G ℂ) :
    (↑(‖∑ x : G, (f x : ℂ) * ψ x‖ ^ 2) : ℂ) =
      ∑ x : G, ∑ y : G, (f x : ℂ) * (f y : ℂ) * ψ (x - y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
  ring

private theorem collapse_delta (f : G → ℝ) (t : G) :
    (∑ x : G, ∑ y : G, (f x : ℂ) * (f y : ℂ) *
        (if t + x - y = 0 then (Fintype.card G : ℂ) else 0)) =
      (Fintype.card G : ℂ) * ∑ x : G, (f x : ℂ) * (f (t + x) : ℂ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  ring

/-- Exact Fourier energy on the characters that are odd under an involutive translation. -/
theorem twice_odd_fourier_energy (f : G → ℝ) (t : G) (ht : t + t = 0) :
    2 * (∑ ψ : AddChar G ℂ with ψ t = -1, ‖∑ x : G, (f x : ℂ) * ψ x‖ ^ 2) =
      (Fintype.card G : ℝ) *
        ((∑ x : G, f x ^ 2) - ∑ x : G, f x * f (t + x)) := by
  have hcomplex :
      (2 : ℂ) * (∑ ψ : AddChar G ℂ with ψ t = -1, (↑(‖∑ x : G, (f x : ℂ) * ψ x‖ ^ 2) : ℂ)) =
        (Fintype.card G : ℂ) *
          ((∑ x : G, (f x : ℂ) ^ 2) - ∑ x : G, (f x : ℂ) * (f (t + x) : ℂ)) := by
    calc
      _ = ∑ ψ : AddChar G ℂ with ψ t = -1,
            ∑ x : G, ∑ y : G, (f x : ℂ) * (f y : ℂ) * (2 * ψ (x - y)) := by
        simp only [norm_fourier_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      _ = ∑ x : G, ∑ y : G, ∑ ψ : AddChar G ℂ with ψ t = -1,
            (f x : ℂ) * (f y : ℂ) * (2 * ψ (x - y)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x : G, ∑ y : G, (f x : ℂ) * (f y : ℂ) *
            ((if x - y = 0 then (Fintype.card G : ℂ) else 0) -
              (if t + x - y = 0 then (Fintype.card G : ℂ) else 0)) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, twice_odd_sum t ht, add_sub_assoc]
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        have h := collapse_delta f 0
        simp only [zero_add, ← pow_two] at h
        rw [h, collapse_delta]
  exact_mod_cast hcomplex

end OddInvolutionParseval

theorem solution {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (t : G) (ht : t + t = 0) :
    2 * (∑ ψ : AddChar G ℂ with ψ t = -1, ‖∑ x : G, (f x : ℂ) * ψ x‖ ^ 2) =
      (Fintype.card G : ℝ) *
        ((∑ x : G, f x ^ 2) - ∑ x : G, f x * f (t + x)) := by
  exact OddInvolutionParseval.twice_odd_fourier_energy f t ht
