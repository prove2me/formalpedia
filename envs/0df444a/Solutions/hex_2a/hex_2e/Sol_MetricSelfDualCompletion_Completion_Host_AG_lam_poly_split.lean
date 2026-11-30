-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.lam_poly_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:33:14.424255+00:00
-- url     : https://prove2.me/submissions/2fe14ffa-59a8-40af-b649-68f36b98498d

import Mathlib
open Finset PowerSeries
namespace LamPolySplit
theorem charP_ps {K : Type} [Field K] [CharP K 2] : CharP (PowerSeries K) 2 :=
  charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective 2
theorem lam_frobenius_mul {K : Type} [Field K] [CharP K 2] (t : ℕ) (β : K) (c y : PowerSeries K) :
    ∑ l ∈ range (2 ^ t), β ^ l * coeff l (c ^ (2 ^ t) * y) =
      (constantCoeff c) ^ (2 ^ t) * ∑ l ∈ range (2 ^ t), β ^ l * coeff l y := by
  have : CharP (PowerSeries K) 2 := charP_ps
  have hg : c ^ (2 ^ t) = X ^ (2 ^ t) * (PowerSeries.mk fun p => coeff (p + 1) c) ^ (2 ^ t) +
      C (constantCoeff c ^ (2 ^ t)) := by
    conv_lhs => rw [eq_shift_mul_X_add_const c]
    rw [add_pow_char_pow, mul_pow, map_pow, mul_comm]
  rw [mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l < 2 ^ t := mem_range.mp hl
  rw [hg, add_mul, map_add, mul_assoc, coeff_X_pow_mul', if_neg (by omega), zero_add, coeff_C_mul]
  ring
theorem lam_shift_pow {K : Type} [Field K] [CharP K 2] (t m : ℕ) (hm : m < 2 ^ t) (β : K) :
    ∑ l ∈ range (2 ^ t), β ^ l * coeff l ((C β + X) ^ m) = if m = 0 then 1 else 0 := by
  have hco : ∀ l, coeff l ((C β + X : PowerSeries K) ^ m) = β ^ (m - l) * (m.choose l : K) := by
    intro l
    have : (C β + X : PowerSeries K) ^ m =
        ((Polynomial.X + Polynomial.C β) ^ m : Polynomial K) := by
      push_cast; ring
    rw [this, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]
  simp_rw [hco]
  have h1 : ∀ l ∈ range (2 ^ t), β ^ l * (β ^ (m - l) * (m.choose l : K)) =
      if l ≤ m then β ^ m * (m.choose l : K) else 0 := by
    intro l _
    split_ifs with hlm
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlm]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [sum_congr rfl h1, ← sum_filter]
  have hf : (range (2 ^ t)).filter (fun l => l ≤ m) = range (m + 1) := by
    ext l; simp only [mem_filter, mem_range]; omega
  rw [hf, ← mul_sum]
  have hs : ∑ l ∈ range (m + 1), (m.choose l : K) = (2 : K) ^ m := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  rw [hs]
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp
  · rw [if_neg (by omega), CharTwo.two_eq_zero, zero_pow (by omega), mul_zero]
theorem cc_eval₂ {K : Type} [Field K] (β : K) (q : Polynomial K) :
    constantCoeff (q.eval₂ C (C β + X)) = q.eval β := by
  rw [Polynomial.hom_eval₂]
  have h1 : (constantCoeff (R := K)).comp (C (R := K)) = RingHom.id K := by
    ext a; simp
  have h2 : constantCoeff (C β + X : PowerSeries K) = β := by simp
  rw [h1, h2]; rfl
end LamPolySplit
open LamPolySplit in
theorem solution {K : Type} [Field K] [CharP K 2] (t : ℕ) (β : K) (δ : ℕ → Polynomial K) :
    ∑ l ∈ range (2 ^ t), β ^ l * PowerSeries.coeff l
        ((∑ j ∈ range (2 ^ t), Polynomial.X ^ j * δ j ^ (2 ^ t)).eval₂ PowerSeries.C
          (PowerSeries.C β + PowerSeries.X)) =
      (δ 0).eval β ^ (2 ^ t) := by
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, map_sum, mul_sum]
  rw [sum_comm]
  have hterm : ∀ j ∈ range (2 ^ t), ∑ l ∈ range (2 ^ t), β ^ l * coeff l
      ((C β + X) ^ j * (Polynomial.eval₂ C (C β + X) (δ j)) ^ (2 ^ t)) =
      if j = 0 then (δ 0).eval β ^ (2 ^ t) else 0 := by
    intro j hj
    simp_rw [mul_comm ((C β + X) ^ j)]
    rw [lam_frobenius_mul, lam_shift_pow t j (mem_range.mp hj), cc_eval₂]
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl hterm, sum_ite_eq' (range (2 ^ t)) 0, if_pos (mem_range.mpr (by positivity))]
