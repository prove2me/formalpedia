-- Prove2me | solution 1 for StabPolytopeMagic.eq_A7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:13:23.451037+00:00
-- url     : https://prove2.me/submissions/33e2f6b5-f193-458d-83ed-cf722f4860b6

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

open StabPolytopeMagic
open MeasureTheory Filter Topology Matrix

namespace A8A7

lemma trace_pow_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, ((hA.eigenvalues i : ℂ)) ^ k := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

/-- The sharp third-moment bound for real vectors with sum one. -/
lemma real_ineq {d : ℕ} (hd : 2 ≤ d) (lam : Fin d → ℝ) (hsum : ∑ i, lam i = 1) :
    ∑ i, lam i ^ 3 ≤ 3 * (∑ i, lam i ^ 2) / d - 2 / (d : ℝ) ^ 2 +
      ((d : ℝ) - 2) / Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) *
        ((∑ i, lam i ^ 2) - 1 / d) ^ (3 / 2 : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hcard : (Finset.univ : Finset (Fin d)).card = d := by simp
  set μ : Fin d → ℝ := fun i => lam i - 1 / d with hμ
  have hμsum : ∑ i, μ i = 0 := by
    simp only [hμ, Finset.sum_sub_distrib, hsum, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
    ring
  set S : ℝ := ∑ i, μ i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hq : ∑ i, lam i ^ 2 = S + 1 / d := by
    have h1 : ∀ i, lam i ^ 2 = μ i ^ 2 + 2 / d * μ i + 1 / (d : ℝ) ^ 2 := by
      intro i
      simp only [hμ]
      field_simp
      ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hμsum,
      Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
    ring
  have hc : ∑ i, lam i ^ 3 = ∑ i, μ i ^ 3 + 3 * S / d + 1 / (d : ℝ) ^ 2 := by
    have h1 : ∀ i, lam i ^ 3 = μ i ^ 3 + 3 / d * μ i ^ 2 + 3 / (d : ℝ) ^ 2 * μ i +
        1 / (d : ℝ) ^ 3 := by
      intro i
      simp only [hμ]
      field_simp
      ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hμsum, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
    ring
  set s : ℝ := Real.sqrt S with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  set r : ℝ := Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hrr : r ^ 2 = (d : ℝ) * ((d : ℝ) - 1) := Real.sq_sqrt (by nlinarith)
  set t : ℝ := s / r with ht
  set M : ℝ := ((d : ℝ) - 1) * t with hM
  have ht0 : 0 ≤ t := div_nonneg hs0 hr0.le
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) ht0
  have htS : t ^ 2 * ((d : ℝ) * ((d : ℝ) - 1)) = S := by
    rw [ht, div_pow, hss, ← hrr]
    field_simp
  have hM2 : M ^ 2 * d = ((d : ℝ) - 1) * S := by
    rw [← htS, hM]
    ring
  -- every coordinate is at most `M`
  have hmax : ∀ i, μ i ≤ M := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) μ (fun _ => (1 : ℝ))
    have h1 : ∑ j ∈ Finset.univ.erase i, μ j = - μ i := by
      have := Finset.sum_erase_add Finset.univ μ (Finset.mem_univ i)
      linarith [hμsum]
    have h2 : ∑ j ∈ Finset.univ.erase i, μ j ^ 2 = S - μ i ^ 2 := by
      have := Finset.sum_erase_add Finset.univ (fun j => μ j ^ 2) (Finset.mem_univ i)
      linarith
    have h3 : ∑ j ∈ Finset.univ.erase i, (1 : ℝ) ^ 2 = (d : ℝ) - 1 := by
      rw [one_pow, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), hcard,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
      simp
    simp only [mul_one] at hcs
    rw [h1, h2, h3] at hcs
    have h4 : μ i ^ 2 * d ≤ M ^ 2 * d := by
      rw [hM2]
      nlinarith
    have h5 : μ i ^ 2 ≤ M ^ 2 := le_of_mul_le_mul_right h4 hd0
    by_contra hlt
    push_neg at hlt
    nlinarith
  -- the third-moment bound
  have hpos : 0 ≤ ∑ i, (μ i + t) ^ 2 * (M - μ i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (by linarith [hmax i]))
  have hexp : ∑ i, (μ i + t) ^ 2 * (M - μ i) =
      M * S + d * M * t ^ 2 - ∑ i, μ i ^ 3 - 2 * t * S := by
    have h1 : ∀ i, (μ i + t) ^ 2 * (M - μ i) = M * μ i ^ 2 + 2 * t * M * μ i + M * t ^ 2 -
        μ i ^ 3 - 2 * t * μ i ^ 2 - t ^ 2 * μ i := by
      intro i
      ring
    simp_rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hμsum, ← hS,
      Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  have hkey : M * S + d * M * t ^ 2 - 2 * t * S = ((d : ℝ) - 2) / r * s ^ 3 := by
    have e1 : (d : ℝ) * M * t ^ 2 = t * S := by
      rw [← htS, hM]
      ring
    rw [e1, hM, ← hss, ht]
    field_simp
    ring
  have hthird : ∑ i, μ i ^ 3 ≤ ((d : ℝ) - 2) / r * s ^ 3 := by
    rw [hexp] at hpos
    linarith
  have hpow : (S) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [← hss, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0,
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hc, hq, show S + 1 / (d : ℝ) - 1 / d = S by ring, hpow]
  have e2 : 3 * (S + 1 / (d : ℝ)) / d - 2 / (d : ℝ) ^ 2 = 3 * S / d + 1 / (d : ℝ) ^ 2 := by
    field_simp
    ring
  rw [e2]
  linarith

end A8A7

open A8A7 in
/-- Eq. (A7) (proof of Theorem 1), arXiv:2609.03944v3, p. 7. A sharp spectral bound on the third
moment: for every Hermitian `A` with `Tr A = 1` and `Tr(A²) = q`,
`Tr(A³) ≤ T_d(q) := 3q/d − 2/d² + (d − 2)/√(d(d − 1)) · (q − 1/d)^{3/2}`. Stated for every
dimension `d ≥ 2` (the paper's `d = 2^n`, `n ≥ 1`, are instances). -/
theorem solution (d : ℕ) (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (htr : A.trace = 1) :
    (A * A * A).trace.re ≤
      3 * (A * A).trace.re / d - 2 / (d : ℝ) ^ 2 +
        ((d : ℝ) - 2) / Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) *
          ((A * A).trace.re - 1 / d) ^ (3 / 2 : ℝ) := by
  have h2 : (A * A).trace.re = ∑ i, hA.eigenvalues i ^ 2 := by
    rw [← pow_two, trace_pow_eq A hA 2, Complex.re_sum]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : (A * A * A).trace.re = ∑ i, hA.eigenvalues i ^ 3 := by
    rw [← pow_three', trace_pow_eq A hA 3, Complex.re_sum]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 : ∑ i, hA.eigenvalues i = 1 := by
    have := hA.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h := congrArg Complex.re this
    rw [Complex.re_sum] at h
    simp only [Complex.one_re, Complex.ofReal_re] at h
    exact h.symm
  rw [h2, h3]
  exact real_ineq hd hA.eigenvalues h1
