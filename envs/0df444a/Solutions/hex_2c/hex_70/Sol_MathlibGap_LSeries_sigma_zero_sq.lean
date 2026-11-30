-- Prove2me | solution 1 for MathlibGap.LSeries_sigma_zero_sq
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T16:46:19.545878+00:00
-- url     : https://prove2.me/submissions/881b01e8-be21-4076-b4eb-ae981612c7d2

import Mathlib

/-!
`∑ d(n)² n^{-s} = ζ(s)⁴ / ζ(2s)` for `Re s > 1`, by comparing Euler products: the local
factor `∑ (e+1)² xᵉ` equals `(1 - x²)/(1 - x)⁴` with `x = p^{-s}`.
-/

open ArithmeticFunction Complex LSeries
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

/-- `∑ (e+1)² xᵉ = (1 - x²)/(1 - x)⁴` for `‖x‖ < 1`, from `(e+1)² = 2·C(e+2,2) - C(e+1,1)`. -/
private lemma hasSum_succ_sq_geom {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun e : ℕ => ((e + 1 : ℕ) : ℂ) ^ 2 * x ^ e) (((1 - x)⁻¹) ^ 4 * (1 - x ^ 2)) := by
  have hc (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ, mul_add, ih,
        Nat.choose_one_right]
      ring
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hx).mul_left 2).sub
    (hasSum_choose_mul_geometric_of_norm_lt_one 1 hx)
  have h1x : 1 - x ≠ 0 := by
    intro h0
    have : x = 1 := by linear_combination -h0
    simp [this] at hx
  rw [show ((1 - x)⁻¹) ^ 4 * (1 - x ^ 2) = 2 * (1 / (1 - x) ^ (2 + 1)) - 1 / (1 - x) ^ (1 + 1) by
    field_simp; ring]
  refine h.congr_fun fun n => ?_
  have := congrArg (fun m : ℕ => (m : ℂ)) (hc n)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at this
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  linear_combination (-x ^ n) * this

/-- The summand `d(n)² n^{-s}` as an arithmetic function; it is multiplicative. -/
private noncomputable def dsqTerm (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => term (fun n => (((σ 0 n) ^ 2 : ℕ) : ℂ)) s n, term_zero _ _⟩

private lemma dsqTerm_apply (s : ℂ) (n : ℕ) :
    dsqTerm s n = term (fun n => (((σ 0 n) ^ 2 : ℕ) : ℂ)) s n := rfl

private lemma dsqTerm_isMultiplicative (s : ℂ) : (dsqTerm s).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [dsqTerm_apply], fun {m n} hm hn hmn => ?_⟩
  simp only [dsqTerm_apply, term_of_ne_zero (mul_ne_zero hm hn), term_of_ne_zero hm,
    term_of_ne_zero hn, isMultiplicative_sigma.map_mul_of_coprime hmn, mul_pow, Nat.cast_mul,
    natCast_mul_natCast_cpow]
  rw [mul_div_mul_comm]

private lemma dsqTerm_prime_pow {s : ℂ} (p : ℕ) (hp : p.Prime) (e : ℕ) :
    dsqTerm s (p ^ e) = ((e + 1 : ℕ) : ℂ) ^ 2 * ((p : ℂ) ^ (-s)) ^ e := by
  rw [dsqTerm_apply, term_of_ne_zero (pow_ne_zero _ hp.ne_zero), sigma_zero_apply_prime_pow hp,
    Nat.cast_pow, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul, cpow_neg, inv_pow,
    div_eq_mul_inv]

/-- `d(mn) ≤ d(m) d(n)`: every divisor of `mn` is a product of divisors of `m` and `n`. -/
private lemma sigma0_mul_le (m n : ℕ) : σ 0 (m * n) ≤ σ 0 m * σ 0 n := by
  simp only [sigma_zero_apply, Nat.divisors_mul]
  exact Finset.card_mul_le

/-- `d(n)² ≤ (d ∗ d)(n)`, from `d(n) ≤ d(a) d(b)` for each factorization `ab = n`. -/
private lemma sigma0_sq_le (n : ℕ) : σ 0 n ^ 2 ≤ (σ 0 * σ 0) n := by
  rw [mul_apply, sq]
  calc σ 0 n * σ 0 n = ∑ _x ∈ n.divisorsAntidiagonal, σ 0 n := by
        rw [Finset.sum_const, smul_eq_mul, ← Nat.map_div_right_divisors, Finset.card_map,
          sigma_zero_apply]
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal, σ 0 x.1 * σ 0 x.2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [← (Nat.mem_divisorsAntidiagonal.1 hx).1]
        exact sigma0_mul_le _ _

/-- `∑ d(n)² n^{-s}` converges absolutely: `d² ≤ d ∗ d = ζ ∗ ζ ∗ ζ ∗ ζ` termwise. -/
private lemma summable_dsq {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (((σ 0 n) ^ 2 : ℕ) : ℂ)) s := by
  have hζ : LSeriesSummable ⇑((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s := by
    convert LSeriesSummable_zeta_iff.mpr hs using 1
    funext n
    simp
  have hσ : σ 0 = ζ * ζ := by rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
  have hg : LSeriesSummable ⇑(((σ 0 * σ 0 : ArithmeticFunction ℕ)) : ArithmeticFunction ℂ) s := by
    rw [hσ]
    simp only [natCoe_mul]
    exact LSeriesSummable_mul (LSeriesSummable_mul hζ hζ) (LSeriesSummable_mul hζ hζ)
  refine Summable.of_norm_bounded hg.norm fun n => norm_term_le s ?_
  simp only [natCoe_apply, Complex.norm_natCast, Nat.cast_le]
  exact sigma0_sq_le n

private lemma norm_prime_cpow_lt_one {s : ℂ} (hs : 0 < s.re) (p : ℕ) (hp : p.Prime) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem solution {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (((ArithmeticFunction.sigma 0 n) ^ 2 : ℕ) : ℂ)) s =
      riemannZeta s ^ 4 / riemannZeta (2 * s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hL : HasProd (fun p : Nat.Primes => ∑' e, dsqTerm s (p ^ e))
      (LSeries (fun n => (((σ 0 n) ^ 2 : ℕ) : ℂ)) s) :=
    (dsqTerm_isMultiplicative s).eulerProduct_hasProd (summable_dsq hs).norm
  have hR : HasProd (fun p : Nat.Primes => ((1 - (p : ℂ) ^ (-s))⁻¹) ^ 4 *
      (1 - (p : ℂ) ^ (-(2 * s)))) (riemannZeta s ^ 4 / riemannZeta (2 * s)) := by
    have h2 := (riemannZeta_eulerProduct_hasProd hs2).inv₀
      (riemannZeta_ne_zero_of_one_lt_re hs2)
    simp only [inv_inv] at h2
    exact ((riemannZeta_eulerProduct_hasProd hs).pow 4).mul h2
  refine hL.unique (hR.congr_fun ?_)
  intro p
  have hx := norm_prime_cpow_lt_one (by linarith : 0 < s.re) p p.prop
  have h2s : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
    rw [show -(2 * s) = ((2 : ℕ) : ℂ) * -s by push_cast; ring, cpow_nat_mul]
  simp only [dsqTerm_prime_pow p p.prop, h2s]
  exact (hasSum_succ_sq_geom hx).tsum_eq
