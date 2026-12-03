-- Prove2me | solution 1 for UnfairPolynomial.no_factor_1_3_7
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-03T01:34:49.071891+00:00
-- url     : https://prove2.me/submissions/738de88e-583c-4c23-8f86-933c841ffc47

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace UnfairDegreeSeven

/-- The factor 1+aX+bX^3+X^7 is impossible with 0<a,b<1.
    Only the product coefficients of orders 1,2,3,4,7 are needed.
    The cofactor need not even have finite support. -/
theorem no_1_3 (a b u1 u2 u3 u4 u6 u7 : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3)
    (h4 : 0 ≤ u4) (h6 : 0 ≤ u6) (h7 : 0 ≤ u7)
    (c1 : u1+a = 0 ∨ u1+a = 1)
    (c2 : u2+a*u1 = 0 ∨ u2+a*u1 = 1)
    (c3 : u3+a*u2+b = 0 ∨ u3+a*u2+b = 1)
    (c4 : u4+a*u3+b*u1 = 0 ∨ u4+a*u3+b*u1 = 1)
    (c7 : u7+a*u6+b*u4+1 = 0 ∨ u7+a*u6+b*u4+1 = 1) :
    False := by
  have hu1 : u1 = 1-a := by rcases c1 with h|h <;> linarith
  have hu1p : 0 < u1 := by linarith
  have hu2 : u2 = 1-a*u1 := by
    have hp := mul_pos ha hu1p
    rcases c2 with h|h <;> linarith
  have hu3 : u3 = 1-a*u2-b := by
    have hp := mul_nonneg ha.le h2
    rcases c3 with h|h <;> linarith
  have hu4 : u4 = 0 := by
    have hx := mul_nonneg ha.le h6
    have hy := mul_nonneg hb.le h4
    rcases c7 with h|h
    · linarith
    · have hz : b*u4 = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_left hb.ne'
  have hprod : u4+a*u3+b*u1 = 1 := by
    have hx := mul_nonneg ha.le h3
    have hy := mul_pos hb hu1p
    rcases c4 with h|h
    · linarith
    · exact h
  have hp : 0 < (1-a)*(1-b)+a*b+a^2*(1-a+a^2) := by positivity
  rw [hu4,hu3,hu2,hu1] at hprod
  have he : (1-a)*(1-b)+a*b+a^2*(1-a+a^2) =
      1-(a*(1-a*(1-a*(1-a))-b)+b*(1-a)) := by ring
  rw [he] at hp
  linarith

end UnfairDegreeSeven

open Polynomial
theorem solution (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (B : Polynomial ℝ)
    (hB0 : B.coeff 0 = 1) (hB : ∀ n, 0 ≤ B.coeff n)
    (hprod : ∀ n, ((1 + C a * X + C b * X^3 + X^7) * B).coeff n = 0 ∨
      ((1 + C a * X + C b * X^3 + X^7) * B).coeff n = 1) : False := by
  have he (n : ℕ) :
      ((1 + C a * X + C b * X^3 + X^7) * B).coeff n =
      B.coeff n + a * (if 1 ≤ n then B.coeff (n-1) else 0) +
        b * (if 3 ≤ n then B.coeff (n-3) else 0) +
        (if 7 ≤ n then B.coeff (n-7) else 0) := by
    have hX : (X * B).coeff n = (if 1 ≤ n then B.coeff (n-1) else 0) := by
      simpa only [pow_one] using (Polynomial.coeff_X_pow_mul' B 1 n)
    simp only [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, hX, Polynomial.coeff_X_pow_mul']
  have h1 := hprod 1
  have h2 := hprod 2
  have h3 := hprod 3
  have h4 := hprod 4
  have h7 := hprod 7
  simp only [he] at h1 h2 h3 h4 h7
  norm_num [hB0] at h1 h2 h3 h4 h7
  exact UnfairDegreeSeven.no_1_3 a b (B.coeff 1) (B.coeff 2) (B.coeff 3)
    (B.coeff 4) (B.coeff 6) (B.coeff 7) ha ha1 hb hb1
    (hB 1) (hB 2) (hB 3) (hB 4) (hB 6) (hB 7) h1 h2 h3 h4 (by rcases h7 with h|h <;> first | exact Or.inl h | exact Or.inr (by linarith))

#print axioms solution
