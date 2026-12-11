-- Prove2me | solution 1 for QuantumSchrijver.thm_q3_f3_schur_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:45:49.023011+00:00
-- url     : https://prove2.me/submissions/ab76c519-952d-401d-98c8-1eb48f6a72d6

import Mathlib.Tactic
set_option autoImplicit false

theorem solution (a b c S : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = S) :
    S * (S * S) - S * (a * b + b * c + c * a) ≤
      3 * (S * (S * S) - 3 * (S * (a * b + b * c + c * a)) + 6 * (a * (b * c))) := by
  have key : ∀ x y z : Int, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ y → y ≤ z →
      4 * ((x+y+z) * (x*y+y*z+z*x)) - (x+y+z)*((x+y+z)*(x+y+z)) ≤ 9 * (x*(y*z)) := by
    intro x y z hx hy hz hxy hyz
    nlinarith [mul_nonneg hx (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 (hxy.trans hyz))), mul_nonneg (sub_nonneg.2 hyz) (mul_nonneg (sub_nonneg.2 hyz) (add_nonneg hz hy)), mul_nonneg hz (sq_nonneg (z-y)), mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 hxy), mul_nonneg (mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 hxy)) hx, mul_nonneg (mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 hyz)) (add_nonneg hz hy), mul_nonneg (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hxy)) hy, mul_nonneg (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hxy)) hx]
  have sch : 4 * ((a+b+c) * (a*b+b*c+c*a)) - (a+b+c)*((a+b+c)*(a+b+c)) ≤ 9 * (a*(b*c)) := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3
    all_goals first
      | (have := key a b c ha hb hc h1 h2; linarith)
      | (have := key a c b ha hc hb h3 h2; nlinarith [this])
      | (have := key b a c hb ha hc h1 h3; nlinarith [this])
      | (have := key b c a hb hc ha h2 h3; nlinarith [this])
      | (have := key c a b hc ha hb h3 h1; nlinarith [this])
      | (have := key c b a hc hb ha h2 h1; nlinarith [this])
  subst hsum
  nlinarith [sch]
