-- Prove2me | solution 1 for Cao2026.prop22
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:44:28.219325+00:00
-- url     : https://prove2.me/submissions/3c33232f-cb26-47e8-a295-5e959dab3893

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Theorems.hex_08.hex_75.Thm_Cao2026_trace_pow_of_charpoly
import Mathlib

namespace CaoAux

/-- Three reals with the power sums of `{1/2, a, b}` are `{1/2, a, b}`; we only record which one
is `b` and that the other two lie in `[1/2, a]`. -/
theorem three_roots (a b : ℝ) (hab : a + b = -(3/10)) (hab' : a * b = -(1/2))
    (ha : 1/2 ≤ a) (ha1 : a ≤ 1) (hb : b < -(1/2))
    (m1 m2 m3 : ℝ) (h1 : m1 + m2 + m3 = 1/5) (h2 : m1^2 + m2^2 + m3^2 = 67/50)
    (h3 : m1^3 + m2^3 + m3^3 = -(44/125)) :
    (m1 = b ∧ 1/2 ≤ m2 ∧ m2 ≤ a ∧ 1/2 ≤ m3 ∧ m3 ≤ a) ∨
    (m2 = b ∧ 1/2 ≤ m1 ∧ m1 ≤ a ∧ 1/2 ≤ m3 ∧ m3 ≤ a) ∨
    (m3 = b ∧ 1/2 ≤ m1 ∧ m1 ≤ a ∧ 1/2 ≤ m2 ∧ m2 ≤ a) := by
  have he2 : m1*m2 + m1*m3 + m2*m3 = -(13/20) := by
    linear_combination (1/2) * (m1 + m2 + m3 + 1/5) * h1 - (1/2) * h2
  have he3 : m1*m2*m3 = -(1/4) := by
    linear_combination (1/3) * h3 - (1/3) * ((m1+m2+m3)^2 + (m1+m2+m3)/5 + 1/25) * h1
      + (m1+m2+m3) * he2 - (13/20) * h1
  have key : ∀ m : ℝ, (m - m1) * (m - m2) * (m - m3) = 0 → m = 1/2 ∨ m = a ∨ m = b := by
    intro m hm
    have h0 : (m - 1/2) * ((m - a) * (m - b)) = 0 := by
      linear_combination hm + (-m^2) * hab + m^2 * h1 + m * hab' + (m/2) * hab - m * he2
        - (1/2) * hab' + he3
    rcases mul_eq_zero.mp h0 with h | h
    · left; linarith
    · rcases mul_eq_zero.mp h with h | h
      · right; left; linarith
      · right; right; linarith
  have hm1 := key m1 (by ring)
  have hm2 := key m2 (by ring)
  have hm3 := key m3 (by ring)
  rcases hm1 with h | h | h <;> rcases hm2 with h' | h' | h' <;> rcases hm3 with h'' | h'' | h'' <;>
    first
    | (exfalso; linarith)
    | (left; exact ⟨h, by linarith, by linarith, by linarith, by linarith⟩)
    | (right; left; exact ⟨h', by linarith, by linarith, by linarith, by linarith⟩)
    | (right; right; exact ⟨h'', by linarith, by linarith, by linarith, by linarith⟩)

/-- The contradiction for a pair of coordinates of the bottom eigenvector with the same sign. -/
theorem pair_contra (a b : ℝ) (hab : a + b = -(3/10)) (ha : 1/2 ≤ a) (hb : b ≤ 0)
    (hF : (a - b)^2 * (a/2 - 1/8)^2 <
      (1/2 - b)^2 * ((a - b) * (1/4 + 3*a/4) / 2 - (1/4 + 3*a/4)^2))
    (u v : ℝ)
    (hDu : (a - b) * (u*u) ≤ 1/4 + 3*a/4) (hDv : (a - b) * (v*v) ≤ 1/4 + 3*a/4)
    (hO : (1/2 - b) * (u*v) ≤ 1/8 + ((a - 1/2)/2) * (3/2 - u*u - v*v))
    (hw : 0 ≤ u*v) (hA : 1/2 ≤ u*u + v*v) : False := by
  have hm : 0 ≤ a - b := by linarith
  have hd : 0 ≤ 1/4 + 3*a/4 := by linarith
  have hk : 0 ≤ 1/2 - b := by linarith
  have hε : 0 ≤ a - 1/2 := by linarith
  have e1 : 0 ≤ ((1/4 + 3*a/4) - (a - b) * (u*u)) * ((1/4 + 3*a/4) - (a - b) * (v*v)) :=
    mul_nonneg (by linarith) (by linarith)
  have e2 : (a - b) * (1/4 + 3*a/4) / 2 - (1/4 + 3*a/4)^2 ≤ (a - b)^2 * (u*v)^2 := by
    have t := mul_nonneg (mul_nonneg hm hd) (sub_nonneg.mpr hA)
    nlinarith [e1, t]
  have e3 : (1/2 - b) * (u*v) ≤ a/2 - 1/8 := by
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hA)]
  have e4 : ((1/2 - b) * (u*v))^2 ≤ (a/2 - 1/8)^2 :=
    pow_le_pow_left₀ (mul_nonneg hk hw) e3 2
  have e5 : (1/2 - b)^2 * ((a - b) * (1/4 + 3*a/4) / 2 - (1/4 + 3*a/4)^2) ≤
      (a - b)^2 * (a/2 - 1/8)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg (1/2 - b)),
      mul_le_mul_of_nonneg_left e4 (sq_nonneg (a - b))]
  linarith

theorem triple (z0 z1 z2 z3 : ℝ) (hsum : z0 + z1 + z2 + z3 = 0)
    (hsq : z0*z0 + z1*z1 + z2*z2 + z3*z3 = 1)
    (h12 : 0 ≤ z1*z2) (h13 : 0 ≤ z1*z3) (h23 : 0 ≤ z2*z3) : 1/2 ≤ z0*z0 := by
  have hz : z0 = -(z1 + z2 + z3) := by linarith
  subst hz
  nlinarith [h12, h13, h23]

theorem diag_bound (a b lp lq x y w : ℝ) (hlp : lp ≤ a) (hlq : lq ≤ a)
    (h1 : 1/4 + x * x + y * y + w * w = 1)
    (h2 : 0 ≤ 1/4 + lp * (x * x) + lq * (y * y) + b * (w * w)) :
    (a - b) * (w * w) ≤ 1/4 + 3*a/4 := by
  have h1a : a * (x * x) + a * (y * y) + a * (w * w) = 3*a/4 := by
    linear_combination a * h1
  have t1 := mul_nonneg (sub_nonneg.mpr hlp) (mul_self_nonneg x)
  have t2 := mul_nonneg (sub_nonneg.mpr hlq) (mul_self_nonneg y)
  linarith

theorem offdiag_bound (a b lp lq x x' y y' w w' : ℝ)
    (hlp : 1/2 ≤ lp ∧ lp ≤ a) (hlq : 1/2 ≤ lq ∧ lq ≤ a)
    (h0 : 1/4 + x * x' + y * y' + w * w' = 0)
    (hi : 1/4 + x * x + y * y + w * w = 1)
    (hj : 1/4 + x' * x' + y' * y' + w' * w' = 1)
    (h2 : 0 ≤ 1/4 + lp * (x * x') + lq * (y * y') + b * (w * w')) :
    (1/2 - b) * (w * w') ≤ 1/8 + ((a - 1/2)/2) * (3/2 - w * w - w' * w') := by
  have hia : a * (x * x) + a * (y * y) + a * (w * w) = 3*a/4 := by
    linear_combination a * hi
  have hja : a * (x' * x') + a * (y' * y') + a * (w' * w') = 3*a/4 := by
    linear_combination a * hj
  have A1 := mul_nonneg (sub_nonneg.mpr hlp.1) (sq_nonneg (x - x'))
  have A2 := mul_nonneg (sub_nonneg.mpr hlp.2)
    (add_nonneg (mul_self_nonneg x) (mul_self_nonneg x'))
  have B1 := mul_nonneg (sub_nonneg.mpr hlq.1) (sq_nonneg (y - y'))
  have B2 := mul_nonneg (sub_nonneg.mpr hlq.2)
    (add_nonneg (mul_self_nonneg y) (mul_self_nonneg y'))
  linarith

/-- Sign analysis for four reals with zero sum and unit square sum. -/
theorem sign_cases (z0 z1 z2 z3 : ℝ) (hsum : z0 + z1 + z2 + z3 = 0)
    (hsq : z0*z0 + z1*z1 + z2*z2 + z3*z3 = 1)
    (c0 : 1/2 ≤ z0*z0 → False) (c1 : 1/2 ≤ z1*z1 → False)
    (c2 : 1/2 ≤ z2*z2 → False) (c3 : 1/2 ≤ z3*z3 → False)
    (c01 : 0 ≤ z0*z1 → 1/2 ≤ z0*z0 + z1*z1 → False)
    (c23 : 0 ≤ z2*z3 → 1/2 ≤ z2*z2 + z3*z3 → False)
    (c02 : 0 ≤ z0*z2 → 1/2 ≤ z0*z0 + z2*z2 → False)
    (c13 : 0 ≤ z1*z3 → 1/2 ≤ z1*z1 + z3*z3 → False)
    (c03 : 0 ≤ z0*z3 → 1/2 ≤ z0*z0 + z3*z3 → False)
    (c12 : 0 ≤ z1*z2 → 1/2 ≤ z1*z1 + z2*z2 → False) : False := by
  -- a perfect matching with both products nonnegative is impossible
  have m1 : 0 ≤ z0*z1 → 0 ≤ z2*z3 → False := by
    intro h1 h2
    rcases le_total (1/2) (z0*z0 + z1*z1) with h | h
    · exact c01 h1 h
    · exact c23 h2 (by linarith)
  have m2 : 0 ≤ z0*z2 → 0 ≤ z1*z3 → False := by
    intro h1 h2
    rcases le_total (1/2) (z0*z0 + z2*z2) with h | h
    · exact c02 h1 h
    · exact c13 h2 (by linarith)
  have m3 : 0 ≤ z0*z3 → 0 ≤ z1*z2 → False := by
    intro h1 h2
    rcases le_total (1/2) (z0*z0 + z3*z3) with h | h
    · exact c03 h1 h
    · exact c12 h2 (by linarith)
  -- three coordinates of the same sign force the fourth to be large
  have t0 : 0 ≤ z1*z2 → 0 ≤ z1*z3 → 0 ≤ z2*z3 → False := fun h1 h2 h3 =>
    c0 (triple z0 z1 z2 z3 hsum hsq h1 h2 h3)
  have t1 : 0 ≤ z0*z2 → 0 ≤ z0*z3 → 0 ≤ z2*z3 → False := fun h1 h2 h3 =>
    c1 (triple z1 z0 z2 z3 (by linarith) (by linarith) h1 h2 h3)
  have t2 : 0 ≤ z0*z1 → 0 ≤ z0*z3 → 0 ≤ z1*z3 → False := fun h1 h2 h3 =>
    c2 (triple z2 z0 z1 z3 (by linarith) (by linarith) h1 h2 h3)
  have t3 : 0 ≤ z0*z1 → 0 ≤ z0*z2 → 0 ≤ z1*z2 → False := fun h1 h2 h3 =>
    c3 (triple z3 z0 z1 z2 (by linarith) (by linarith) h1 h2 h3)
  rcases le_total 0 z0 with s0 | s0 <;> rcases le_total 0 z1 with s1 | s1 <;>
    rcases le_total 0 z2 with s2 | s2 <;> rcases le_total 0 z3 with s3 | s3
  · exact t0 (mul_nonneg s1 s2) (mul_nonneg s1 s3) (mul_nonneg s2 s3)
  · exact t3 (mul_nonneg s0 s1) (mul_nonneg s0 s2) (mul_nonneg s1 s2)
  · exact t2 (mul_nonneg s0 s1) (mul_nonneg s0 s3) (mul_nonneg s1 s3)
  · exact m1 (mul_nonneg s0 s1) (mul_nonneg_of_nonpos_of_nonpos s2 s3)
  · exact t1 (mul_nonneg s0 s2) (mul_nonneg s0 s3) (mul_nonneg s2 s3)
  · exact m2 (mul_nonneg s0 s2) (mul_nonneg_of_nonpos_of_nonpos s1 s3)
  · exact m3 (mul_nonneg s0 s3) (mul_nonneg_of_nonpos_of_nonpos s1 s2)
  · exact t0 (mul_nonneg_of_nonpos_of_nonpos s1 s2) (mul_nonneg_of_nonpos_of_nonpos s1 s3)
      (mul_nonneg_of_nonpos_of_nonpos s2 s3)
  · exact t0 (mul_nonneg s1 s2) (mul_nonneg s1 s3) (mul_nonneg s2 s3)
  · exact m3 (mul_nonneg_of_nonpos_of_nonpos s0 s3) (mul_nonneg s1 s2)
  · exact m2 (mul_nonneg_of_nonpos_of_nonpos s0 s2) (mul_nonneg s1 s3)
  · exact t1 (mul_nonneg_of_nonpos_of_nonpos s0 s2) (mul_nonneg_of_nonpos_of_nonpos s0 s3)
      (mul_nonneg_of_nonpos_of_nonpos s2 s3)
  · exact m1 (mul_nonneg_of_nonpos_of_nonpos s0 s1) (mul_nonneg s2 s3)
  · exact t2 (mul_nonneg_of_nonpos_of_nonpos s0 s1) (mul_nonneg_of_nonpos_of_nonpos s0 s3)
      (mul_nonneg_of_nonpos_of_nonpos s1 s3)
  · exact t3 (mul_nonneg_of_nonpos_of_nonpos s0 s1) (mul_nonneg_of_nonpos_of_nonpos s0 s2)
      (mul_nonneg_of_nonpos_of_nonpos s1 s2)
  · exact t0 (mul_nonneg_of_nonpos_of_nonpos s1 s2) (mul_nonneg_of_nonpos_of_nonpos s1 s3)
      (mul_nonneg_of_nonpos_of_nonpos s2 s3)

/-- The real-variable core: no orthonormal frame `(1/2, p, q, z)` can give a nonnegative matrix
`1/4 + lp p pᵀ + lq q qᵀ + b z zᵀ` when `lp, lq ∈ [1/2, a]`. -/
theorem main_real (a b : ℝ) (hab : a + b = -(3/10)) (ha : 1/2 ≤ a) (hb : b ≤ 0)
    (hF : (a - b)^2 * (a/2 - 1/8)^2 <
      (1/2 - b)^2 * ((a - b) * (1/4 + 3*a/4) / 2 - (1/4 + 3*a/4)^2))
    (lp lq : ℝ) (hlp : 1/2 ≤ lp ∧ lp ≤ a) (hlq : 1/2 ≤ lq ∧ lq ≤ a)
    (p q z : Fin 4 → ℝ)
    (hcomp : ∀ i j, 1/4 + p i * p j + q i * q j + z i * z j = if i = j then 1 else 0)
    (hnn : ∀ i j, 0 ≤ 1/4 + lp * (p i * p j) + lq * (q i * q j) + b * (z i * z j))
    (hz0 : ∑ i, z i = 0) (hz1 : ∑ i, z i * z i = 1) : False := by
  have hdiag : ∀ i, 1/4 + p i * p i + q i * q i + z i * z i = 1 := by
    intro i
    have h1 := hcomp i i
    rw [if_pos rfl] at h1
    exact h1
  have hD : ∀ i, (a - b) * (z i * z i) ≤ 1/4 + 3*a/4 := fun i =>
    diag_bound a b lp lq (p i) (q i) (z i) hlp.2 hlq.2 (hdiag i) (hnn i i)
  have hO : ∀ i j, i ≠ j →
      (1/2 - b) * (z i * z j) ≤ 1/8 + ((a - 1/2)/2) * (3/2 - z i * z i - z j * z j) := by
    intro i j hij
    have h0 := hcomp i j
    rw [if_neg hij] at h0
    exact offdiag_bound a b lp lq (p i) (p j) (q i) (q j) (z i) (z j) hlp hlq h0 (hdiag i)
      (hdiag j) (hnn i j)
  have hz0' : z 0 + z 1 + z 2 + z 3 = 0 := by
    rw [← hz0, Fin.sum_univ_four]
  have hz1' : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 = 1 := by
    rw [← hz1, Fin.sum_univ_four]
  have hmpos : 0 ≤ a - b := by linarith
  have C1 : ∀ i, 1/2 ≤ z i * z i → False := by
    intro i hi
    have h := hD i
    have t := mul_nonneg hmpos (sub_nonneg.mpr hi)
    linarith
  have C2 : ∀ i j, i ≠ j → 0 ≤ z i * z j → 1/2 ≤ z i * z i + z j * z j → False := by
    intro i j hij hw hA
    exact pair_contra a b hab ha hb hF (z i) (z j) (hD i) (hD j) (hO i j hij) hw hA
  exact sign_cases (z 0) (z 1) (z 2) (z 3) hz0' hz1' (C1 0) (C1 1) (C1 2) (C1 3)
    (C2 0 1 (by decide)) (C2 2 3 (by decide)) (C2 0 2 (by decide)) (C2 1 3 (by decide))
    (C2 0 3 (by decide)) (C2 1 2 (by decide))

/-- From spectral data to the real-variable core. -/
theorem final (a b : ℝ) (hab : a + b = -(3/10)) (ha : 1/2 ≤ a) (ha1 : a < 1) (hb : b ≤ 0)
    (hF : (a - b)^2 * (a/2 - 1/8)^2 <
      (1/2 - b)^2 * ((a - b) * (1/4 + 3*a/4) / 2 - (1/4 + 3*a/4)^2))
    (S U : Matrix (Fin 4) (Fin 4) ℝ) (lam : Fin 4 → ℝ)
    (hnn : ∀ i j, 0 ≤ S i j)
    (hentry : ∀ i j, S i j = ∑ k, lam k * (U i k * U j k))
    (hcompl : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (horth : ∀ k, ∑ i, U i k * U i k = 1)
    (hc : ∀ k, (lam k - 1) * ∑ i, U i k = 0)
    (hcsum : ∀ j, ∑ k, (∑ i, U i k) * U j k = 1)
    (k1 kb kp kq : Fin 4) (hsum : ∀ f : Fin 4 → ℝ, ∑ k, f k = f k1 + f kb + f kp + f kq)
    (h1 : lam k1 = 1) (hlb : lam kb = b)
    (hp : 1/2 ≤ lam kp ∧ lam kp ≤ a) (hq : 1/2 ≤ lam kq ∧ lam kq ≤ a) : False := by
  have cb : ∑ i, U i kb = 0 := by
    have h := hc kb
    rw [hlb] at h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact h
  have cp : ∑ i, U i kp = 0 := by
    rcases mul_eq_zero.mp (hc kp) with h | h
    · linarith [hp.2]
    · exact h
  have cq : ∑ i, U i kq = 0 := by
    rcases mul_eq_zero.mp (hc kq) with h | h
    · linarith [hq.2]
    · exact h
  have hck : ∀ j, (∑ i, U i k1) * U j k1 = 1 := by
    intro j
    have h := hcsum j
    have h' := hsum (fun k => (∑ i, U i k) * U j k)
    rw [cb, cp, cq] at h'
    linarith
  have hcne : (∑ i, U i k1) ≠ 0 := by
    intro h0
    have h := hck 0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  have hconst : ∀ i j, U i k1 = U j k1 := by
    intro i j
    exact mul_left_cancel₀ hcne ((hck i).trans (hck j).symm)
  have hquarter : ∀ i j, U i k1 * U j k1 = 1/4 := by
    intro i j
    have h4 := horth k1
    rw [Fin.sum_univ_four, hconst 0 i, hconst 1 i, hconst 2 i, hconst 3 i] at h4
    rw [hconst j i]
    linarith
  apply main_real a b hab ha hb hF (lam kp) (lam kq) hp hq
    (fun i => U i kp) (fun i => U i kq) (fun i => U i kb)
  · intro i j
    have h := hsum (fun k => U i k * U j k)
    have h' := hcompl i j
    have hq4 := hquarter i j
    show 1/4 + U i kp * U j kp + U i kq * U j kq + U i kb * U j kb = if i = j then 1 else 0
    linarith
  · intro i j
    have h := hsum (fun k => lam k * (U i k * U j k))
    have h' := hentry i j
    have h0 := hnn i j
    have hq4 := hquarter i j
    rw [h1, hlb] at h
    show 0 ≤ 1/4 + lam kp * (U i kp * U j kp) + lam kq * (U i kq * U j kq) + b * (U i kb * U j kb)
    linarith
  · exact cb
  · exact horth kb

end CaoAux

open Cao2026

open Polynomial Matrix in
theorem solution (S : Matrix (Fin 4) (Fin 4) ℝ) (hDS : S ∈ doublyStochastic ℝ (Fin 4))
    (hsym : S.IsSymm) :
    ¬ (S.trace = 6 / 5 ∧ (S ^ 2).trace = 117 / 50 ∧ (S ^ 3).trace = 81 / 125) := by
  rintro ⟨ht1, ht2, ht3⟩
  -- the constants
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt 209 := ⟨_, rfl⟩
  have hrr : r * r = 209 := by rw [hr]; exact Real.mul_self_sqrt (by norm_num)
  have hr1 : (14.42 : ℝ) < r := by
    rw [hr]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr2 : r < 15 := by
    rw [hr, Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (r - 3) / 20 := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = (-r - 3) / 20 := ⟨_, rfl⟩
  have hab : a + b = -(3/10) := by rw [ha_def, hb_def]; ring
  have hab' : a * b = -(1/2) := by
    rw [ha_def, hb_def]; linear_combination (-1/400 : ℝ) * hrr
  have ha : 1/2 ≤ a := by rw [ha_def]; linarith
  have ha1 : a < 1 := by rw [ha_def]; linarith
  have hb : b < -(1/2) := by rw [hb_def]; linarith
  have hF : (a - b)^2 * (a/2 - 1/8)^2 <
      (1/2 - b)^2 * ((a - b) * (1/4 + 3*a/4) / 2 - (1/4 + 3*a/4)^2) := by
    have e : (1/2 - b)^2 * ((a - b) * (1/4 + 3*a/4) / 2 - (1/4 + 3*a/4)^2)
        - (a - b)^2 * (a/2 - 1/8)^2 = (7293 * r - 105149) / 320000 := by
      rw [ha_def, hb_def]
      linear_combination (-13*r^2/2560000 + 39*r/320000 - 3927/2560000) * hrr
    linarith
  -- spectral data
  have hH : S.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin 4 → ℝ, lam = hH.eigenvalues := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 4) (Fin 4) ℝ,
      U = (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) := ⟨_, rfl⟩
  have hUU : U * star U = 1 := by
    rw [hU]; exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hUU' : star U * U = 1 := by
    rw [hU]; exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hentry : ∀ i j, S i j = ∑ k, lam k * (U i k * U j k) := by
    intro i j
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h2 := congrFun (congrFun h i) j
    rw [h2, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, hU, hlam]
    simp [Matrix.star_apply]
    ring
  have hcompl : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hUU i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [Matrix.star_apply] using h
  have horth : ∀ k, ∑ i, U i k * U i k = 1 := by
    intro k
    have h := congrFun (congrFun hUU' k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simpa [Matrix.star_apply] using h
  have hnn : ∀ i j, 0 ≤ S i j := fun i j => nonneg_of_mem_doublyStochastic hDS
  have hcol : ∀ j, ∑ i, S i j = 1 := fun j => sum_col_of_mem_doublyStochastic hDS j
  have heig : ∀ j k, ∑ i, S j i * U i k = lam k * U j k := by
    intro j k
    have h0 := congrFun (hH.mulVec_eigenvectorBasis k) j
    rw [hU, hlam]
    simpa [Matrix.mulVec, dotProduct] using h0
  have hc : ∀ k, (lam k - 1) * ∑ i, U i k = 0 := by
    intro k
    have h : ∑ j, ∑ i, S j i * U i k = ∑ j, lam k * U j k :=
      Finset.sum_congr rfl (fun j _ => heig j k)
    rw [Finset.sum_comm] at h
    simp_rw [← Finset.sum_mul, hcol, one_mul] at h
    rw [← Finset.mul_sum] at h
    linear_combination -h
  have hcsum : ∀ j, ∑ k, (∑ i, U i k) * U j k = 1 := by
    intro j
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hcompl]
    simp
  -- power sums of the eigenvalues
  have hch : S.charpoly = ∏ i, (X - C (lam i)) := by
    have h := hH.charpoly_eq
    rw [hlam]
    simpa using h
  have hp1 : lam 0 + lam 1 + lam 2 + lam 3 = 6/5 := by
    have h := trace_pow_of_charpoly hsym hch 1
    rw [pow_one, ht1, Fin.sum_univ_four] at h
    simp only [pow_one] at h
    linarith
  have hp2 : lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 + lam 3 ^ 2 = 117/50 := by
    have h := trace_pow_of_charpoly hsym hch 2
    rw [ht2, Fin.sum_univ_four] at h
    linarith
  have hp3 : lam 0 ^ 3 + lam 1 ^ 3 + lam 2 ^ 3 + lam 3 ^ 3 = 81/125 := by
    have h := trace_pow_of_charpoly hsym hch 3
    rw [ht3, Fin.sum_univ_four] at h
    linarith
  -- an eigenvalue equal to 1
  have hex : ∃ k1, lam k1 = 1 := by
    by_contra hne
    push Not at hne
    have hzero : ∀ k, ∑ i, U i k = 0 := by
      intro k
      rcases mul_eq_zero.mp (hc k) with h | h
      · exact absurd (sub_eq_zero.mp h) (hne k)
      · exact h
    have h := hcsum 0
    simp_rw [hzero, zero_mul] at h
    simp at h
  obtain ⟨k1, hk1⟩ := hex
  fin_cases k1
  · change lam 0 = 1 at hk1
    rcases CaoAux.three_roots a b hab hab' ha ha1.le hb (lam 1) (lam 2) (lam 3)
      (by linarith) (by rw [hk1] at hp2; linarith) (by rw [hk1] at hp3; linarith) with h | h | h
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        0 1 2 3 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        0 2 1 3 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        0 3 1 2 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
  · change lam 1 = 1 at hk1
    rcases CaoAux.three_roots a b hab hab' ha ha1.le hb (lam 0) (lam 2) (lam 3)
      (by linarith) (by rw [hk1] at hp2; linarith) (by rw [hk1] at hp3; linarith) with h | h | h
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        1 0 2 3 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        1 2 0 3 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        1 3 0 2 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
  · change lam 2 = 1 at hk1
    rcases CaoAux.three_roots a b hab hab' ha ha1.le hb (lam 0) (lam 1) (lam 3)
      (by linarith) (by rw [hk1] at hp2; linarith) (by rw [hk1] at hp3; linarith) with h | h | h
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        2 0 1 3 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        2 1 0 3 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        2 3 0 1 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
  · change lam 3 = 1 at hk1
    rcases CaoAux.three_roots a b hab hab' ha ha1.le hb (lam 0) (lam 1) (lam 2)
      (by linarith) (by rw [hk1] at hp2; linarith) (by rw [hk1] at hp3; linarith) with h | h | h
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        3 0 1 2 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        3 1 0 2 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
    · exact CaoAux.final a b hab ha ha1 (by linarith) hF S U lam hnn hentry hcompl horth hc hcsum
        3 2 0 1 (by intro f; rw [Fin.sum_univ_four]; try ring) hk1 h.1
        ⟨h.2.1, h.2.2.1⟩ ⟨h.2.2.2.1, h.2.2.2.2⟩
