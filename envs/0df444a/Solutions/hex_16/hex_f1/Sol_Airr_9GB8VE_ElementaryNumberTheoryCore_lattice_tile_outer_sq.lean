-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_outer_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:00:54.231557+00:00
-- url     : https://prove2.me/submissions/05d25038-a628-4bd8-b101-dd9b04de2349

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ
theorem solution (a b x y q R2 : Int) (hq : 0 < q) (hR : 0 ≤ R2)
    (hin : a * a + b * b ≤ R2)
    (hx : -(q) ≤ 2 * x - 2 * a * q ∧ 2 * x - 2 * a * q ≤ q)
    (hy : -(q) ≤ 2 * y - 2 * b * q ∧ 2 * y - 2 * b * q ≤ q) :
    let D := 2 * (x * x + y * y) - (2 * R2 + 1) * (q * q)
    D ≤ 0 ∨ D * D ≤ 8 * R2 * (q * q) * (q * q) := by
  intro D
  by_cases h : D ≤ 0
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have hq2 : 0 < q * q := mul_pos hq hq
    set X := 2 * x - 2 * a * q with hX
    set Y := 2 * y - 2 * b * q with hY
    have hT : X * X + Y * Y ≤ 2 * (q * q) := by nlinarith
    have hT0 : 0 ≤ X * X + Y * Y := by nlinarith [mul_self_nonneg X, mul_self_nonneg Y]
    -- 2x = 2aq + X ; 2(x^2+y^2) = 2a^2q^2... use 4(x²+y²) = (2aq)²+(2bq)²+4(aqX+bqY)·... 
    have e : 2 * (2 * (x * x + y * y)) = 2 * (2 * (a * a + b * b) * (q * q)) + 4 * q * (a * X + b * Y) + (X * X + Y * Y) := by
      rw [hX, hY]; ring
    have hAB : 0 ≤ a * a + b * b := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have hP2 : (a * X + b * Y) ^ 2 ≤ (a * a + b * b) * (2 * (q * q)) := by
      have := mul_le_mul_of_nonneg_left hT hAB
      nlinarith [sq_nonneg (a * Y - b * X)]
    have hP2' : (a * X + b * Y) ^ 2 ≤ R2 * (2 * (q * q)) :=
      le_trans hP2 (mul_le_mul_of_nonneg_right hin (by positivity))
    have hD : D ≤ 2 * q * (a * X + b * Y) := by
      have : D = 2 * (x * x + y * y) - (2 * R2 + 1) * (q * q) := rfl
      nlinarith [mul_le_mul_of_nonneg_right hin hq2.le]
    have h1 : D * D ≤ (2 * q * (a * X + b * Y)) * (2 * q * (a * X + b * Y)) := by nlinarith
    have h2 : (2 * q * (a * X + b * Y)) * (2 * q * (a * X + b * Y)) = 4 * (q * q) * (a * X + b * Y) ^ 2 := by ring
    have h3 := mul_le_mul_of_nonneg_left hP2' (by positivity : (0:Int) ≤ 4 * (q * q))
    nlinarith
