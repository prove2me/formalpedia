-- Prove2me | solution 2 for NoncommutativeTraceGeometry.kubo_ando_carlson_lower_third_loewner
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:22:26.54599+00:00
-- url     : https://prove2.me/submissions/ee2e7335-0ea2-4ee4-8ba2-9cf72c28c76e

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_d9.hex_45.Thm_NoncommutativeTraceGeometry_pow4_nonneg
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution
    (x G L M : Int) (hx : 0 ≤ x) (hGL : G ≤ L) (hCarlson : 3 * L ≤ M + 2 * G) :
    x * (10080 + 5040 + 2520 * x ^ 2 + 210 * x ^ 4 + 7 * x ^ 6)
      - 3 * (5040 * x + 840 * x ^ 3 + 42 * x ^ 5 + x ^ 7)
      = 4 * x ^ 5 * (21 + x ^ 2) ∧
    0 ≤ 4 * x ^ 5 * (21 + x ^ 2) ∧
    2 * (L - G) ≤ M - L ∧
    0 ≤ M - L := by
  have hid :
      x * (10080 + 5040 + 2520 * x ^ 2 + 210 * x ^ 4 + 7 * x ^ 6)
        - 3 * (5040 * x + 840 * x ^ 3 + 42 * x ^ 5 + x ^ 7)
        = 4 * x ^ 5 * (21 + x ^ 2) := by
    grind
  have hx5 : 0 ≤ x ^ 5 := by
    have h4 : 0 ≤ x ^ 4 := pow4_nonneg x
    have : x ^ 5 = x * x ^ 4 := by grind
    rw [this]; exact Int.mul_nonneg hx h4
  have h21 : 0 ≤ 21 + x ^ 2 := by
    have := sq_nonneg x
    omega
  have hpos : 0 ≤ 4 * x ^ 5 * (21 + x ^ 2) := by
    have hp : 0 ≤ x ^ 5 * (21 + x ^ 2) := Int.mul_nonneg hx5 h21
    have : 4 * x ^ 5 * (21 + x ^ 2) = 4 * (x ^ 5 * (21 + x ^ 2)) := by grind
    omega
  exact ⟨hid, hpos, by omega, by omega⟩
