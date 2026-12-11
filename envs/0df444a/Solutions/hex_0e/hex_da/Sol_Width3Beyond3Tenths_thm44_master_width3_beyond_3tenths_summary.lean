-- Prove2me | solution 1 for Width3Beyond3Tenths.thm44_master_width3_beyond_3tenths_summary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:31:48.837368+00:00
-- url     : https://prove2.me/submissions/9f134aaf-9631-43c8-ac27-58847f1dab1f

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution :
    (15221 : Int) * 10 > 3 * 50000 ∧
    p9Hom 15221 50000 < 0 ∧
    p9Hom 3045 10000 > 0 ∧
    sumArea64 (qtreeLeaves s5Tree) = 4096 ∧
    (∀ x y : Nat, x < 64 → y < 64 → countCovering x y (qtreeLeaves s5Tree) = 1) ∧
    5 * (3045 : Int) * 3045 + 5 * 3045 * 10000 < 2 * 10000 * 10000 ∧
    2 * (10000 : Int) * 10000 - 5 * 3045 * 10000 - 5 * 3045 * 3045 > 0 := by
  have h : ∀ x, x < 64 → ∀ y, y < 64 → countCovering x y (qtreeLeaves s5Tree) = 1 := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun x y hx hy => h x hx y hy, by decide +kernel, by decide +kernel⟩
