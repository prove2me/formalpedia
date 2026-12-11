-- Prove2me | solution 1 for DualChowExtensions.non_diamond_rigidity_rank4_paving_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:10:35.537405+00:00
-- url     : https://prove2.me/submissions/eec53180-fc39-4bf7-a1d6-e801bfbe62e2

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Mathlib.Tactic.NormNum

open DualChowExtensions

theorem solution :
    let n : Nat := 134
    let a1 : Int := n
    let a2 : Int := (n * (n - 1)) / 2
    let a12 : Int := 2 * a2
    let c3 : Int := (n * (n - 1) * (n - 2)) / 6
    let a3_1   : Int := c3 - 26 * (4 - 1) - 5 * (20 - 1)
    let a13_1  : Int := 3 * c3 - 26 * (12 - 4) - 5 * (60 - 6)
    let a23_1  : Int := 3 * c3 - 26 * (12 - 6) - 5 * (60 - 15)
    let a123_1 : Int := 6 * c3 - 26 * (24 - 12) - 5 * (120 - 30)
    let a3_2   : Int := c3 - 19 * (10 - 1)
    let a13_2  : Int := 3 * c3 - 19 * (30 - 5)
    let a23_2  : Int := 3 * c3 - 19 * (30 - 10)
    let a123_2 : Int := 6 * c3 - 19 * (60 - 20)
    let b2   := a2 - 1
    let b3_1 := a3_1 - 1
    let b3_2 := a3_2 - 1
    let b13_1 := a13_1 - a1 - a3_1 + 1
    let b13_2 := a13_2 - a1 - a3_2 + 1
    let b23_1 := a23_1 - a2 - a3_1 + 1
    let b23_2 := a23_2 - a2 - a3_2 + 1
    let b123_1 := a123_1 - a12 - a13_1 - a23_1 + a1 + a2 + a3_1 - 1
    let b123_2 := a123_2 - a12 - a13_2 - a23_2 + a1 + a2 + a3_2 - 1
    26 * 4 + 5 * 6 ≤ 134
    ∧ 19 * 5 ≤ 134
    ∧ b123_1 = b123_2
    ∧ b13_1 + b23_1 = b13_2 + b23_2
    ∧ (b2 + b3_1 + b13_1 + b23_1) - (b2 + b3_2 + b13_2 + b23_2) = -2 := by
  intro n a1 a2 a12 c3 a3_1 a13_1 a23_1 a123_1 a3_2 a13_2 a23_2 a123_2 b2 b3_1 b3_2 b13_1 b13_2 b23_1 b23_2 b123_1 b123_2
  decide
