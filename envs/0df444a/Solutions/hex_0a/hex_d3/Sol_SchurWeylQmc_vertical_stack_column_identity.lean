-- Prove2me | solution 1 for SchurWeylQmc.vertical_stack_column_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:07:04.60243+00:00
-- url     : https://prove2.me/submissions/cd3e6e64-35c7-4d1e-82fe-7b330748fdb9

import Mathlib.Tactic

theorem solution (u v : Int) :
    (u + v) * (u + v - 1) - u * (u - 1) - v * (v - 1) = 2 * u * v := by ring
