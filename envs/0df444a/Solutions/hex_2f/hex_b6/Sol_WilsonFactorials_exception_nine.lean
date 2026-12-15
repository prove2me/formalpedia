-- Prove2me | solution 1 for WilsonFactorials.exception_nine
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:42.561656+00:00
-- url     : https://prove2.me/submissions/7a97c6bc-faab-4361-9c38-10d8a2b3d3e5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

theorem solution : doubleFactorial 8 % 9 = 6 := by
  decide
