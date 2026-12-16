-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a263326
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:06.09113+00:00
-- url     : https://prove2.me/submissions/f79cd868-2768-4f92-814f-74829ac344f5

import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Definitions.hex_38.hex_22.Def_Sublemma_Defs_oeis_a263326

set_option autoImplicit false

open Sublemma.Defs.oeis_a263326
open Problem

theorem solution : ¬ (∀ k s : ℕ, 0 < k → 0 < s →
    Set.InjOn (fun n : ℕ => Int.fract (shiftedDivisorSum k s n)) (Set.Ioi 0) ∧
    ∀ n : ℕ, 0 < n → Int.fract (shiftedDivisorSum k s n) ≠ 0) := by
  intro h
  have eq : shiftedDivisorSum 31 1 5 = shiftedDivisorSum 31 1 1829 := by
    unfold shiftedDivisorSum
    rw [show Nat.divisors 5 = {1, 5} by decide,
      show Nat.divisors 1829 = {1, 31, 59, 1829} by decide +kernel]
    norm_num
  exact (by decide : (5 : ℕ) ≠ 1829)
    ((h 31 1 (by decide) (by decide)).1 (by norm_num) (by norm_num) (congrArg Int.fract eq))
