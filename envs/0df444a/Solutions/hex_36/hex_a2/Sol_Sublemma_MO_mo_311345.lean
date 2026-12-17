-- Prove2me | solution 1 for Sublemma.MO.mo_311345
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:17.810488+00:00
-- url     : https://prove2.me/submissions/487813cf-96ae-4b9a-b144-4c06fd4a082a

import Mathlib
import Definitions.hex_1e.hex_2b.Def_Sublemma_Rem_mo_311345

set_option autoImplicit false

open Problem
open Polynomial

-- Problem: mo-311345 (statement written in this run, statements/mo-311345.lean)
-- Credit: @julianibarz

theorem solution :
    P 0 = 1 ∧ P 1 = X ∧ P 2 = X ^ 2 + 2 ∧ P 3 = X ^ 3 + 3 * X ∧
    P 4 = X ^ 4 + 4 * X ^ 2 + 6 ∧ P 5 = X ^ 5 + 5 * X ^ 3 + 10 * X ∧
    P 6 = X ^ 6 + 6 * X ^ 4 + 15 * X ^ 2 + 20 := by
  norm_num [Problem.P, Finset.sum_range_succ, Nat.choose]
