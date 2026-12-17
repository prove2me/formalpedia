-- Prove2me | Definitions.hex_cd.hex_54.Def_Sublemma_Rem_oeis_a251743
-- name    : Sublemma_Rem_oeis_a251743
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:18:37.820481+00:00
-- url     : https://prove2.me/theorems/cd545d1e-5e18-5589-81cb-a9c69a4e40ac
-- title:
--   Helpers for oeis:a251743
-- statement:
--   Lean definitions for OEIS A251743: closed form, recurrence and generating function of the node-pair counts.
--
--   Source: https://oeis.org/A251743 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A251743 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A251743(n): Sum_{level=1..n} (2^level + binomial(2^level, 2)). -/
def a (n : ℕ) : ℕ := ∑ l ∈ Finset.Icc 1 n, (2 ^ l + Nat.choose (2 ^ l) 2)

example : a 1 = 3 ∧ a 2 = 13 ∧ a 3 = 49 ∧ a 4 = 185 := by decide

/-- The generating function of the sequence (offset 1). -/
noncomputable def G : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)

end Problem


