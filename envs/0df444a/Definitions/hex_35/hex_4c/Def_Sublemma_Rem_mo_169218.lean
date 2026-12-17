-- Prove2me | Definitions.hex_35.hex_4c.Def_Sublemma_Rem_mo_169218
-- name    : Sublemma_Rem_mo_169218
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:43.264482+00:00
-- url     : https://prove2.me/theorems/354c1757-889d-511a-bc60-2e81ec8c280d
-- title:
--   Helpers for mo:169218
-- statement:
--   Lean definitions for On the comparison of Egyptian fractions of two kinds.
--
--   Source: https://mathoverflow.net/questions/169218
-- source:
--   https://mathoverflow.net/questions/169218

import Mathlib

set_option autoImplicit false

namespace Problem

/-- S(3): positive a <= b <= c with 1/a + 1/b + 1/c = 1. -/
def S3 : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    (1 : ℚ) / t.1 + 1 / t.2.1 + 1 / t.2.2 = 1}

/-- S(4): positive a <= b <= c <= d with 1/a + 1/b + 1/c + 1/d = 1. -/
def S4 : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
    (1 : ℚ) / t.1 + 1 / t.2.1 + 1 / t.2.2.1 + 1 / t.2.2.2 = 1}

end Problem


