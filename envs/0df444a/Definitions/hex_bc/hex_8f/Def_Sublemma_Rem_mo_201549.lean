-- Prove2me | Definitions.hex_bc.hex_8f.Def_Sublemma_Rem_mo_201549
-- name    : Sublemma_Rem_mo_201549
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:48.094063+00:00
-- url     : https://prove2.me/theorems/bc8f744e-8fdd-55c5-920e-fb86be55b2ad
-- title:
--   Helpers for mo:201549
-- statement:
--   Lean definitions for When two Dedekind sums are equal.
--
--   Source: https://mathoverflow.net/questions/201549
-- source:
--   https://mathoverflow.net/questions/201549

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The classical Dedekind sum `s(h,k)` over the rationals. -/
def dedekind (h k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Ico 1 k, ((r : ℚ) / k) * ((h * r : ℚ) / k - (⌊(h * r : ℚ) / k⌋ : ℚ) - 1 / 2)

example : dedekind 1 5 = 1 / 5 := by decide +kernel

end Problem


