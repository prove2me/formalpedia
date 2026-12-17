-- Prove2me | Definitions.hex_bc.hex_4c.Def_Sublemma_Rem_mo_266525
-- name    : Sublemma_Rem_mo_266525
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:07.503141+00:00
-- url     : https://prove2.me/theorems/bc4c5278-beae-5298-9944-2aee382ba72f
-- title:
--   Helpers for mo:266525
-- statement:
--   Lean definitions for Partial sums of the hydrogen-atom Gamma-ratio series.
--
--   Source: https://mathoverflow.net/questions/266525
-- source:
--   https://mathoverflow.net/questions/266525

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `a n = 1/(n + 1/2) * (Γ(n)/Γ(n + 1/2))^2` as in the question. -/
noncomputable def a (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1 / 2) * (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) ^ 2

end Problem


