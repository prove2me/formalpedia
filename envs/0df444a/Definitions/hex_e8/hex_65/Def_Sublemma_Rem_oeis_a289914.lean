-- Prove2me | Definitions.hex_e8.hex_65.Def_Sublemma_Rem_oeis_a289914
-- name    : Sublemma_Rem_oeis_a289914
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:21:32.163594+00:00
-- url     : https://prove2.me/theorems/e86550bf-7ed3-5551-8760-c5e799e38aec
-- title:
--   Helpers for oeis:a289914
-- statement:
--   Lean definitions for Increasing coefficients in Kimberling's reciprocal series.
--
--   Source: https://oeis.org/A289914
-- source:
--   https://oeis.org/A289914

import Mathlib

set_option autoImplicit false

namespace Problem

noncomputable def weight (r : ℝ) (n : ℕ) : ℚ := (round (((n : ℝ) + 1) * r) : ℤ)

noncomputable def denominator (r : ℝ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1 : ℚ)^n * weight r n

noncomputable def a (r : ℝ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (denominator r)⁻¹

end Problem


