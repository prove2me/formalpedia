-- Prove2me | Definitions.hex_41.hex_18.Def_Sublemma_Rem_oeis_a301483
-- name    : Sublemma_Rem_oeis_a301483
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:40.511727+00:00
-- url     : https://prove2.me/theorems/411842fb-fa44-5f77-99a7-5eaacf49b529
-- title:
--   Helpers for oeis:a301483
-- statement:
--   Lean definitions for A301483: a(n) = floor(a(n-1)/(2^(1/3)-1)) with a(1)=1..
--
--   Source: https://oeis.org/A301483
-- source:
--   https://oeis.org/A301483

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false

namespace Problem

open PowerSeries

noncomputable def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ⌊(a (n + 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋

end Problem


