-- Prove2me | Definitions.hex_fc.hex_05.Def_Mavis_Probe_MathlibTargeted
-- name    : Mavis_Probe_MathlibTargeted
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:35:47.315475+00:00
-- url     : https://prove2.me/theorems/fc059ee1-90ed-5a78-952a-2235f6e9e2d4
-- title:
--   Probe: targeted Mathlib imports
-- statement:
--   Platform probe: determines whether Mathlib is in scope by default and which Mathlib namespace opens resolve in the card environment.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
open MeasureTheory Set Filter Finset BigOperators
example : ℝ := 0


