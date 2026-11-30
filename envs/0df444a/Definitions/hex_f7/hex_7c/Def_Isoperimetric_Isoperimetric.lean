-- Prove2me | Definitions.hex_f7.hex_7c.Def_Isoperimetric_Isoperimetric
-- name    : Isoperimetric_Isoperimetric
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T18:15:28.238113+00:00
-- url     : https://prove2.me/theorems/f77cafde-f8af-41a5-abd4-c2e4e700fc5f
-- title:
--   Isoperimetric
-- statement:
--   Definitions and structural lemmas for Isoperimetric, from Jonathan Ho (hojonathanho/isoperimetric; see pinned Apache-2.0 LICENSE and source headers)'s pinned Euclidean Isoperimetric Inequality via Prékopa-Leindler and Brunn-Minkowski development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Isoperimetric.lean

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_24.hex_a2.Def_Isoperimetric_BrunnMinkowski
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise


