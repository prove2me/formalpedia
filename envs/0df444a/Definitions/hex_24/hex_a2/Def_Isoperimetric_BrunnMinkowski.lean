-- Prove2me | Definitions.hex_24.hex_a2.Def_Isoperimetric_BrunnMinkowski
-- name    : Isoperimetric_BrunnMinkowski
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T18:15:04.207754+00:00
-- url     : https://prove2.me/theorems/24a23e97-a950-5410-9575-be5da6de43d6
-- title:
--   Brunn Minkowski
-- statement:
--   Definitions and structural lemmas for Brunn Minkowski, from Jonathan Ho (hojonathanho/isoperimetric; see pinned Apache-2.0 LICENSE and source headers)'s pinned Euclidean Isoperimetric Inequality via Prékopa-Leindler and Brunn-Minkowski development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/BrunnMinkowski.lean

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise


