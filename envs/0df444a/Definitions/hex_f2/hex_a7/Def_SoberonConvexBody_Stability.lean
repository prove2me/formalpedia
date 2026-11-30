-- Prove2me | Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
-- name    : SoberonConvexBody_Stability
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:47:58.260251+00:00
-- url     : https://prove2.me/theorems/f2a7e1d7-d56b-59b1-802e-368f25ccf490
-- title:
--   Stability
-- statement:
--   Definitions and structural lemmas for Stability, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Stability.lean

import Mathlib
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
end SoberonConvexBody


