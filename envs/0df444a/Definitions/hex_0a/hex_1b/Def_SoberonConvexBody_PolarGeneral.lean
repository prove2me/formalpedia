-- Prove2me | Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
-- name    : SoberonConvexBody_PolarGeneral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:43:24.241602+00:00
-- url     : https://prove2.me/theorems/0a1b37c1-0e52-53c7-b0a4-e8d4107622e3
-- title:
--   Polar General
-- statement:
--   Definitions and structural lemmas for Polar General, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/PolarGeneral.lean

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
end SoberonConvexBody


