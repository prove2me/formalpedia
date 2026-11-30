-- Prove2me | Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
-- name    : SoberonConvexBody_ShellStability
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:48:43.431644+00:00
-- url     : https://prove2.me/theorems/23480ce1-7dbc-4dda-b50f-4d9b3ca6205b
-- title:
--   Shell Stability
-- statement:
--   Definitions and structural lemmas for Shell Stability, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace ShellBounds
open SphereGeometry
end ShellBounds
end SoberonConvexBody


