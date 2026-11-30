-- Prove2me | Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
-- name    : SoberonConvexBody_EllipsoidScalar
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:54:48.639618+00:00
-- url     : https://prove2.me/theorems/a5bb3e26-bd00-56f2-b40b-44bb2f78bce0
-- title:
--   Ellipsoid Scalar
-- statement:
--   Definitions and structural lemmas for Ellipsoid Scalar, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean

import Mathlib
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.EllipsoidScalar
def positiveRoot (a b c : Real) : Real :=
  (Real.sqrt (b^2 + a*(1-c)) - b) / a
end SoberonConvexBody.EllipsoidScalar


