-- Prove2me | Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
-- name    : SoberonConvexBody_EllipsoidExpansion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:10:44.899143+00:00
-- url     : https://prove2.me/theorems/48bdc847-fd75-5a9b-96f7-ae7178ed0142
-- title:
--   Ellipsoid Expansion
-- statement:
--   Definitions and structural lemmas for Ellipsoid Expansion, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
def coeffA (e : E4 ≃ₗ[Real] E4) (u : UnitSphere) : Real := norm (e.symm (u : E4))^2
def coeffB (e : E4 ≃ₗ[Real] E4) (t : E4) (u : UnitSphere) : Real :=
  inner Real (e.symm (u : E4)) (e.symm t)
def coeffC (e : E4 ≃ₗ[Real] E4) (t : E4) : Real := norm (e.symm t)^2
def radius (e : E4 ≃ₗ[Real] E4) (t : E4) (u : UnitSphere) : Real :=
  EllipsoidScalar.positiveRoot (coeffA e u) (coeffB e t u) (coeffC e t)
def region (e : E4 ≃ₗ[Real] E4) (t : E4) : Set E4 :=
  {y | norm (e.symm (y+t)) ≤ 1}
end SoberonConvexBody.Ellipsoid


