-- Prove2me | Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
-- name    : SoberonConvexBody_AffineBall
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:47:02.476937+00:00
-- url     : https://prove2.me/theorems/1a0ea387-6e65-4988-96ff-300e0624aa6a
-- title:
--   Affine Ball
-- statement:
--   Definitions and structural lemmas for Affine Ball, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
def ambientCharacter (I : Walsh4.Index) (x : E4) : Real :=
  ∏ i ∈ I, closedSign (x i)
def errorMatrix (e : E4 ≃ₗ[Real] E4) (i j : Fin 4) : Real :=
  e (coordinateVector j) i - if i=j then 1 else 0
def firstPolynomial (e : E4 ≃ₗ[Real] E4) (t : E4) : UnitSphere -> Real :=
  quadraticSphere 1 (fun i => -4*t i) (fun i j => 4*errorMatrix e i j)
end SoberonConvexBody.Ellipsoid


