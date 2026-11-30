-- Prove2me | Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
-- name    : SoberonConvexBody_SphereQuadratic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:07:40.846145+00:00
-- url     : https://prove2.me/theorems/eb4b160b-463b-5338-8c65-e850dd422bd7
-- title:
--   Sphere Quadratic
-- statement:
--   Definitions and structural lemmas for Sphere Quadratic, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def signZ (b : Bool) : Int := if b then 1 else -1
def characterZ (I : Finset (Fin 4)) (s : SignQuad) : Int :=
  ∏ i ∈ I, signZ (quadPattern s i)
def quadraticSphere (a : Real) (b : Fin 4 -> Real) (m : Fin 4 -> Fin 4 -> Real)
    (u : UnitSphere) : Real :=
  a + ∑ i : Fin 4, b i * (u : V) i +
    ∑ i : Fin 4, ∑ j : Fin 4, m i j * ((u : V) i * (u : V) j)
end SoberonConvexBody.SphereGeometry


