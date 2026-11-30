-- Prove2me | Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
-- name    : SoberonConvexBody_SphereBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:02:29.829255+00:00
-- url     : https://prove2.me/theorems/f12ebb15-23f5-54d5-ac79-efbdac149c90
-- title:
--   Sphere Bounds
-- statement:
--   Definitions and structural lemmas for Sphere Bounds, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
def coordinateBox (i : Fin 4) (h : Real) : Set V :=
  {x | forall j, |x j| ≤ if j = i then h else 1}
def coordinateStrip (i : Fin 4) (h : Real) : Set UnitSphere :=
  {u | |(u : V) i| ≤ h}
def frameStrips (q : Fin 4 -> V) (h : Real) : Set UnitSphere :=
  ⋃ i : Fin 4, {u : UnitSphere | |inner Real (u : V) (q i)| ≤ h}
end SoberonConvexBody.SphereGeometry


