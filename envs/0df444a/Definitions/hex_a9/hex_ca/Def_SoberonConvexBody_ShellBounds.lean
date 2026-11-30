-- Prove2me | Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
-- name    : SoberonConvexBody_ShellBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:45:31.511263+00:00
-- url     : https://prove2.me/theorems/a9caeadf-9f21-5add-987f-01c5f1727f81
-- title:
--   Shell Bounds
-- statement:
--   Definitions and structural lemmas for Shell Bounds, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace ShellBounds
open SphereGeometry
abbrev Radius := Set.Ioi (0 : Real)
abbrev PolarSpace := UnitSphere × Radius
def polarVolume : Measure PolarSpace := sphereVolume.prod (Measure.volumeIoiPow 3)
def ambientPolar (p : PolarSpace) : E4 := (p.2 : Real) • (p.1 : E4)
def radialBand (a b : Real) : Set Radius :=
  {r | a < (r : Real)^4 ∧ (r : Real)^4 ≤ b}
def shellStrips (a b : Real) (q : Fin 4 -> E4) (h : Real) : Set E4 :=
  {x | a < norm x ^ 4 ∧ norm x ^ 4 ≤ b ∧
    ∃ i : Fin 4, |inner Real (direction x) (q i)| ≤ h}
end ShellBounds
end SoberonConvexBody


