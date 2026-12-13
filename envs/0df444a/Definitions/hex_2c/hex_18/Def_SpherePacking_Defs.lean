-- Prove2me | Definitions.hex_2c.hex_18.Def_SpherePacking_Defs
-- name    : SpherePacking_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-13T01:32:31.667991+00:00
-- url     : https://prove2.me/theorems/2c1847db-e3a2-54b9-bd2b-6636934b9276
-- title:
--   Sphere packing density (source verbatim)
-- statement:
--   Transplanted verbatim from the source: IsSpherePacking n C (centers of radius-1 balls with pairwise distance >= 2), upperDensity n C (the Filter.limsup as R->infty of the Lebesgue-volume fraction of the union of unit balls intersected with B(0,R)), and spherePackingDensity n (the sSup of upperDensity over all packings, a real in [0,1]).
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wp-sphere-packing.lean

import Mathlib

namespace SpherePacking

open MeasureTheory

/-- Centers of radius-`1` balls with pairwise disjoint interiors. -/
def IsSpherePacking (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

/-- Upper density of the radius-`1` balls centered at `C`. -/
noncomputable def upperDensity (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Filter.limsup (fun R : ℝ =>
    (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal) Filter.atTop

/-- Maximal upper density of an equal-ball packing in dimension `n`. -/
noncomputable def spherePackingDensity (n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin n)),
    IsSpherePacking n C ∧ d = upperDensity n C }

end SpherePacking


