-- Prove2me | Definitions.hex_ca.hex_ac.Def_SmoothPoincareSource_core
-- name    : SmoothPoincareSource_core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-07T12:55:51.375994+00:00
-- url     : https://prove2.me/theorems/caac444b-fee7-5cfb-a911-9307fa81a9ca
-- title:
--   Smooth Poincare and exotic four-sphere predicates
-- statement:
--   Defines the dimension-$n$ smooth Poincare assertion, the predicate that a smooth 4-manifold is homeomorphic but not diffeomorphic to the standard unit $S^4$, and the corresponding existential predicate.
-- source:
--   OpenAI/math, `lean/OAI/Geometry/SmoothPoincare.lean` and imported definitions in `lean/OAI/Yamabe/FourSphere.lean`, https://github.com/openai/math/tree/main/lean/OAI

import Mathlib.Geometry.Manifold.PoincareConjecture

universe u

open scoped Manifold ContDiff ContinuousMap
open Metric

namespace SmoothPoincareSource

local notation "Coord4" => EuclideanSpace ℝ (Fin 4)
local notation "Sphere4" => sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- The dimension-`n` smooth Poincare assertion with the quantifiers and hypotheses
used in `OAI/Geometry/SmoothPoincare.lean`. -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- A smooth four-manifold homeomorphic to, but not diffeomorphic with, the standard unit sphere. -/
def ExoticFourSphere (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X] : Prop :=
  IsManifold (𝓡 4) ∞ X ∧
    Nonempty (X ≃ₜ Sphere4) ∧
    ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)

/-- Existence of an exotic smooth structure on the topological four-sphere. -/
def ExoticFourSphereExists : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace Coord4 X), ExoticFourSphere X

end SmoothPoincareSource


