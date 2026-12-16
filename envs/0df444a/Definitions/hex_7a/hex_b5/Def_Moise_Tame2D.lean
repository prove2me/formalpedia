-- Prove2me | Definitions.hex_7a.hex_b5.Def_Moise_Tame2D
-- name    : Moise_Tame2D
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:57:20.021339+00:00
-- url     : https://prove2.me/theorems/7ab514e1-e20d-571b-8f01-a943bcbb9757
-- title:
--   Tame subsets of $\mathbb{R}^2$ and accessible points
-- statement:
--   Defines tameness in the plane `Moise.IsTameInPlane` (ambiently homeomorphic to the polyhedron of a finite `EuclideanComplex 2`) and accessibility `Moise.IsAccessible` (existence of a half-open arc in $U$ ending at $p$).
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 9, Problem Set 9, p. 70 (arcwise accessible); Chapter 10.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

/-- A subset `X ⊆ ℝ²` is **tame** in `ℝ²` (Moise, Ch. 9–10) if there exists a homeomorphism
`h : ℝ² ≃ₜ ℝ²` mapping `X` onto the polyhedron of some finite `EuclideanComplex 2`. -/
def IsTameInPlane (X : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (K : EuclideanComplex 2),
    K.IsFinite ∧ h '' X = K.polyhedron

/-- A point `p ∈ ℝ²` is **accessible** from a subset `U ⊆ ℝ²` (Moise, Ch. 9) if there exists
a topological arc `α : [0, 1] → ℝ²` with `α(1) = p` and `α([0, 1)) ⊆ U`. -/
def IsAccessible (p : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ α : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2),
    Continuous α ∧ Function.Injective α ∧
    α ⟨1, by norm_num⟩ = p ∧
    ∀ t : Set.Icc (0 : ℝ) 1, t.1 < 1 → α t ∈ U

end Moise


