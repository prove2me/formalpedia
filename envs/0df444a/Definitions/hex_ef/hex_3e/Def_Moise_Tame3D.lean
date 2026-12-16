-- Prove2me | Definitions.hex_ef.hex_3e.Def_Moise_Tame3D
-- name    : Moise_Tame3D
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:16:21.266185+00:00
-- url     : https://prove2.me/theorems/ef3e81c7-36f5-5b1d-80b6-5b92be0c7532
-- title:
--   Tame Subset of R^3
-- statement:
--   A subset $X \subseteq \mathbb{R}^3$ is tame in $\mathbb{R}^3$ (`Moise.IsTameInSpace X`) if there exist a self-homeomorphism $h : \mathbb{R}^3 \simeq_t \mathbb{R}^3$ and a finite `EuclideanComplex 3` $K$ such that $h(X) = |K|$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 10 & Ch. 17-20

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

/-- A subset `X ⊆ ℝ³` is **tame** in `ℝ³` (Moise, Ch. 10 & 17–20) if there exists a
homeomorphism `h : ℝ³ ≃ₜ ℝ³` mapping `X` onto the polyhedron of some finite
`EuclideanComplex 3`. -/
def IsTameInSpace (X : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (K : EuclideanComplex 3),
    K.IsFinite ∧ h '' X = K.polyhedron

end Moise


