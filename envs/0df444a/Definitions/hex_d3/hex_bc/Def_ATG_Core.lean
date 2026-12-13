-- Prove2me | Definitions.hex_d3.hex_bc.Def_ATG_Core
-- name    : ATG_Core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-12T23:30:55.643432+00:00
-- url     : https://prove2.me/theorems/d3bcc130-e6df-5260-833a-0f4d7c8fd2b9
-- title:
--   Arithmetic tensor geometry: core definitions
-- statement:
--   Core definitions for arithmetic tensor geometry: the auxiliary Euclidean plane E2; the binary logarithm log2; the Frobenius (entrywise Euclidean) norm of a real matrix; and the half-perimeter Delta of the convex hull of a finite point set (distance on a segment, zero on a point, degree-one homogeneous under dilation). The half-perimeter is a campaign-seed abstraction of the paper's convex-hull half-perimeter.
-- source:
--   https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex

import Mathlib

namespace ATG

open Matrix BigOperators Filter Topology

/-- The auxiliary Euclidean plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Binary logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Frobenius (entrywise Euclidean) norm of a real matrix. -/
noncomputable def frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)

/-- Half-perimeter of the convex hull of a finite point set (campaign-seed abstraction):
the distance on a segment, zero on a point, homogeneous of degree one under dilation. -/
structure HalfPerimeter where
  Δ : Finset E2 → ℝ
  segment : ∀ x y : E2, Δ {x, y} = ‖x - y‖
  point : ∀ x : E2, Δ {x} = 0
  dilation : ∀ (t : ℝ) (s : Finset E2), 0 ≤ t → Δ (s.image (fun x => t • x)) = t * Δ s

end ATG


