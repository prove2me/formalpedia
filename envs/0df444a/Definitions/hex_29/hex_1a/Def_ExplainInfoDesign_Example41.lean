-- Prove2me | Definitions.hex_29.hex_1a.Def_ExplainInfoDesign_Example41
-- name    : ExplainInfoDesign_Example41
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:47.48665+00:00
-- url     : https://prove2.me/theorems/291ace42-97bd-5fa3-a5d6-ea4a9744e8b2
-- title:
--   Example 4.1: a four-atom prior in the plane
-- statement:
--   **Example 4.1** (p. 21), $m=2$: $f((0,0))=f((0,0.5))=f((1,0.5))=f((1,1))=1/4$ and $u(\theta)=\mathbf 1\{\theta=(0.5,0.25)\}+\mathbf 1\{\theta=(0.5,0.75)\}$.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Example 4.1, p. 21 (PDF 22)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- The prior of Example 4.1 (p. 21), `m = 2`: `f((0,0)) = f((0,0.5)) = f((1,0.5)) = f((1,1)) = 1/4`. -/
noncomputable def ex41Prior : Measure (Fin 2 → ℝ) :=
  (1 / 4 : ENNReal) • (Measure.dirac ![0, 0] + Measure.dirac ![0, 1 / 2] +
    Measure.dirac ![1, 1 / 2] + Measure.dirac ![1, 1])

/-- The interim utility of Example 4.1 (p. 21):
`u(θ) = 1{θ = (0.5, 0.25)} + 1{θ = (0.5, 0.75)}`. -/
noncomputable def ex41Util : (Fin 2 → ℝ) → ℝ :=
  Set.indicator ({![1 / 2, 1 / 4], ![1 / 2, 3 / 4]} : Set (Fin 2 → ℝ)) 1

end ExplainInfoDesign


