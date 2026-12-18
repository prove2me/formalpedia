-- Prove2me | Definitions.hex_f8.hex_7b.Def_ExplainInfoDesign_Example21
-- name    : ExplainInfoDesign_Example21
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:44.989073+00:00
-- url     : https://prove2.me/theorems/f87be91c-aac2-5290-8d87-5b84cb15a19c
-- title:
--   Example 2.1: uniform prior and u = 1 on {1/3, 2/3}
-- statement:
--   **Example 2.1** (p. 8). $F=\mathrm{Uniform}[0,1]$ and $u(1/3)=u(2/3)=1$, $u(\mu)=0$ for $\mu\notin\{1/3,2/3\}$ (an indicator of a closed set, hence upper semicontinuous). Here $\mathrm{OPT}_{\mathcal I}(K)=1$ and $\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)=2/3$ for $K\ge 2$ (Example 2.2).
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Example 2.1, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- The interim utility of Example 2.1 (p. 8, adapted from Arieli et al., 2023): with
`F = Uniform[0, 1]` (`unifUnit`), `u(1/3) = u(2/3) = 1` and `u(μ) = 0` for `μ ∉ {1/3, 2/3}`. -/
noncomputable def ex21Util : ℝ → ℝ :=
  Set.indicator ({1 / 3, 2 / 3} : Set ℝ) 1

end ExplainInfoDesign


