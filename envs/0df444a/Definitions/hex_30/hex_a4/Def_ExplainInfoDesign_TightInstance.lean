-- Prove2me | Definitions.hex_30.hex_a4.Def_ExplainInfoDesign_TightInstance
-- name    : ExplainInfoDesign_TightInstance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:38.3276+00:00
-- url     : https://prove2.me/theorems/30a4e103-75f8-5743-9433-88d0386a4300
-- title:
--   The upper-bound instance of Section 4.1.2
-- statement:
--   **Instance of Section 4.1.2** (p. 19). Parameters: $m\ge1$, $0<\varepsilon<1/(m+1)$, affinely independent $x_1,\dots,x_{m+1}\in[0,1]^m$ (indexed $0,\dots,m$ in Lean), $x_0=\frac1{m+1}\sum_i x_i$. The prior is discrete: mass $f(x_i)=\frac1{m+1}-\varepsilon$ at each $x_i$ and $f(x_0)=(m+1)\varepsilon$ at $x_0$. With $\mu_i=\frac{f(x_i)x_i+f(x_0)x_0}{f(x_i)+f(x_0)}$, the interim utility is $1$ exactly at $\mu_1,\dots,\mu_{m+1}$ and $0$ elsewhere.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Section 4.1.2, p. 19 (PDF 20); Appendix C.3-C.4, pp. 33-34

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- `x_0 = (1/(m+1)) Σ_{i=1}^{m+1} x_i`, the unweighted average of the points `x_1, …, x_{m+1}`
of the instance of Section 4.1.2 (p. 19); the points are indexed by `Fin (m + 1)`. -/
noncomputable def tightCenter {m : ℕ} (x : Fin (m + 1) → (Fin m → ℝ)) : Fin m → ℝ :=
  (1 / ((m : ℝ) + 1)) • ∑ i, x i

/-- The discrete prior of Section 4.1.2 (p. 19): mass `f(x_i) = 1/(m+1) - ε` at each `x_i`,
`1 ≤ i ≤ m + 1`, and mass `f(x_0) = (m + 1) ε` at `x_0`. -/
noncomputable def tightPrior (m : ℕ) (ε : ℝ) (x : Fin (m + 1) → (Fin m → ℝ)) :
    Measure (Fin m → ℝ) :=
  (∑ i, ENNReal.ofReal (1 / ((m : ℝ) + 1) - ε) • Measure.dirac (x i)) +
    ENNReal.ofReal (((m : ℝ) + 1) * ε) • Measure.dirac (tightCenter x)

/-- `μ_i = (f(x_i) x_i + f(x_0) x_0) / (f(x_i) + f(x_0))`, the prior-weighted mean of `x_i` and
`x_0` (p. 19). -/
noncomputable def tightMean (m : ℕ) (ε : ℝ) (x : Fin (m + 1) → (Fin m → ℝ)) (i : Fin (m + 1)) :
    Fin m → ℝ :=
  ((1 / ((m : ℝ) + 1) - ε) + ((m : ℝ) + 1) * ε)⁻¹ •
    ((1 / ((m : ℝ) + 1) - ε) • x i + (((m : ℝ) + 1) * ε) • tightCenter x)

/-- The interim utility of Section 4.1.2 (p. 19): `u = 1` exactly at `μ_1, …, μ_{m+1}` and `0`
everywhere else (the indicator of a finite set, hence upper semicontinuous). -/
noncomputable def tightUtil (m : ℕ) (ε : ℝ) (x : Fin (m + 1) → (Fin m → ℝ)) :
    (Fin m → ℝ) → ℝ :=
  Set.indicator (Set.range (tightMean m ε x)) 1

end ExplainInfoDesign


