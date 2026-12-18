-- Prove2me | Definitions.hex_34.hex_fd.Def_ExplainInfoDesign_MPC
-- name    : ExplainInfoDesign_MPC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:23.746209+00:00
-- url     : https://prove2.me/theorems/34fdcb7b-db00-5ea0-8338-45bede6f8f1e
-- title:
--   G_π and MPC(F, K) inside the finite signed measures (Section 4.1.1)
-- statement:
--   **Mean-preserving contractions** (pp. 15-16). For a $K$-signaling scheme $\pi$, $G_\pi=\sum_s\Pr(s)\,\delta_{\mu_{\pi,s}}$ is the distribution of posterior means; $\mathrm{MPC}(F,K)=\{G_\pi:\pi\text{ a }K\text{-signaling scheme}\}$. Both live in the real vector space of finite signed measures on the state space (the ambient space of Appendix C.1), where an extreme point of the non-convex set $\mathrm{MPC}(F,K)$ (p. 16) is a point that is not a proper convex combination $\lambda y+(1-\lambda)z$, $\lambda\in(0,1)$, of two other points of the set (`Set.extremePoints ℝ`).
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, pp. 15-16 (PDF 16-17); Appendix C.1, p. 32

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- The distribution `G_π = Σ_s Pr(s) δ_{μ_{π,s}}` of posterior means induced by `π` (p. 15),
as an element of the real vector space of finite signed measures on the state space. -/
noncomputable def gpi (F : Measure E) {K : ℕ} (π : Scheme E K) : SignedMeasure E :=
  ∑ s, sigProb F π s • (Measure.dirac (postMean F π s)).toSignedMeasure

/-- `MPC(F, K) = {G : there exists a K-signaling scheme π with G_π = G}`, the mean-preserving
contractions of `F` induced by `K`-signaling schemes (pp. 15-16), inside the space of finite
signed measures. Extreme points of this (non-convex) set in the sense of p. 16 are
`Set.extremePoints ℝ (MPC F K)`. -/
noncomputable def MPC (F : Measure E) (K : ℕ) : Set (SignedMeasure E) :=
  Set.range (fun π : Scheme E K => gpi F π)

end ExplainInfoDesign


