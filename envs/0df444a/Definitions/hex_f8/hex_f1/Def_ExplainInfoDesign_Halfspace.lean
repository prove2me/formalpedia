-- Prove2me | Definitions.hex_f8.hex_f1.Def_ExplainInfoDesign_Halfspace
-- name    : ExplainInfoDesign_Halfspace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:23.883057+00:00
-- url     : https://prove2.me/theorems/f8f17803-12ec-5530-9659-78ca6dfef8d2
-- title:
--   Halfspaces whose intersection with a part has a given F-centre of mass, and the maximal one H*_i (Section 4.1.1)
-- statement:
--   **Halfspaces of the conversion** (p. 18). For $(w,c)\in\mathbb R^{m+1}$ the halfspace is $\{\theta: w^\top\theta\le c\}$ ($w=0$ allowed). $(w,c)\in H_i$ when the intersection of the halfspace with the part $P$ has $F$-centre of mass $\mu_0$:
--   $$\frac{\int_{\theta\in P,\,w^\top\theta\le c}\theta\,dF(\theta)}{\int_{\theta\in P,\,w^\top\theta\le c}dF(\theta)}=\mu_0,$$
--   written as $F(P\cap H)>0$ and $\int_{P\cap H}(\theta-\mu_0)\,dF=0$. $H^*_i$ is a maximizer of $F(P\cap H)$ over $H\in H_i$.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Section 4.1.1, p. 18 (PDF 19)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- The halfspace `{θ ∈ ℝ^m : w^⊤ θ ≤ c}` with parameters `(w, c) ∈ ℝ^{m+1}` (p. 18); `w = 0`
is allowed, as in the paper's parameterization. -/
def halfspace {m : ℕ} (w : Fin m → ℝ) (c : ℝ) : Set (Fin m → ℝ) :=
  {θ | ∑ k, w k * θ k ≤ c}

/-- `(w, c) ∈ H`: the intersection of the halfspace `{w^⊤ θ ≤ c}` with the part `P` has
`F`-centre of mass `μ0`, i.e. `∫_{P ∩ H} θ dF / ∫_{P ∩ H} dF = μ0` (the set `H_i`, p. 18).

**Formalization Note.** The quotient is written as `F(P ∩ H) > 0` and
`∫_{P ∩ H} (θ - μ0) dF = 0`, which is the quotient condition with a nonzero denominator. -/
def IsCentroidHalfspace {m : ℕ} (F : Measure (Fin m → ℝ)) (P : Set (Fin m → ℝ))
    (μ0 : Fin m → ℝ) (w : Fin m → ℝ) (c : ℝ) : Prop :=
  0 < F.real (P ∩ halfspace w c) ∧ ∫ θ in P ∩ halfspace w c, (θ - μ0) ∂F = 0

/-- `(w, c)` is a maximizer `H*` of `F(P ∩ H)` over the halfspaces `H ∈ H` whose intersection
with `P` has `F`-centre of mass `μ0` (`H*_i := argmax_{(w,c) ∈ H_i} ∫_{θ ∈ P_i, w^⊤θ ≤ c} dF`,
p. 18). -/
def IsMaxCentroidHalfspace {m : ℕ} (F : Measure (Fin m → ℝ)) (P : Set (Fin m → ℝ))
    (μ0 : Fin m → ℝ) (w : Fin m → ℝ) (c : ℝ) : Prop :=
  IsCentroidHalfspace F P μ0 w c ∧
    ∀ (w' : Fin m → ℝ) (c' : ℝ), IsCentroidHalfspace F P μ0 w' c' →
      F.real (P ∩ halfspace w' c') ≤ F.real (P ∩ halfspace w c)

end ExplainInfoDesign


