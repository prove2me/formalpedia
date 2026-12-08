-- Prove2me | Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma
-- name    : SpecBeyondKW_SubGamma
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:37.423514+00:00
-- url     : https://prove2.me/theorems/4afdbb7d-40fa-5396-969c-a9071821020b
-- title:
--   Sub-gamma random variables (Definition 3.3)
-- statement:
--   A real random variable $X$ on a probability space with mean $\mu$ is $(v,c)$-sub-gamma if for all $|t|<1/c$ (written $c|t|<1$), $e^{t(X-\mu)}$ is integrable and $\mathbb E[e^{t(X-\mu)}]\le\exp\!\big(vt^2/(2(1-c|t|))\big)$. Integrability of $X$ and of the exponential are part of the definition.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Definition 3.3, p. 18 (PDF 18)

import Mathlib

noncomputable section

open MeasureTheory

namespace SpecBeyondKW

/-- **Sub-gamma random variable** (Definition 3.3, p. 18). A real random variable `X` on a
probability space `(Ω, P)` with mean `µ = E[X]` is `(v, c)`-sub-gamma if, for all `|t| < 1/c`,
`E[e^{t(X−µ)}] ≤ exp(v t² / (2(1 − c|t|)))`.

The range `|t| < 1/c` is written `c·|t| < 1` (for `c = 0` every `t`, the paper's reading of
`1/0 = ∞`). The definition requires `P` to be a probability measure, `X` to be integrable (so that
the mean exists) and `e^{t(X−µ)}` to be integrable for every such `t`: a Bochner integral of a
non-integrable function is `0` in Lean, which would make the bound vacuous. A random variable given
by its law `μ` on `ℝ` is the case `Ω = ℝ`, `X = id`. -/
def IsSubGamma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (v c : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Integrable X P ∧
    ∀ t : ℝ, c * |t| < 1 →
      Integrable (fun ω => Real.exp (t * (X ω - ∫ x, X x ∂P))) P ∧
        ∫ ω, Real.exp (t * (X ω - ∫ x, X x ∂P)) ∂P ≤ Real.exp (v * t ^ 2 / (2 * (1 - c * |t|)))

end SpecBeyondKW


