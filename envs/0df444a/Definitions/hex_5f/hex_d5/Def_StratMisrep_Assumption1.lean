-- Prove2me | Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1
-- name    : StratMisrep_Assumption1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:03.324601+00:00
-- url     : https://prove2.me/theorems/5fd540ab-677c-5df4-b00a-616a6d0e63c9
-- title:
--   Assumption 1 (continuity): $f\in[\underline\beta_1,\bar\beta_1]$ and $f'\ge-\beta_2$ on $\Theta$
-- statement:
--   **Assumption 1 (continuity).** There exist $\underline\beta_1, \bar\beta_1, \beta_2 \in (0, \infty)$ such that $f(\theta) \in [\underline\beta_1, \bar\beta_1]$ and $f'(\theta) \ge -\beta_2$ for every type $\theta \in [\underline\theta, \bar\theta]$.
--
--   **Formalization Note** $f$ is required to be differentiable within $\Theta$ at every point of $\Theta$ (one-sided at the endpoints), with derivative at least $-\beta_2$. The constants are explicit arguments because Lemma 10 uses them.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Assumption 1, p. 13

import Mathlib
import Definitions.hex_61.hex_0e.Def_CHMSPricing_SpmMatroid_ValueDist

namespace StratMisrep

/-- **Assumption 1 (continuity)** (arXiv:2603.04173v1, Assumption 1, p. 13): there exist
`β̲₁, β̄₁, β₂ ∈ (0, ∞)` such that `f(θ) ∈ [β̲₁, β̄₁]` and `f′(θ) ≥ −β₂` for every type
`θ ∈ [θ̲, θ̄]`.

**Formalization Note** `b1lo = β̲₁`, `b1hi = β̄₁`, `b2 = β₂`. "`f′(θ) ≥ −β₂` for every `θ ∈ Θ`"
is read as: `f` is differentiable within `Θ` at every point of `Θ` (one-sided at the endpoints)
with derivative at least `−β₂`. -/
def Assumption1 (D : CHMSPricing.SpmMatroid.ValueDist) (b1lo b1hi b2 : ℝ) : Prop :=
  0 < b1lo ∧ 0 < b1hi ∧ 0 < b2 ∧
    ∀ θ ∈ Set.Icc D.lo D.hi, b1lo ≤ D.f θ ∧ D.f θ ≤ b1hi ∧
      ∃ d : ℝ, HasDerivWithinAt D.f d (Set.Icc D.lo D.hi) θ ∧ -b2 ≤ d

end StratMisrep


