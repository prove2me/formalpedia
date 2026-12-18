-- Prove2me | Definitions.hex_ab.hex_03.Def_StratMisrep_ICcond
-- name    : StratMisrep_ICcond
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:23.312834+00:00
-- url     : https://prove2.me/theorems/ab034dd4-135d-53c5-bd54-48a545391f23
-- title:
--   The incentive constraints (IC) of Lemma 2 for one agent
-- statement:
--   A pair $(Q, U)$ of functions on $\Theta$ satisfies (IC) if for every type $\theta$: (1) $U'(\theta) \in [0, \eta]$; (2) $U(\theta) \le Q(\theta)$; (3) $U'(\theta) = \eta$ if $U(\theta) < Q(\theta)$.
--
--   **Formalization Note** Footnote 7 lets $U'$ denote a subgradient or the left and right derivatives where $U$ is not differentiable. (1) is encoded as: $U$ is nondecreasing and $\eta$-Lipschitz on $\Theta$. (3) uses the right derivative, for $\theta < \bar\theta$. With the left derivative, (3) would make Lemma 2 false (see Lemma 2).
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 2 and footnote 7, p. 9

import Mathlib
import Definitions.hex_61.hex_0e.Def_CHMSPricing_SpmMatroid_ValueDist

namespace StratMisrep

/-- The analytic incentive constraints **(IC)** of Lemma 2 for one agent (arXiv:2603.04173v1,
Lemma 2 and footnote 7, p. 9): for every type `θ`,
(1) `U′(θ) ∈ [0, η]`; (2) `U(θ) ≤ Q(θ)`; (3) `U′(θ) = η` if `U(θ) < Q(θ)`.

**Formalization Note** Footnote 7 lets `U′` denote a subgradient or the left and right
derivatives where `U` is not differentiable. Condition (1) is encoded as: `U` is nondecreasing and
`η`-Lipschitz on `Θ` (`0 ≤ U θ′ − U θ ≤ η (θ′ − θ)` for `θ ≤ θ′`), which is what `U′ ∈ [0, η]` at
every point means for the continuous function `U`. Condition (3) uses the **right** derivative:
`U` has right derivative `η` at every `θ ∈ [θ̲, θ̄)` with `U(θ) < Q(θ)` (at `θ̄` there is no right
derivative). With the left derivative (3) would be false: see Lemma 2. -/
def ICcond (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (Q U : ℝ → ℝ) : Prop :=
  (∀ θ ∈ Set.Icc D.lo D.hi, ∀ θ' ∈ Set.Icc D.lo D.hi, θ ≤ θ' →
      0 ≤ U θ' - U θ ∧ U θ' - U θ ≤ η * (θ' - θ)) ∧
    (∀ θ ∈ Set.Icc D.lo D.hi, U θ ≤ Q θ) ∧
    (∀ θ ∈ Set.Ico D.lo D.hi, U θ < Q θ → HasDerivWithinAt U η (Set.Ici θ) θ)

end StratMisrep


