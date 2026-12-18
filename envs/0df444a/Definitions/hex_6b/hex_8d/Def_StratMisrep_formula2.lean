-- Prove2me | Definitions.hex_6b.hex_8d.Def_StratMisrep_formula2
-- name    : StratMisrep_formula2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:29.798096+00:00
-- url     : https://prove2.me/theorems/6b8d1a4a-a643-5d41-b85b-fab8e1d113d2
-- title:
--   Formula (2): the largest implementable utility with lowest-type utility $\underline u$
-- statement:
--   For an allocation rule $Q$ and $\underline u \le Q(\underline\theta)$,
--   $$U(\theta) = \min\Big\{\underline u + \eta(\theta - \underline\theta),\ \inf_{\theta' \le \theta} Q(\theta') + \eta(\theta - \theta')\Big\}.$$
--
--   **Formalization Note** The infimum runs over types $\theta' \in [\underline\theta, \theta]$; it is used only for $Q$ monotone on $\Theta$, where the set is non-empty and bounded below.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, proof of Proposition 2, formula (2), p. 25

import Mathlib
import Definitions.hex_61.hex_0e.Def_CHMSPricing_SpmMatroid_ValueDist

namespace StratMisrep

/-- **Formula (2)**, the largest implementable interim utility with lowest-type utility `u̲`
(arXiv:2603.04173v1, proof of Proposition 2, p. 25):
`U(θ) = min{u̲ + η(θ − θ̲), inf_{θ′ ≤ θ} Q(θ′) + η(θ − θ′)}`.

**Formalization Note** The infimum runs over types `θ′ ∈ [θ̲, θ]`; for `θ ∈ Θ` this set is
non-empty, and it is bounded below whenever `Q` is monotone on `Θ` (the only case in which the
formula is used). Values at `θ ∉ Θ` are never used. -/
noncomputable def formula2 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (Q : ℝ → ℝ) (u θ : ℝ) : ℝ :=
  min (u + η * (θ - D.lo)) (sInf ((fun t => Q t + η * (θ - t)) '' Set.Icc D.lo θ))

end StratMisrep


