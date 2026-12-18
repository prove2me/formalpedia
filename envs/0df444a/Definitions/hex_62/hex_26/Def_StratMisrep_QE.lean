-- Prove2me | Definitions.hex_62.hex_26.Def_StratMisrep_QE
-- name    : StratMisrep_QE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:02.437993+00:00
-- url     : https://prove2.me/theorems/6226f243-492f-58b1-9d41-9c513d46fbff
-- title:
--   Efficient interim rule $Q_E$, cumulative allocation $\mathcal Q$ and constraint (ĉIF)
-- statement:
--   The efficient interim allocation rule for $n$ agents and $k$ items is
--   $$Q_E(\theta) = \sum_{j=0}^{k-1} \binom{n-1}{j} (1 - F(\theta))^j F(\theta)^{n-1-j}.$$
--   The cumulative allocation of $Q$ is $\mathcal Q(\theta) = \int_\theta^{\bar\theta} Q(t)\, dF(t)$, and the cumulative interim feasibility constraint (ĉIF) is $\int_\theta^{\bar\theta} Q\, dF \le \int_\theta^{\bar\theta} Q_E\, dF$ for every $\theta \in [\underline\theta, \bar\theta]$.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Section A.1, p. 22 (and p. 27 for 𝒬)

import Mathlib
import Definitions.hex_61.hex_0e.Def_CHMSPricing_SpmMatroid_ValueDist

namespace StratMisrep

open MeasureTheory

/-- The **efficient interim allocation rule** for `n` agents and `k` items
(arXiv:2603.04173v1, Section A.1, p. 22):
`Q_E(θ) = Σ_{j=0}^{k−1} C(n−1, j)·(1 − F(θ))^j·F(θ)^{n−1−j}`. -/
noncomputable def QE (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ((n - 1).choose j : ℝ) * (1 - D.cdf θ) ^ j * D.cdf θ ^ (n - 1 - j)

/-- The **cumulative allocation** `𝒬(θ) = ∫_θ^θ̄ Q(t) dF(t)` (p. 13 and p. 27). -/
noncomputable def cumAlloc (D : CHMSPricing.SpmMatroid.ValueDist) (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ t in Set.Icc θ D.hi, Q t ∂D.law

/-- The cumulative interim feasibility constraint **(ĉIF)** (p. 22):
`∫_θ^θ̄ Q(z) dF(z) ≤ ∫_θ^θ̄ Q_E(z) dF(z)` for every `θ ∈ [θ̲, θ̄]`.

**Formalization Note** Used only together with `Q` monotone and `[0,1]`-valued on `Θ`, so the
integrals are of integrable functions. -/
def CIF (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (Q : ℝ → ℝ) : Prop :=
  ∀ θ ∈ Set.Icc D.lo D.hi, cumAlloc D Q θ ≤ cumAlloc D (QE D n k) θ

end StratMisrep


