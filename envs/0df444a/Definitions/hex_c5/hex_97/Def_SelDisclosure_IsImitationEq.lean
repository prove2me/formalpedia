-- Prove2me | Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
-- name    : SelDisclosure_IsImitationEq
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:27.464484+00:00
-- url     : https://prove2.me/theorems/c59786ef-c1d5-5af9-b034-6b5735131933
-- title:
--   Imitation equilibrium (Definition 2.1)
-- statement:
--   **Definition 2.1.** $(\sigma^*,\beta^*)$ is an **imitation equilibrium** if it is an equilibrium and, under $\sigma^*$: (a) every on-path message is in $\mathcal T$ (a complete dataset $\mu'f_k$); (b) type $\mu f_j$ plays $m\ne\mu f_j$ if and only if $\theta_j<\max_{m'\in L(t)}\mathbb E_{\beta^*(\cdot\mid m')}[\theta]$, and otherwise reports its full dataset.
--
--   **Formalization Note** (a) is required type by type: every type with $\mu\in[0,1]$ sends a complete dataset with probability one. (b) is: if $\theta_j<u_\sigma(\mu f_j)$ the type puts positive probability on messages other than $\mu f_j$; otherwise it sends $\mu f_j$ with probability one. The printed $\beta^*(\cdot\mid m)$ inside the maximum is read as $\beta^*(\cdot\mid m')$. The definition contains no uniqueness, monotonicity or continuity.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Definition 2.1, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_23.hex_6d.Def_SelDisclosure_IsPBE
import Definitions.hex_5b.hex_6b.Def_SelDisclosure_outcomeAt

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- Imitation equilibrium (Gao, arXiv:2204.07191v3, Definition 2.1, p. 7 (PDF 8)): a perfect
Bayesian equilibrium `(σ*, β*)` such that, for every type `t = (μ, j)` with `μ ∈ [0,1]`,
(a) `t` sends a complete dataset `μ' f_k ∈ 𝒯` with probability one (every on-path message is
in `𝒯`), and
(b) `t` plays a message other than its full dataset `μ f_j` iff `θ_j < u_σ*(t)` (the best payoff
over its feasible messages); otherwise it reports its full dataset with probability one. -/
def IsImitationEq (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    (β : (D → ℝ) → Fin J → ℝ) : Prop :=
  IsPBE G σ β ∧
  ∀ t : ℝ × Fin J, t.1 ∈ Set.Icc (0 : ℝ) 1 →
    σ t (completeDatasets G)ᶜ = 0 ∧
    (G.θ t.2 < outcomeAt G β (dataset G t) → σ t {dataset G t}ᶜ ≠ 0) ∧
    (¬ G.θ t.2 < outcomeAt G β (dataset G t) → σ t = Measure.dirac (dataset G t))

end SelDisclosure


