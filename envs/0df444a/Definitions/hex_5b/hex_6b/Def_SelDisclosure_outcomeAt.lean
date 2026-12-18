-- Prove2me | Definitions.hex_5b.hex_6b.Def_SelDisclosure_outcomeAt
-- name    : SelDisclosure_outcomeAt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:47.592482+00:00
-- url     : https://prove2.me/theorems/5b6b6f08-e2c9-5cef-887a-67874468086e
-- title:
--   Outcome u_σ(t) of an equilibrium and the outcome vector û_j(μ)
-- statement:
--   The **outcome** of an equilibrium with beliefs $\beta$ is the map $t\mapsto u_\sigma(t)$, the payoff from the best feasible message: $u_\sigma(x)=\sup\{\mathbb E_{\beta(\cdot\mid m)}[\theta]: m\subseteq x\}$. It is defined for every dataset $x$ of the global data space, not only for complete datasets. The outcome vector is $\hat u_j(\mu)=u_\sigma(\mu f_j)$.
--
--   **Formalization Note** The paper writes a maximum; the supremum agrees with it whenever the maximum is attained, which sender optimality guarantees for every type.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2.1, p. 6 (PDF 7); Section 3, p. 14 (PDF 15); Section 6, p. 25 (PDF 26)

import Mathlib
import Definitions.hex_41.hex_0d.Def_SelDisclosure_CanSend
import Definitions.hex_b9.hex_3f.Def_SelDisclosure_postMean

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The outcome `u_σ(t)` of an equilibrium with beliefs `β` (Gao, arXiv:2204.07191v3,
Section 2.1, p. 6 (PDF 7), and Section 6, p. 25 (PDF 26)): the payoff of the best feasible
message, `sup {E_{β(·|m)}[θ] : m ⊆ t}`. It is defined for every dataset `x` of the global data
space (any nonnegative vector on `𝒟`), not only for complete datasets `μ f_j`. For `x ≥ 0` the
set is nonempty (it contains `m = 0`) and bounded (posterior means lie in `[θ_1, θ_J]`). -/
noncomputable def outcomeAt (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (x : D → ℝ) : ℝ :=
  sSup (postMean G β '' {m | CanSend x m})

/-- The outcome vector `û_j(μ) = u_σ(μ f_j)` (Section 3, p. 14 (PDF 15)). -/
noncomputable def uhat (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (j : Fin J) (μ : ℝ) : ℝ :=
  outcomeAt G β (dataset G (μ, j))

end SelDisclosure


