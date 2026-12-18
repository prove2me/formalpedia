-- Prove2me | Definitions.hex_bc.hex_5e.Def_PriorAgnosticIC_agentExp
-- name    : PriorAgnosticIC_agentExp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:19.964483+00:00
-- url     : https://prove2.me/theorems/bc5e61c1-a05c-5394-9d56-bb29eb073ae0
-- title:
--   Expectations over the hypothetical transcript and over an agent's beliefs under compliant play
-- statement:
--   For a fixed mean sequence, the hypothetical transcript draws rewards $\tilde u_t\sim\nu_t$ independently across rounds and runs the algorithm compliantly on them; $E[F(\tilde u,\tilde I)]=\int\sum_I\Pr_{\mathcal A}(I\mid\tilde u)F(\tilde u,I)\,d(\otimes_t\nu_t)$. Under an agent's beliefs, $\mu\sim\mathcal P$, rewards $\sim\kappa(\mu)$ and the recommendations of the algorithm run on them: $E[F(\mu,\tilde u,\tilde I)]=\int\sum_I\Pr_{\mathcal A}(I\mid\tilde u)F(\mu,\tilde u,I)\,d(\mathcal P\otimes\kappa)$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Lemma 4.2, p. 12, Remark 3.1, p. 8, proof of Theorem 4.1, p. 17

import Mathlib
import Definitions.hex_ca.hex_d0.Def_PriorAgnosticIC_BanditAlg

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace PriorAgnosticIC

/-- Expectation over the **hypothetical transcript** for a fixed mean sequence: rewards
`ũ = (ũ_0, …, ũ_{T−1})` drawn independently across rounds, `ũ_t ∼ ν t`, and the recommendations
`Ĩ` of `alg` run compliantly on `ũ`:
`E[F(ũ, Ĩ)] = ∫ Σ_I Pr_alg(I | ũ) F(ũ, I) d(⊗_t ν_t)(ũ)`.
A probability is the expectation of an indicator.

arXiv:2602.20465v1, Lemma 4.2, p. 12 (PDF 12) (the hypothetical transcript `Π̃_T`). -/
noncomputable def transcriptExp {A : Type*} [Fintype A] {T : ℕ} (alg : BanditAlg A)
    (ν : Fin T → ProbabilityMeasure (A → ℝ)) (F : (Fin T → A → ℝ) → (Fin T → A) → ℝ) : ℝ :=
  ∫ u, ∑ I : Fin T → A, seqProb alg u I * F u I ∂(Measure.pi (fun t => (ν t : Measure (A → ℝ))))

/-- An agent's expectation under compliant play: `μ ∼ P`, rewards `ũ ∼ κ μ`, recommendations of
`alg` run compliantly on `ũ`:
`E[F(μ, ũ, Ĩ)] = ∫ Σ_I Pr_alg(I | ũ) F(μ, ũ, I) d(P ⊗ κ)(μ, ũ)`.

arXiv:2602.20465v1, Remark 3.1, p. 8 and proof of Theorem 4.1, p. 17 (PDF 8, 17): "all
expectations and probabilities are taken over µ ∼ P^i, τ_i ∼ D^i and the agent's knowledge of A".
(The average over `τ_i ∼ D^i`, independent of the rest, is written explicitly by the callers.) -/
noncomputable def agentExp {A : Type*} [Fintype A] {T : ℕ} (alg : BanditAlg A)
    (P : Measure (Fin T → A → ℝ)) (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (F : (Fin T → A → ℝ) → (Fin T → A → ℝ) → (Fin T → A) → ℝ) : ℝ :=
  ∫ p, ∑ I : Fin T → A, seqProb alg p.2 I * F p.1 p.2 I ∂(P ⊗ₘ κ)

end PriorAgnosticIC


