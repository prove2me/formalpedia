-- Prove2me | Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
-- name    : SelDisclosure_burden
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:31.205606+00:00
-- url     : https://prove2.me/theorems/3c576c39-654d-595c-8856-453508e4676a
-- title:
--   Burden of proof μ̂_k(u), payoff frontier μ̂(v) and targets A_j(μ)
-- statement:
--   The **burden of proof** is $\hat\mu_k(u)=\min\{\mu:\hat u_k(\mu)\ge u\}$, the least mass of $f_k$-distributed data needed to earn payoff $u$. The **payoff frontier** $\hat{\boldsymbol\mu}(v)$ is the set of messages $\{\hat\mu_k(v)f_k\}_k$. The **targets** of the type $\mu f_j$ are $A_j(\mu)=\{\theta_k: k\in\arg\max_{k>j}\hat u_k(\mu/r_j(k))\}$.
--
--   **Formalization Note** $\hat\mu_k(u)$ is taken over $\mu\in[0,1]$ for every real $u$ and is $+\infty$ when no $\mu\in[0,1]$ reaches $u$ (as in Appendix A); such components contribute no message to the frontier. $A_j(\mu)$ is a set of state indices.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 3, p. 14 (PDF 15), and Section 3.2, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_5b.hex_6b.Def_SelDisclosure_outcomeAt
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

open Classical in
/-- The burden of proof `μ̂_k(u) = min {μ ∈ [0,1] : û_k(μ) ≥ u}` (Gao, arXiv:2204.07191v3,
Section 3, p. 14 (PDF 15)), the least mass of `f_k`-distributed data that earns payoff at
least `u` by being sent in full. It is `⊤` (`+∞`, as in Appendix A, p. 28 (PDF 29)) when no
`μ ∈ [0,1]` reaches `u`. It is defined for every real `u`. -/
noncomputable def burden (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (k : Fin J) (u : ℝ) :
    WithTop ℝ :=
  if {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ u ≤ uhat G β k μ}.Nonempty then
    ((sInf {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ u ≤ uhat G β k μ} : ℝ) : WithTop ℝ)
  else ⊤

/-- The payoff frontier `μ̂(v) = {μ̂_k(v) f_k}_k` as a set of messages (Section 3.2,
p. 17 (PDF 18)); components with `μ̂_k(v) = ∞` contribute no message. -/
def frontier (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (v : ℝ) : Set (D → ℝ) :=
  {m | ∃ k : Fin J, ∃ μ : ℝ, burden G β k v = (μ : WithTop ℝ) ∧ m = fun d => μ * G.f k d}

/-- The targets `A_j(μ) = {θ_k : k ∈ argmax_{k > j} û_k(μ / r_j(k))}` of the type `μ f_j`
(Section 3, p. 14 (PDF 15)), as a set of state indices. -/
def targets (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (j : Fin J) (μ : ℝ) : Set (Fin J) :=
  {k | j < k ∧ ∀ k', j < k' → uhat G β k' (imitMass G j k' μ) ≤ uhat G β k (imitMass G j k μ)}

end SelDisclosure


