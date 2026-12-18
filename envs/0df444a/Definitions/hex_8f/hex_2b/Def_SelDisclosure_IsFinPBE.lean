-- Prove2me | Definitions.hex_8f.hex_2b.Def_SelDisclosure_IsFinPBE
-- name    : SelDisclosure_IsFinPBE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:35.826911+00:00
-- url     : https://prove2.me/theorems/8f2bec91-6bd3-547e-8a15-94b34633f483
-- title:
--   Equilibrium and extended outcome of the finite-data game 𝒢_N
-- statement:
--   A mixed strategy of $\mathcal G_N$ gives each type $c$ a distribution over sub-datasets $m\le c$. An equilibrium of $\mathcal G_N$ is a strategy with beliefs (probability vectors) that satisfy Bayes' rule (7) at every message sent with positive probability and such that every type only sends messages maximizing the posterior mean among its feasible messages. The **extended outcome** at a dataset $x$ of the global data space is $u_{\sigma_N}(x)=\max\{\mathbb E_{\beta(\cdot\mid m)}[\theta]:m\in\mathcal M_N,\ m/N\subseteq x\}$.
--
--   **Formalization Note** The extended outcome is a supremum over a finite set, nonempty for $x\ge0$ (it contains $m=0$).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 6, pp. 23–25 (PDF 24–26)

import Mathlib
import Definitions.hex_92.hex_ac.Def_SelDisclosure_finWeight
import Definitions.hex_b9.hex_3f.Def_SelDisclosure_postMean

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

/-- A mixed messaging strategy of `𝒢_N`: for each type `c ∈ 𝒯_N`, `σ c` is a probability vector
over messages, supported on sub-datasets `m ≤ c` (free disposal, `m ⊆ t ⇔ m_d ≤ t_d`). -/
def IsFinStrategy (N : ℕ) (σ : (D → ℕ) → (D → ℕ) → ℝ) : Prop :=
  ∀ c ∈ countTypes D N, (∀ m, 0 ≤ σ c m) ∧ (∀ m, σ c m ≠ 0 → m ≤ c) ∧
    ∑ m ∈ countTypes D N, σ c m = 1

/-- Bayes' rule on path in `𝒢_N` (Section 6, eq. (7), p. 24 (PDF 25)): at every message sent
with positive probability, `β(θ_j | m) = ∑_c q_N(c) σ(m|c) π_N(θ_j|c) / ∑_c q_N(c) σ(m|c)`. -/
def FinBayesConsistent (G : Game J D) (N : ℕ) (GN : ℕ → ℝ) (σ : (D → ℕ) → (D → ℕ) → ℝ)
    (β : (D → ℕ) → Fin J → ℝ) : Prop :=
  ∀ m ∈ countTypes D N, 0 < ∑ c ∈ countTypes D N, finPrior G GN c * σ c m →
    ∀ j, β m j * (∑ c ∈ countTypes D N, finPrior G GN c * σ c m) =
      ∑ c ∈ countTypes D N, finWeight G GN c j * σ c m

/-- Perfect Bayesian equilibrium of the finite-data game `𝒢_N` (Gao, arXiv:2204.07191v3,
Section 6, pp. 23–24 (PDF 24–25)): a mixed strategy, beliefs that are probability vectors at
every message, Bayes' rule on path, and every type only sends messages that maximize the
posterior mean among its feasible messages. -/
def IsFinPBE (G : Game J D) (N : ℕ) (GN : ℕ → ℝ) (σ : (D → ℕ) → (D → ℕ) → ℝ)
    (β : (D → ℕ) → Fin J → ℝ) : Prop :=
  IsFinStrategy N σ ∧ (∀ m ∈ countTypes D N, IsBeliefVec (β m)) ∧
    FinBayesConsistent G N GN σ β ∧
    ∀ c ∈ countTypes D N, ∀ m, σ c m ≠ 0 → ∀ m', m' ≤ c → postMean G β m' ≤ postMean G β m

/-- The extended outcome `u_{σ_N}(x)` of an equilibrium of `𝒢_N` with beliefs `β` at any
dataset `x` of the global data space (Section 6, p. 25 (PDF 26)): the best posterior mean over
the messages `m ∈ ℳ_N` with `m / N ⊆ x`. -/
noncomputable def finOutcome (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ) (x : D → ℝ) : ℝ :=
  sSup (postMean G β '' {c | c ∈ countTypes D N ∧ ∀ d, (c d : ℝ) / N ≤ x d})

/-- The outcome of the type `c ∈ 𝒯_N`: `u_{σ_N}(c / N)`. -/
noncomputable def finTypeOutcome (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ)
    (c : D → ℕ) : ℝ :=
  finOutcome G N β (fun d => (c d : ℝ) / N)

end SelDisclosure


