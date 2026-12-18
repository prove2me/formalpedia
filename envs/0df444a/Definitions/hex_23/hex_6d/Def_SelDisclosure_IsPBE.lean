-- Prove2me | Definitions.hex_23.hex_6d.Def_SelDisclosure_IsPBE
-- name    : SelDisclosure_IsPBE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:41.86349+00:00
-- url     : https://prove2.me/theorems/236d8797-6edd-5b5f-aa1f-429353040b9a
-- title:
--   Perfect Bayesian equilibrium of the continuum disclosure game
-- statement:
--   A **perfect Bayesian equilibrium** $(\sigma^*,\beta^*)$ consists of a messaging strategy $\sigma^*$ (a Markov kernel from types to messages) and beliefs $\beta^*(\cdot\mid m)\in\Delta\Theta$ for every message, such that (i) $\beta^*$ is consistent with $\sigma^*$ by Bayes' rule: it is a version of the conditional law of the state given the message under the joint law of (type, message), i.e. for every state $j$ and measurable set $A$ of messages, $\Pr(\theta=\theta_j,\ m\in A)=\int_A\beta^*(\theta_j\mid m)\,d\Pr(m)$; beliefs at off-path messages are unrestricted; and (ii) every type $t$ with $\mu\in[0,1]$ sends, with probability one, a feasible message maximizing $\mathbb E_{\beta^*(\cdot\mid m')}[\theta]$ over its feasible messages $m'$.
--
--   **Formalization Note** Each type mixes over finitely many messages, so the posterior is a conditional law given the message (a disintegration), not a ratio of densities; Bayes consistency holds almost surely in the message.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2.1, p. 6 (PDF 7)

import Mathlib
import Definitions.hex_9a.hex_d6.Def_SelDisclosure_typeLaw
import Definitions.hex_41.hex_0d.Def_SelDisclosure_CanSend
import Definitions.hex_b9.hex_3f.Def_SelDisclosure_postMean

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The joint law of (type, message) when types are drawn from the prior `q` and the sender
uses the messaging strategy `σ` (a Markov kernel from types to messages). -/
noncomputable def jointLaw (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ)) :
    Measure ((ℝ × Fin J) × (D → ℝ)) :=
  typeLaw G ⊗ₘ σ

/-- The law of the message sent. -/
noncomputable def msgLaw (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ)) :
    Measure (D → ℝ) :=
  (jointLaw G σ).map Prod.snd

/-- Bayes consistency: `β` is a (measurable) version of the conditional law of the state given
the message under `q ⊗ σ`; i.e. for every state `j` and measurable set `A` of messages,
`P(state = j, message ∈ A) = ∫_A β(θ_j | m) dP_msg(m)`. Beliefs at messages outside the
support of the message law (off path) are unrestricted. -/
def BayesConsistent (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    (β : (D → ℝ) → Fin J → ℝ) : Prop :=
  (∀ j, Measurable fun m => β m j) ∧
  ∀ j : Fin J, ∀ A : Set (D → ℝ), MeasurableSet A →
    jointLaw G σ {p | p.1.2 = j ∧ p.2 ∈ A} =
      ∫⁻ m in A, ENNReal.ofReal (β m j) ∂(msgLaw G σ)

/-- Sender optimality: every type `t = (μ, j)` with `μ ∈ [0,1]` sends, with probability one,
a feasible message that maximizes the posterior mean `E_{β(·|m')}[θ]` over all feasible
messages `m'` (`σ*(m|t) > 0` only if `m ∈ argmax_{m' ∈ L(t)} E_{β(·|m')}[θ]`). -/
def SenderOptimal (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    (β : (D → ℝ) → Fin J → ℝ) : Prop :=
  ∀ t : ℝ × Fin J, t.1 ∈ Set.Icc (0 : ℝ) 1 →
    σ t {m | ¬ (CanSend (dataset G t) m ∧
      ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m)} = 0

/-- Perfect Bayesian equilibrium `(σ, β)` of the continuum disclosure game (Gao,
arXiv:2204.07191v3, Section 2.1, p. 6 (PDF 7)): `σ` is a Markov kernel from types to messages,
`β(·|m)` is a probability vector over the states for every message, `β` is consistent with
`σ` by Bayes' rule (almost surely in the message), and every type optimizes. -/
def IsPBE (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    (β : (D → ℝ) → Fin J → ℝ) : Prop :=
  IsMarkovKernel σ ∧ (∀ m, IsBeliefVec (β m)) ∧ BayesConsistent G σ β ∧ SenderOptimal G σ β

end SelDisclosure


