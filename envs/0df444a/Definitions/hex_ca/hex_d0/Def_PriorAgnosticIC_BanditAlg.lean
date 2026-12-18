-- Prove2me | Definitions.hex_ca.hex_d0.Def_PriorAgnosticIC_BanditAlg
-- name    : PriorAgnosticIC_BanditAlg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:20.464133+00:00
-- url     : https://prove2.me/theorems/cad023b0-bba2-55c9-871d-9023e845255a
-- title:
--   Randomized bandit recommendation algorithm and the law of its recommendations against a fixed reward sequence
-- statement:
--   A randomized bandit recommendation algorithm over a finite action set $A$ is given by its behavioural conditionals: in round $t$, after its past recommendations $I_0,\dots,I_{t-1}$ (played compliantly) and the observed rewards $u_0(I_0),\dots,u_{t-1}(I_{t-1})$, it recommends $a$ with probability $\mathrm{prob}_t(I_{<t}, r_{<t})(a)$, a probability vector measurable in the observed rewards. Against a reward sequence $u$ fixed in advance, the recommendation sequence $I$ has probability $\prod_t \mathrm{prob}_t(I_{<t}, (u_s(I_s))_{s<t})(I_t)$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Section 3, p. 5 (PDF 5), protocol

import Mathlib

set_option autoImplicit false

namespace PriorAgnosticIC

/-- A **randomized bandit recommendation algorithm** over a finite action set `A`, given by its
behavioural conditionals: in round `t` (rounds are `0, 1, …`), after its past recommendations
`I_0, …, I_{t−1}` (= the played actions under compliant play) and the observed rewards
`u_0(I_0), …, u_{t−1}(I_{t−1})` (bandit feedback), it recommends action `a` with probability
`alg.prob t I r a`. The conditional law is a probability vector and is measurable in the observed
rewards.

Ramalingam, Bastani, Roth, *Prior-Agnostic Incentive-Compatible Exploration*,
arXiv:2602.20465v1, Section 3, p. 5 (PDF 5): the protocol (recommendation `I_t`, bandit feedback
`u_t(a_t)`).

**Formalization Note.** Against a reward sequence fixed in advance, any algorithm with private
randomness and internal state induces the same law of its recommendations as these behavioural
conditionals; measurability in the observed rewards is what makes expectations over random
rewards well defined. -/
structure BanditAlg (A : Type*) [Fintype A] where
  /-- `prob t I r a`: probability of recommending `a` in round `t` given the past
  recommendations `I` and the past observed rewards `r`. -/
  prob : (t : ℕ) → (Fin t → A) → (Fin t → ℝ) → A → ℝ
  prob_nonneg : ∀ t I r a, 0 ≤ prob t I r a
  prob_sum_one : ∀ t I r, ∑ a, prob t I r a = 1
  prob_measurable : ∀ t I a, Measurable (fun r : Fin t → ℝ => prob t I r a)

/-- Probability that the algorithm `alg`, played compliantly for `T` rounds against the reward
sequence `u` (`u t a` = reward of action `a` in round `t`), issues the recommendation sequence
`I = (I_0, …, I_{T−1})`: the product of its conditionals, each fed the past recommendations and the
observed rewards `u_s(I_s)`, `s < t`. -/
noncomputable def seqProb {A : Type*} [Fintype A] {T : ℕ} (alg : BanditAlg A)
    (u : Fin T → A → ℝ) (I : Fin T → A) : ℝ :=
  ∏ t : Fin T, alg.prob t (fun s => I (Fin.castLE t.isLt.le s))
    (fun s => u (Fin.castLE t.isLt.le s) (I (Fin.castLE t.isLt.le s))) (I t)

end PriorAgnosticIC


