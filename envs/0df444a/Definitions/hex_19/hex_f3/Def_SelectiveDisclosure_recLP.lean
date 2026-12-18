-- Prove2me | Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP
-- name    : SelectiveDisclosure_recLP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T10:25:11.270955+00:00
-- url     : https://prove2.me/theorems/19f34140-9a86-5f3a-99a4-3f2b4e259da6
-- title:
--   Recommendation linear program $V_v(b)$
-- statement:
--   The **recommendation linear program** used to construct the type-$N$ sender's experiments in the constructive proof of footnote 10.
--
--   Fix an environment $(\Theta, A, \pi_0, u^s, u^r)$, an outside value $v \in \mathbb R$, and a vector $b \in \mathbb R^\Theta$. A *recommendation joint* is a function $J : \Theta \times (A \cup \{\varnothing\}) \to \mathbb R$, where $J(\theta, a)$ is the mass on "state $\theta$, recommend action $a$" and $J(\theta,\varnothing)$ the mass on "state $\theta$, conceal".
--
--   1. $J$ is **obedient** if for all actions $a, a'$,
--   $$\sum_{\theta} J(\theta, a)\,\big(u^r(\theta,a) - u^r(\theta,a')\big) \ge 0 .$$
--   2. The **feasible set** $\mathcal J(b)$ consists of the obedient $J \ge 0$ with state marginal $\sum_{o} J(\theta,o) = b(\theta)$ for every $\theta$.
--   3. The value of a recommendation is $\mathrm{val}(a) = u^s(a)$ and $\mathrm{val}(\varnothing) = v$; the **objective** is $\mathrm{obj}_v(J) = \sum_\theta \sum_o J(\theta,o)\,\mathrm{val}(o)$.
--   4. The **value of the program** is
--   $$V_v(b) = \sup\{\mathrm{obj}_v(J) : J \in \mathcal J(b)\}.$$
--
--   When $b$ is a belief, $V_v(b)$ is the best payoff a sender can obtain from one obedient recommendation experiment at belief $b$ when concealing is worth $v$.
--
--   **Formalization Note** The supremum is a real `sSup`; for $b \ge 0$ the feasible set is nonempty and compact, so it is a maximum.
-- source:
--   Auxiliary to the constructive proof of footnote 10 (p. 10, PDF 11) of Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1; obedient recommendation programs as in Kamenica and Gentzkow (2011), Bergemann and Morris (2016).

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

namespace SelectiveDisclosure

namespace LP

variable {Θ A : Type*} [Fintype Θ] [Fintype A]

/-- Obedience of a joint distribution `J` of states and recommendations: whenever an action `a`
is recommended, the receiver weakly prefers `a` to every other action `a'`. -/
def Obedient (E : Environment Θ A) (J : Θ → Option A → ℝ) : Prop :=
  ∀ a a' : A, 0 ≤ ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a')

/-- Obedient (nonnegative) joint distributions of states and recommendations whose state
marginal is `b`; the recommendation `none` means "conceal". -/
def jointSet (E : Environment Θ A) (b : Θ → ℝ) : Set (Θ → Option A → ℝ) :=
  {J | (∀ θ o, 0 ≤ J θ o) ∧ (∀ θ, ∑ o, J θ o = b θ) ∧ Obedient E J}

/-- The sender's value of a recommendation: `uˢ(a)` for an action, the outside value `v` for
concealment. -/
def val (E : Environment Θ A) (v : ℝ) : Option A → ℝ
  | some a => E.us a
  | none => v

/-- The objective `Σ_θ Σ_o J(θ, o) val(o)`. -/
noncomputable def lpObj (E : Environment Θ A) (v : ℝ) (J : Θ → Option A → ℝ) : ℝ :=
  ∑ θ, ∑ o, J θ o * val E v o

/-- The value of the recommendation program, `sup { lpObj J : J ∈ jointSet b }`. -/
noncomputable def lpVal (E : Environment Θ A) (v : ℝ) (b : Θ → ℝ) : ℝ :=
  sSup (lpObj E v '' jointSet E b)

end LP

end SelectiveDisclosure


