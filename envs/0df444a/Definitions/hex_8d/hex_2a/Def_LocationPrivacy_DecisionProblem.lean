-- Prove2me | Definitions.hex_8d.hex_2a.Def_LocationPrivacy_DecisionProblem
-- name    : LocationPrivacy_DecisionProblem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:08.153095+00:00
-- url     : https://prove2.me/theorems/8d2abcdc-8cc7-5208-8663-cb4160f577d2
-- title:
--   Decision problem, posterior, policies, $V(\pi)$, $V_X$ and the optimal policy $\pi^*$ (§4, Eqs. (1)–(2))
-- statement:
--   A decision problem is a finite nonempty action set $\mathcal A$, a type space $\Omega$ and a reward $r:\mathcal A\times\Omega\to\mathbb R$; $(X,\omega)\sim p$ on $\mathcal X\times\Omega$, with each $r(a,\cdot)$ measurable and $p$-integrable. The posterior $q_x=p(\cdot\mid x)$ is a Markov kernel with $p=p_X\otimes q$. A policy is a measurable $\pi:\mathcal X\to\mathcal A$; $V(\pi)=E_{(X,\omega)\sim p}[r(\pi(X),\omega)]$ and $V_X=\sup_\pi V(\pi)$ over measurable policies (Eq. (2)). The posterior expected reward is $E_{\omega\sim q_x}[r(a,\omega)]$ and $\pi^*(x)$ is its least maximizer for a fixed linear order on $\mathcal A$ (Eq. (1), ties by a fixed rule, footnote 2).
-- source:
--   Mosaffa and Rafieian, The Privacy–Utility Trade-Off of Location Tracking in Ad Personalization, arXiv:2603.12374v1, §4, Eqs. (1)–(2), pp. 11–12 (PDF 11–12)

import Mathlib

open MeasureTheory ProbabilityTheory

namespace LocationPrivacy

/-! # The decision problem, policies and the value of information (§4, Eqs. (1)–(2))

Mosaffa and Rafieian, *The Privacy–Utility Trade-Off of Location Tracking in Ad Personalization*,
arXiv:2603.12374v1, §4, pp. 11–12 (PDF 11–12).

A decision problem is a finite nonempty action set `A`, a space `Ω` of latent user types and a
reward `r : A × Ω → ℝ` (written curried, `r a ω`). The pair `(X, ω)` has a joint law `p` on
`𝒳 × Ω`; after observing `X = x` the platform holds the posterior `q_x = p(· | x)`. A policy is a
measurable map `π : 𝒳 → A`; its ex-ante value is `V(π) = E_{(X,ω)∼p}[r(π(X), ω)]`, and the value of
information of `X` is `V_X = sup_π V(π)` (Eq. (2)). The optimal policy `π*` of Eq. (1) picks a
maximizer of the posterior expected reward `a ↦ E_{ω∼q_x}[r(a, ω)]`, ties broken by a fixed rule
(footnote 2, PDF 12).

**Formalization Note.**
* The posterior is a Markov kernel `q : Kernel 𝒳 Ω` that disintegrates `p` over its first marginal:
  `p = p_X ⊗ q` (`IsPosterior`). This is the defining property of `p(· | x)`; it fixes `q_x` for
  `p_X`-almost every `x`. No finiteness or standard-Borel condition is put on `Ω`.
* `IsDecisionProblem p r` records the standing conditions under which the expectations of Eq. (2)
  exist: `p` is a probability measure and, for each action `a`, `r(a, ·)` is measurable and
  `p`-integrable. Since `A` is finite, `r(π(X), ω)` is then integrable for every measurable policy,
  so `V(π)` is a genuine (not junk) Bochner integral and the family `{V(π)}` is bounded above.
* The supremum `V_X` ranges over the subtype `Policy 𝒳 A` of measurable maps `𝒳 → A`, which is
  nonempty (constant policies) whenever `A` is nonempty.
* The fixed tie-breaking rule of footnote 2 is "least maximizer for a linear order on `A`"; every
  linear order on `A` is allowed. -/

variable {𝒳 Ω A : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- Standing conditions of the decision problem `(A, r)` with joint law `p` of `(X, ω)` (§4, PDF
11–12): `p` is a probability measure on `𝒳 × Ω`, and for every action `a` the reward `ω ↦ r(a, ω)`
is measurable and `p`-integrable (so that `E_{(X,ω)∼p}[r(π(X), ω)]` exists). -/
def IsDecisionProblem (p : Measure (𝒳 × Ω)) (r : A → Ω → ℝ) : Prop :=
  IsProbabilityMeasure p ∧ ∀ a, Measurable (r a) ∧ Integrable (fun z : 𝒳 × Ω => r a z.2) p

/-- `q` is the posterior of `p`: a Markov kernel with `p = p_X ⊗ q`, i.e. `q x = p(· | X = x)`
(`q_x(ω) := p(ω | x)`, PDF 12). -/
def IsPosterior (p : Measure (𝒳 × Ω)) (q : Kernel 𝒳 Ω) : Prop :=
  IsMarkovKernel q ∧ p.fst.compProd q = p

/-- A policy (PDF 12): a measurable map `π : 𝒳 → A`. -/
def Policy (𝒳 A : Type*) [MeasurableSpace 𝒳] [MeasurableSpace A] : Type _ :=
  {π : 𝒳 → A // Measurable π}

/-- The ex-ante value `V(π) = E_{(X,ω)∼p}[r(π(X), ω)]` of a deterministic policy (PDF 12). -/
noncomputable def value (p : Measure (𝒳 × Ω)) (r : A → Ω → ℝ) (π : 𝒳 → A) : ℝ :=
  ∫ z, r (π z.1) z.2 ∂p

/-- The value of information `V_X = sup_{π : 𝒳 → A} V(π)` (Eq. (2), PDF 12), the supremum over
all measurable deterministic policies. -/
noncomputable def valueOfInfo [MeasurableSpace A] (p : Measure (𝒳 × Ω)) (r : A → Ω → ℝ) : ℝ :=
  ⨆ π : Policy 𝒳 A, value p r π.1

/-- The posterior expected reward `E_{ω∼q_x}[r(a, ω)]` of action `a` after observing `x`
(PDF 12). -/
noncomputable def postReward (q : Kernel 𝒳 Ω) (r : A → Ω → ℝ) (a : A) (x : 𝒳) : ℝ :=
  ∫ ω, r a ω ∂(q x)

/-- The set `argmax_{a ∈ A} f(a)` of a function on a finite action set. -/
noncomputable def argmaxSet [Fintype A] (f : A → ℝ) : Finset A := by
  classical exact Finset.univ.filter fun a => ∀ b, f b ≤ f a

theorem argmaxSet_nonempty [Fintype A] [Nonempty A] (f : A → ℝ) : (argmaxSet f).Nonempty := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨a, ?_⟩
  simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun b => ha b (Finset.mem_univ b)

/-- The optimal policy `π*(x) ∈ argmax_{a ∈ A} E_{ω∼q_x}[r(a, ω)]` of Eq. (1) (PDF 12), with ties
resolved by the fixed rule "least maximizer in the linear order of `A`" (footnote 2). -/
noncomputable def optPolicy [Fintype A] [Nonempty A] [LinearOrder A] (q : Kernel 𝒳 Ω)
    (r : A → Ω → ℝ) (x : 𝒳) : A :=
  (argmaxSet fun a => postReward q r a x).min' (argmaxSet_nonempty _)

end LocationPrivacy


