-- Prove2me | Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
-- name    : RobustTechReg_InducesWeakOptimism
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:55.594495+00:00
-- url     : https://prove2.me/theorems/d347af34-cfb2-5ae7-867f-0e59a2ee9661
-- title:
--   No principal learning, static optima $l^*_f$, belief thresholds $\mu^*_f$, bad news processes, weak optimism, hard limits
-- statement:
--   §4 (pp. 30–32). **No principal learning**: $\mathcal G_l$ is trivial for every $l$. For an indirect utility $f$: $l^*_f(\mu)=\max\arg\max_{l\in\mathcal L}f(\mu,l)$ and $\mu^*_f(l)=\min\{\mu\in[0,1]:l^*_f(\mu)\ge l\}$, with the convention $\mu^*_f(L)=1$ (p. 75). **Definition 3**: the belief process of $\mathcal F$ is a **bad news process** with continuation path $\gamma:\mathcal L\to[0,1]$ if $\operatorname{supp}E[\theta\mid\mathcal F_l]\subseteq\{0,\gamma(l)\}$ for every $l$, with $\gamma$ nondecreasing and right-continuous. **Definition 4**: it **induces weak optimism** for $f$ if $\gamma(l)=\mu_0$ for $l<l^*_f(\mu_0)$ and $\gamma(l)=\mu^*_f(l)$ for $l\ge l^*_f(\mu_0)$. A mechanism **imposes a hard limit** if for some level $\bar l<L$, $\varphi_l=+\infty$ a.s. for all $l>\bar l$.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, §4, pp. 30–32; Appendix B.1, p. 75

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- **No principal learning** (§4, p. 30): `G_l = G_{0−}` (the trivial σ-algebra) for every
level, so adaptive mechanisms are deterministic. -/
def NoPrincipalLearning (S : Setting M L) : Prop := ∀ l, S.G l = ⊥

/-- `l*_f(µ) := max argmax_{l ∈ L} f(µ, l)`, the largest static optimal technology level at
belief `µ` for the indirect utility `f` (§4, p. 31). -/
noncomputable def staticOpt (f : StatePayoff) (L : TechSpace) (μ : ℝ) : ℝ :=
  sSup {l | l ∈ L.carrier ∧ ∀ l' ∈ L.carrier, f.ind μ l' ≤ f.ind μ l}

/-- `µ*_f(l) := min {µ ∈ Δ(Θ) : l*_f(µ) ≥ l}`, the most pessimistic belief that rationalizes pushing
the technology to level `l` (§4, p. 31), with the convention `µ*_f(L) = 1` at the top level
(Appendix B.1, p. 75). -/
noncomputable def beliefThreshold (f : StatePayoff) (L : TechSpace) (l : ℝ) : ℝ :=
  if l = L.top then 1 else sInf {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ l ≤ staticOpt f L μ}

/-- **Definition 3** (Bad news process, §4, p. 30): the belief process of `F` is a bad news process
with continuation belief path `γ : L → [0,1]` if `supp E[θ | F_l] ⊆ {0, γ(l)}` for every level `l`,
where `γ` is nondecreasing and right-continuous. -/
def IsBadNews (S : Setting M L) (F : Learning S) (γ : L.Lvl → ℝ) : Prop :=
  (∀ l, γ l ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone γ ∧ (∀ l, ContinuousWithinAt γ (Set.Ici l) l) ∧
    ∀ l, ∀ᵐ ω ∂M.P, M.P[M.θ | F.F l] ω = 0 ∨ M.P[M.θ | F.F l] ω = γ l

/-- The continuation belief path of **weak optimism** for `f` at the prior `µ₀` (Definition 4,
p. 31): `γ(l) = µ₀` if `l < l*_f(µ₀)` and `γ(l) = µ*_f(l)` if `l ≥ l*_f(µ₀)`. -/
noncomputable def woPath (f : StatePayoff) (L : TechSpace) (μ₀ : ℝ) : L.Lvl → ℝ :=
  fun l => if (l : ℝ) < staticOpt f L μ₀ then μ₀ else beliefThreshold f L l

/-- **Definition 4** (Weak optimism, §4, p. 31): the bad news process `F` induces weak optimism for
the indirect utility `f` if it has the continuation belief path `woPath f L µ₀`. -/
def InducesWeakOptimism (S : Setting M L) (F : Learning S) (f : StatePayoff) : Prop :=
  IsBadNews S F (woPath f L M.prior)

/-- `φ` **imposes a hard limit**: there is a level `l̄ < L` above which every level is prohibited
(`φ_l = +∞` a.s. for all `l > l̄`) (§4, Theorem 4 (ii)). -/
def ImposesHardLimit (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ∃ lbar : L.Lvl, (lbar : ℝ) < L.top ∧ ∀ l : L.Lvl, lbar < l → ∀ᵐ ω ∂M.P, φ l ω = ⊤

end RobustTechReg


