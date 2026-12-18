-- Prove2me | Definitions.hex_33.hex_67.Def_HumanAIProd_Convex
-- name    : HumanAIProd_Convex
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:18.188768+00:00
-- url     : https://prove2.me/theorems/33671782-24e4-5add-90c1-5ec681c7646f
-- title:
--   Convex costs (Appendix E): standing assumptions, x⋆_c, e⋆, P(a), Conditions E.2 and E.4, class Ω
-- statement:
--   Appendix E (pp. 45–48), with $h(s,a)=s+a$.
--   - `IsConvexModel p c` (p. 45): $p\ge0$ strictly increasing, strictly concave, twice differentiable; $c\ge0$ strictly increasing, strictly convex, twice differentiable; $p'(0)\ge c'(0)$; and $\lim_{x\to\infty}p'(x)<\lim_{x\to\infty}c'(x)$, written as $p'(x)<c'(e)$ for some $x,e\ge0$ (equivalent, since $p'$ decreases and $c'$ increases to its limit).
--   - `IsCritConvex p c xc`: $x^\star_c=\sup\{x\ge0:p'(x)\ge c'(0)\}$ is finite and equals `xc`.
--   - $e^\star(s,a)=\arg\max_{e\ge0}p(s+e+a)-c(e)$ (largest maximizer), $p^\star(s,a)=p(s+e^\star+a)$; the two-state steady-state productivity $P(a)=\frac{\mu}{\mu+\lambda(e^\star(s_1,a))}p^\star(s_1,a)+\frac{\lambda(e^\star(s_1,a))}{\mu+\lambda(e^\star(s_1,a))}p^\star(s_2,a)$.
--   - **Condition E.2** (p. 46): $c''(0)-p''(x^\star_c)>0$ (so that the $z$'s are defined) and $z_0+z_2\mu^2<z_1\mu$, with $\Delta p=p(x^\star_c+s_2-s_1)-p(x^\star_c)$, $r=\frac{c''(0)}{c''(0)-p''(x^\star_c)}$, $z_2=\frac{p'(x^\star_c)r}{\lambda(0)\Delta p}$, $z_1=\frac{\lambda'(0)}{\lambda(0)}\frac{-p''(x^\star_c)}{c''(0)-p''(x^\star_c)}-\frac{p'(x^\star_c+s_2-s_1)}{\Delta p}-\frac{p'(x^\star_c)r}{\Delta p}$, $z_0=\frac{\lambda(0)p'(x^\star_c+s_2-s_1)}{\Delta p}$.
--   - Unreliable AI (p. 48): $e^\star(s,\bar a,q)=\arg\max_{e\ge0}q\,p(s+e+\bar a)+(1-q)p(s+e)-c(e)$, $p^\star(s,\bar a,q)=q\,p(s+e^\star+\bar a)+(1-q)p(s+e^\star)$.
--   - **Condition E.4** (p. 48): for every $s\ge0$ and $0<q<1$ there is $A_0$ with $A(s+e^\star+\bar a)-A(s+e^\star)>\frac{c''(e^\star)}{(1-q)p'(s+e^\star)}$ for all $\bar a\ge A_0$.
--   - Class $\Omega$ (Example E.5): `OmegaProd p`: $p\in C^3$ and $A'(x)\ge B_1>0$ for $x\ge0$; `OmegaCost c`: $c\in C^3$ and $\limsup_{e\to\infty}c''(e)/c'(e)\le B_2$ for some $B_2>0$.
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Appendix E: standing assumptions and x⋆_c (p. 45), E.1 and Condition E.2 (p. 46), E.2, Condition E.4 and Ω (p. 48)

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model
import Definitions.hex_24.hex_7d.Def_MDPFinance_FinancialMarkets_Utility

/-!
# Convex effort costs (Appendix E)

Aouad, Lykouris and Zhong, arXiv:2605.11350v2, Appendix E: standing assumptions and `x⋆_c`
(p. 45), the two-state model and Condition E.2 (p. 46), the unreliable-AI model and Condition E.4
(p. 48), and the class `Ω` of Example E.5 (p. 48). Throughout `h(s, a) = s + a`.
-/

namespace HumanAIProd

open Set Filter MDPFinance.FinancialMarkets

/-- Appendix E standing assumptions (p. 45): `p(x) ≥ 0` strictly increasing, strictly concave,
continuous and twice differentiable; `c(e) ≥ 0` strictly increasing, strictly convex, continuous
and twice differentiable; `p'(0) ≥ c'(0)`; and `lim_{x→∞} p'(x) < lim_{x→∞} c'(x)`, encoded as
`p'(x) < c'(e)` for some `x, e ≥ 0` (`p'` decreases to its limit and `c'` increases to its limit,
so the two statements are equivalent). -/
structure IsConvexModel (p c : ℝ → ℝ) : Prop where
  p_nonneg : ∀ x, 0 ≤ x → 0 ≤ p x
  p_mono : StrictMonoOn p (Ici 0)
  p_concave : StrictConcaveOn ℝ (Ici 0) p
  p_diff : Differentiable ℝ p
  p_diff2 : Differentiable ℝ (deriv p)
  c_nonneg : ∀ e, 0 ≤ e → 0 ≤ c e
  c_mono : StrictMonoOn c (Ici 0)
  c_convex : StrictConvexOn ℝ (Ici 0) c
  c_diff : Differentiable ℝ c
  c_diff2 : Differentiable ℝ (deriv c)
  slope0 : deriv c 0 ≤ deriv p 0
  limits : ∃ x e : ℝ, 0 ≤ x ∧ 0 ≤ e ∧ deriv p x < deriv c e

/-- p. 45: `x⋆_c = sup{x ≥ 0 : p'(x) ≥ c'(0)}` is finite and equals `xc`. -/
def IsCritConvex (p c : ℝ → ℝ) (xc : ℝ) : Prop :=
  IsGreatest {x : ℝ | 0 ≤ x ∧ deriv c 0 ≤ deriv p x} xc

/-- p. 45: `e⋆(s, a) = arg max_{e ≥ 0} p(s + e + a) − c(e)` (largest maximizer). -/
noncomputable def effortC (p c : ℝ → ℝ) (s a : ℝ) : ℝ :=
  largestMaximizer (fun e => p (s + e + a) - c e)

/-- p. 45: `p⋆(s, a) = p(s + e⋆(s, a) + a)`. -/
noncomputable def pstarC (p c : ℝ → ℝ) (s a : ℝ) : ℝ := p (s + effortC p c s a + a)

/-- Appendix E.1, pp. 46–47: the steady-state productivity of the two-state chain `s₁ < s₂` with
up-rate `λ(e⋆(s₁, a))` and down-rate `μ`:
`P(a) = μ/(μ + λ(e⋆(s₁, a))) p⋆(s₁, a) + λ(e⋆(s₁, a))/(μ + λ(e⋆(s₁, a))) p⋆(s₂, a)`. -/
noncomputable def prodC (p c lam : ℝ → ℝ) (μ s1 s2 a : ℝ) : ℝ :=
  μ / (μ + lam (effortC p c s1 a)) * pstarC p c s1 a +
    lam (effortC p c s1 a) / (μ + lam (effortC p c s1 a)) * pstarC p c s2 a

/-- Condition E.2, p. 46: `z₀ + z₂ μ² < z₁ μ` with (writing `Δp = p(x⋆_c + s₂ − s₁) − p(x⋆_c)` and
`r = c''(0)/(c''(0) − p''(x⋆_c))`)
`z₂ = p'(x⋆_c) r/(λ(0) Δp)`,
`z₁ = (λ'(0)/λ(0)) (−p''(x⋆_c))/(c''(0) − p''(x⋆_c)) − p'(x⋆_c + s₂ − s₁)/Δp − p'(x⋆_c) r/Δp`,
`z₀ = λ(0) p'(x⋆_c + s₂ − s₁)/Δp`.
The `z`'s are defined only when `c''(0) − p''(x⋆_c) ≠ 0` (it is `≥ 0` by convexity and
concavity); this is required as part of the condition. -/
def ConditionE2 (p c lam : ℝ → ℝ) (xc s1 s2 μ : ℝ) : Prop :=
  0 < deriv (deriv c) 0 - deriv (deriv p) xc ∧
    let dp := p (xc + s2 - s1) - p xc
    let den := deriv (deriv c) 0 - deriv (deriv p) xc
    let r := deriv (deriv c) 0 / den
    let z2 := deriv p xc / (lam 0 * dp) * r
    let z1 := deriv lam 0 / lam 0 * (-(deriv (deriv p) xc) / den) - deriv p (xc + s2 - s1) / dp
      - deriv p xc / dp * r
    let z0 := lam 0 * deriv p (xc + s2 - s1) / dp
    z0 + z2 * μ ^ 2 < z1 * μ

/-- Appendix E.2, p. 48: `e⋆(s, ā, q) = arg max_{e ≥ 0} q p(s + e + ā) + (1 − q) p(s + e) − c(e)`. -/
noncomputable def effortCq (p c : ℝ → ℝ) (s abar q : ℝ) : ℝ :=
  largestMaximizer (fun e => q * p (s + e + abar) + (1 - q) * p (s + e) - c e)

/-- Appendix E.2, p. 48: `p⋆(s, ā, q) = q p(s + e⋆ + ā) + (1 − q) p(s + e⋆)`. -/
noncomputable def pstarCq (p c : ℝ → ℝ) (s abar q : ℝ) : ℝ :=
  q * p (s + effortCq p c s abar q + abar) + (1 - q) * p (s + effortCq p c s abar q)

/-- Condition E.4, p. 48: for every `s ≥ 0`, `0 < q < 1` and all sufficiently large `ā`,
`A(s + e⋆ + ā) − A(s + e⋆) > c''(e⋆)/((1 − q) p'(s + e⋆))`, `e⋆ = e⋆(s, ā, q)`. -/
def ConditionE4 (p c : ℝ → ℝ) : Prop :=
  ∀ s, 0 ≤ s → ∀ q, 0 < q → q < 1 → ∃ A0, ∀ abar, A0 ≤ abar →
    deriv (deriv c) (effortCq p c s abar q) / ((1 - q) * deriv p (s + effortCq p c s abar q)) <
      arrowPrattCoefficient p (s + effortCq p c s abar q + abar) -
        arrowPrattCoefficient p (s + effortCq p c s abar q)

/-- The production part of the class `Ω` of Example E.5, p. 48: `p ∈ C³` and `A'(x) ≥ B₁` for all
`x ≥ 0`, for some `B₁ > 0`. -/
def OmegaProd (p : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 p ∧ ∃ B1 : ℝ, 0 < B1 ∧ ∀ x, 0 ≤ x → B1 ≤ deriv (arrowPrattCoefficient p) x

/-- The cost part of the class `Ω` of Example E.5, p. 48: `c ∈ C³` and
`limsup_{e→∞} c''(e)/c'(e) ≤ B₂` for some `B₂ > 0` (encoded: for every `ε > 0`, eventually
`c''(e)/c'(e) ≤ B₂ + ε`). -/
def OmegaCost (c : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 c ∧ ∃ B2 : ℝ, 0 < B2 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ e in atTop, deriv (deriv c) e / deriv c e ≤ B2 + ε

end HumanAIProd


