-- Prove2me | Definitions.hex_80.hex_0e.Def_HumanAIProd_Forward
-- name    : HumanAIProd_Forward
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:58.091531+00:00
-- url     : https://prove2.me/theorems/800e2ce2-d767-5373-94f5-3b01fb1a95f3
-- title:
--   Forward-looking agents (Appendix F): HJB system (18)–(19), ρ_δ, e⋆_δ, P_δ, footnote 14, Δ₁ and Ω₁
-- statement:
--   Appendix F.1 (pp. 50–53): two states $s_1<s_2$, $h(s,a)=s+a$, cost $\gamma e$, discount $\delta>0$.
--   - `IsHJB` (equations (18)–(19), p. 51), for every $a\ge0$: $\delta V_1(a)=\max_{e\ge0}\,p(s_1+e+a)-\gamma e+\lambda(e)(V_2(a)-V_1(a))$ and $\delta V_2(a)=\max_{e\ge0}(p(s_2+e+a)-\gamma e)+\mu(V_1(a)-V_2(a))$, both maxima attained. The value $V_\delta(s,a)$ is defined on p. 50 as a supremum over effort policies; the results are stated for every solution $(V_1,V_2)$ of (18)–(19).
--   - Value gap $\rho_\delta(a)=V_2(a)-V_1(a)$; forward-looking effort $e^\star_\delta(s_1,a)=\arg\max_{e\ge0}p(s_1+e+a)-\gamma e+\lambda(e)\rho_\delta(a)$ (largest maximizer); the high state is myopic, $e^\star_\delta(s_2,a)=e^\star(s_2,a)$.
--   - $P_\delta(a)=\frac{\mu}{\mu+\lambda(e_1)}p(s_1+e_1+a)+\frac{\lambda(e_1)}{\mu+\lambda(e_1)}p(s_2+e^\star(s_2,a)+a)$, $e_1=e^\star_\delta(s_1,a)$.
--   - Footnote 14: $\limsup_{x\to\infty}(p(x)+\rho\lambda(x))/x<\gamma$ for $\rho=\rho_\delta(a)$, $a\ge0$.
--   - $\Delta_1=\frac{\lambda'(0)}{\lambda(0)}-\frac{p'(x^\star+s_2-s_1)}{p(x^\star+s_2-s_1)-p(x^\star)}$ (Definition 3.1 with $h=s+a$, $g(s_1)=x^\star-s_1$) and $\Omega_1=\frac{\gamma}{-p''(x^\star)}\Big(\frac{\lambda'(0)}{\lambda(0)}\cdot\frac{p'(x^\star+s_2-s_1)-\gamma}{p(x^\star+s_2-s_1)-p(x^\star)}-\frac{\lambda''(0)}{\lambda(0)}\Big)$ (p. 52). `DeltaGtOmega`: both are defined ($p(x^\star+s_2-s_1)>p(x^\star)$, $p''(x^\star)\ne0$) and $\Delta_1>\Omega_1$.
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Appendix F.1, pp. 50–53 (HJB (18)–(19), ρ_δ, e⋆_δ, P_δ, footnote 14, Ω₁)

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

/-!
# Forward-looking agents (Appendix F)

Aouad, Lykouris and Zhong, arXiv:2605.11350v2, Appendix F.1 (pp. 50–53): the HJB system
(18)–(19), the value gap `ρ_δ`, the forward-looking effort `e⋆_δ(s₁, a)`, the productivity
`P_δ(a)`, footnote 14, and `Ω₁`. Two states `s₁ < s₂`, `h(s, a) = s + a`, linear cost `γe`.

The value `V_δ` is defined on p. 50 as a supremum over effort policies, but the analysis uses
only the HJB system; the forward-looking model is encoded through (18)–(19), quantifying over
every solution `(V₁, V₂) = (V_δ(s₁, ·), V_δ(s₂, ·))` (Remark F.1's uniqueness is not proved).
-/

namespace HumanAIProd

open Set Filter

/-- The HJB equations (18)–(19), p. 51, for every AI level `a ≥ 0`:
`δ V₁(a) = max_{e ≥ 0} p(s₁ + e + a) − γe + λ(e)(V₂(a) − V₁(a))` and
`δ V₂(a) = max_{e ≥ 0} (p(s₂ + e + a) − γe) + μ(V₁(a) − V₂(a))`, both maxima attained. -/
structure IsHJB (p lam : ℝ → ℝ) (γ s1 s2 δ μ : ℝ) (V1 V2 : ℝ → ℝ) : Prop where
  low : ∀ a, 0 ≤ a →
    IsGreatest ((fun e => p (s1 + e + a) - γ * e + lam e * (V2 a - V1 a)) '' Ici 0) (δ * V1 a)
  high : ∀ a, 0 ≤ a →
    IsGreatest ((fun e => p (s2 + e + a) - γ * e) '' Ici 0) (δ * V2 a - μ * (V1 a - V2 a))

/-- The value gap `ρ_δ(a) = V_δ(s₂, a) − V_δ(s₁, a)`, p. 51. -/
def rhoGap (V1 V2 : ℝ → ℝ) (a : ℝ) : ℝ := V2 a - V1 a

/-- p. 51: the forward-looking effort at the low state,
`e⋆_δ(s₁, a) = arg max_{e ≥ 0} p(s₁ + e + a) − γe + λ(e) ρ_δ(a)` (largest maximizer). -/
noncomputable def effortD (p lam : ℝ → ℝ) (γ s1 : ℝ) (ρ : ℝ → ℝ) (a : ℝ) : ℝ :=
  largestMaximizer (fun e => p (s1 + e + a) - γ * e + lam e * ρ a)

/-- p. 51: the forward-looking steady-state productivity
`P_δ(a) = μ/(μ + λ(e₁)) p(s₁ + e₁ + a) + λ(e₁)/(μ + λ(e₁)) p(s₂ + e⋆(s₂, a) + a)`,
`e₁ = e⋆_δ(s₁, a)`, where the high state behaves myopically (`e⋆_δ(s₂, a) = e⋆(s₂, a)`). -/
noncomputable def prodD (p lam : ℝ → ℝ) (γ s1 s2 μ : ℝ) (ρ : ℝ → ℝ) (a : ℝ) : ℝ :=
  μ / (μ + lam (effortD p lam γ s1 ρ a)) * p (s1 + effortD p lam γ s1 ρ a + a) +
    lam (effortD p lam γ s1 ρ a) / (μ + lam (effortD p lam γ s1 ρ a)) *
      p (s2 + effort1 p (fun s a => s + a) γ s2 a + a)

/-- Footnote 14, p. 52: `limsup_{x→∞} (p(x) + ρ λ(x))/x < γ` for the value gaps `ρ = ρ_δ(a)`,
`a ≥ 0`, encoded as `p(x) + ρ λ(x) ≤ c x` eventually for some `c < γ`. -/
def Footnote14 (p lam : ℝ → ℝ) (γ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ a, 0 ≤ a → ∃ c < γ, ∀ᶠ x in atTop, p x + ρ a * lam x ≤ c * x

/-- Definition 3.1 for two states and `h(s, a) = s + a` (used in Appendix F): at `g(s₁) = x⋆ − s₁`,
`Δ₁ = λ'(0)/λ(0) − p'(x⋆ + s₂ − s₁)/(p(x⋆ + s₂ − s₁) − p(x⋆))`. -/
noncomputable def delta1Lin (p lam : ℝ → ℝ) (xs s1 s2 : ℝ) : ℝ :=
  deriv lam 0 / lam 0 - deriv p (xs + s2 - s1) / (p (xs + s2 - s1) - p xs)

/-- p. 52: `Ω₁ = γ/(−p''(x⋆)) · (λ'(0)/λ(0) · (p'(x⋆ + s₂ − s₁) − γ)/(p(x⋆ + s₂ − s₁) − p(x⋆))
− λ''(0)/λ(0))`. -/
noncomputable def Omega1 (p lam : ℝ → ℝ) (γ xs s1 s2 : ℝ) : ℝ :=
  γ / (-(deriv (deriv p) xs)) *
    (deriv lam 0 / lam 0 * ((deriv p (xs + s2 - s1) - γ) / (p (xs + s2 - s1) - p xs))
      - deriv (deriv lam) 0 / lam 0)

/-- `Δ₁ > Ω₁` (Proposition F.3), with both sides defined: `p(x⋆ + s₂ − s₁) − p(x⋆) > 0` and
`p''(x⋆) ≠ 0`. -/
def DeltaGtOmega (p lam : ℝ → ℝ) (γ xs s1 s2 : ℝ) : Prop :=
  0 < p (xs + s2 - s1) - p xs ∧ deriv (deriv p) xs ≠ 0 ∧
    Omega1 p lam γ xs s1 s2 < delta1Lin p lam xs s1 s2

end HumanAIProd


