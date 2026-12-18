-- Prove2me | Definitions.hex_6d.hex_01.Def_HumanAIProd_Welfare
-- name    : HumanAIProd_Welfare
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:20.806873+00:00
-- url     : https://prove2.me/theorems/6d0101fd-0ee2-563b-a6be-5bd2bd1f403f
-- title:
--   Welfare (Appendix G): u⋆, U(a), Δ^U₁ (Definition G.1) and Condition G.2
-- statement:
--   Appendix G (p. 55): two states $s_1<s_2$, $h(s,a)=s+a$, cost $\gamma e$.
--   - $u^\star(s,a)=\max_{e\ge0}p(s+e+a)-\gamma e=p^\star(s,a)-\gamma e^\star(s,a)$.
--   - Welfare $U(a)=\pi_1(a)u^\star(s_1,a)+\pi_2(a)u^\star(s_2,a)$, $\pi$ from (2) with up-rate $\lambda(e^\star(s_1,a))$ and down-rate $\mu$.
--   - Definition G.1: $\Delta^U_1=\frac{\lambda'(0)}{\lambda(0)}-\frac{p'(x^\star+s_2-s_1)+\gamma}{p(x^\star+s_2-s_1)-p(x^\star)}$.
--   - Condition G.2: with $\Delta p=p(x^\star+s_2-s_1)-p(x^\star)$, $\Delta p>0$ (needed for $\Delta^U_1$ to be defined), $\Delta^U_1\,\Delta p>\sqrt{4\gamma p'(x^\star+s_2-s_1)}$ (the paper's $\Delta^U_1>\sqrt{4\gamma p'(x^\star+s_2-s_1)}/\Delta p$), and $\mu^-_2<\mu<\mu^+_2$ with $\mu^\pm_2=\frac{\lambda(0)\Delta p\,\Delta^U_1\pm\lambda(0)\sqrt{(\Delta p\,\Delta^U_1)^2-4\gamma p'(x^\star+s_2-s_1)}}{2\gamma}$.
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Appendix G, p. 55 (u⋆, U, Definition G.1, Condition G.2)

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

/-!
# Welfare (Appendix G)

Aouad, Lykouris and Zhong, arXiv:2605.11350v2, Appendix G (p. 55): `u⋆`, the steady-state welfare
`U(a)`, Definition G.1 and Condition G.2. Two states `s₁ < s₂`, `h(s, a) = s + a`, linear cost.
-/

namespace HumanAIProd

/-- p. 55: `u⋆(s, a) = max_{e ≥ 0} p(s + e + a) − γe = p⋆(s, a) − γ e⋆(s, a)`. -/
noncomputable def ustar (p : ℝ → ℝ) (γ s a : ℝ) : ℝ :=
  pstar1 p (fun s a => s + a) γ s a - γ * effort1 p (fun s a => s + a) γ s a

/-- p. 55: `U(a) = π₁(a) u⋆(s₁, a) + π₂(a) u⋆(s₂, a)`, with `π` from Equation (2) for the
two-state chain with up-rate `λ(e⋆(s₁, a))` and down-rate `μ`. -/
noncomputable def welfare (p : ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ s1 s2 a : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 2,
    piSS p (fun s a => s + a) γ lam μ 2 (twoSkills s1 s2) a k * ustar p γ (twoSkills s1 s2 k) a

/-- Definition G.1, p. 55: `Δ^U₁ = λ'(0)/λ(0) − (p'(x⋆ + s₂ − s₁) + γ)/(p(x⋆ + s₂ − s₁) − p(x⋆))`. -/
noncomputable def deltaU (p lam : ℝ → ℝ) (γ xs s1 s2 : ℝ) : ℝ :=
  deriv lam 0 / lam 0 - (deriv p (xs + s2 - s1) + γ) / (p (xs + s2 - s1) - p xs)

/-- Condition G.2, p. 55: `μ^±₂ = (λ(0) Δp Δ^U₁ ± λ(0) √((Δp Δ^U₁)² − 4γ p'(x⋆ + s₂ − s₁)))/(2γ)`,
`Δp = p(x⋆ + s₂ − s₁) − p(x⋆)`. -/
noncomputable def muG (p lam : ℝ → ℝ) (γ xs s1 s2 : ℝ) (sgn : ℝ) : ℝ :=
  let dp := p (xs + s2 - s1) - p xs
  (lam 0 * dp * deltaU p lam γ xs s1 s2 +
      sgn * lam 0 * Real.sqrt ((dp * deltaU p lam γ xs s1 s2) ^ 2 - 4 * γ * deriv p (xs + s2 - s1)))
    / (2 * γ)

/-- Condition G.2, p. 55: `Δ^U₁ > √(4γ p'(x⋆ + s₂ − s₁))/(p(x⋆ + s₂ − s₁) − p(x⋆))` and
`μ ∈ (μ⁻₂, μ⁺₂)`. `Δ^U₁` is defined only when `Δp > 0`, which is required; the first inequality
is multiplied by `Δp`. -/
def ConditionG2 (p lam : ℝ → ℝ) (γ xs s1 s2 μ : ℝ) : Prop :=
  0 < p (xs + s2 - s1) - p xs ∧
    Real.sqrt (4 * γ * deriv p (xs + s2 - s1)) <
      deltaU p lam γ xs s1 s2 * (p (xs + s2 - s1) - p xs) ∧
    muG p lam γ xs s1 s2 (-1) < μ ∧ μ < muG p lam γ xs s1 s2 1

end HumanAIProd


