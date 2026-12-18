-- Prove2me | Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable
-- name    : HumanAIProd_Unreliable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:06.397791+00:00
-- url     : https://prove2.me/theorems/b233ec76-bf3d-5439-9d65-4ea34d5197fc
-- title:
--   Unreliable AI: IARA/DARA (Definition 4.1), relaxed IARA/DARA (Definition C.1), M and D
-- statement:
--   Section 4 and Appendix C.1. With $A(x)=-p''(x)/p'(x)$ the absolute risk aversion (the platform definition `MDPFinance.FinancialMarkets.arrowPrattCoefficient`):
--   - **IARA / DARA** (Definition 4.1, p. 13): $A$ is (strictly) increasing / decreasing on $[0,\infty)$. Appendix C.1 restricts these notions to strictly concave $p$; the results that use them assume strict concavity separately.
--   - **Relaxed IARA** (Definition C.1(1), p. 35): $A$ is weakly increasing on $[0,\infty)$, where points with $p'(x)=0$ (for concave nondecreasing $p$ these have $p'(x)=p''(x)=0$) carry $A=+\infty$ (`araExt`, valued in the extended reals).
--   - **Relaxed DARA** (Definition C.1(2)): $A$ weakly decreasing on $[0,\infty)$ and $A(x)>0$ for all $x\ge0$.
--   - The marginal benefit of effort (p. 13): $M(s,\bar a,q)=q\,p'(h(s,\bar a))+(1-q)p'(h(s,0))$.
--   - Lemma C.2's $D(s,\bar a,q)=q\,p''(e^\star+h(s,\bar a))+(1-q)p''(e^\star+h(s,0))$, $e^\star=e^\star(s,\bar a,q)$.
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Definition 4.1 and M (p. 13), Definition C.1 and D(s, ā, q) (p. 35)

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model
import Definitions.hex_24.hex_7d.Def_MDPFinance_FinancialMarkets_Utility

/-!
# Unreliable AI: absolute risk aversion and the marginal benefit (Section 4, Appendix C.1)

Aouad, Lykouris and Zhong, arXiv:2605.11350v2, Definition 4.1 and `M` (p. 13), Definition C.1
and `D(s, ā, q)` (p. 35). The absolute risk aversion `A(x) = −p''(x)/p'(x)` is the published
platform definition `MDPFinance.FinancialMarkets.arrowPrattCoefficient`.
-/

namespace HumanAIProd

open Set MDPFinance.FinancialMarkets

/-- Definition 4.1, p. 13, with the restriction of Appendix C.1 (p. 35) to strictly concave `p`:
`p` satisfies IARA if `A(x) = −p''(x)/p'(x)` is (strictly) increasing on `[0, ∞)`. -/
def IsIARA (p : ℝ → ℝ) : Prop := StrictMonoOn (arrowPrattCoefficient p) (Ici 0)

/-- Definition 4.1, p. 13: `p` satisfies DARA if `A(x)` is (strictly) decreasing on `[0, ∞)`. -/
def IsDARA (p : ℝ → ℝ) : Prop := StrictAntiOn (arrowPrattCoefficient p) (Ici 0)

/-- Definition C.1, p. 35: the absolute risk aversion with the value `+∞` at points where
`p'(x) = 0` (for a concave, weakly increasing, twice differentiable `p` these are the points with
`p'(x) = p''(x) = 0`). -/
noncomputable def araExt (p : ℝ → ℝ) (x : ℝ) : EReal :=
  if deriv p x = 0 then ⊤ else ((arrowPrattCoefficient p x : ℝ) : EReal)

/-- Definition C.1(1), p. 35: relaxed IARA — `A` weakly increasing on `[0, ∞)`, with points where
`p' = p'' = 0` read as `A = +∞`. -/
def IsRelaxedIARA (p : ℝ → ℝ) : Prop := MonotoneOn (araExt p) (Ici 0)

/-- Definition C.1(2), p. 35: relaxed DARA — `A` weakly decreasing on `[0, ∞)` and `A(x) > 0` for
all `x ≥ 0`. -/
def IsRelaxedDARA (p : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ x → 0 < arrowPrattCoefficient p x) ∧ AntitoneOn (arrowPrattCoefficient p) (Ici 0)

/-- The marginal benefit of effort at `e = 0`, p. 13:
`M(s, ā, q) = q p'(h(s, ā)) + (1 − q) p'(h(s, 0))`. -/
noncomputable def margBenefit (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (s abar q : ℝ) : ℝ :=
  q * deriv p (h s abar) + (1 - q) * deriv p (h s 0)

/-- Lemma C.2, p. 35: `D(s, ā, q) = q p''(e⋆ + h(s, ā)) + (1 − q) p''(e⋆ + h(s, 0))` with
`e⋆ = e⋆(s, ā, q)`. -/
noncomputable def Dsec (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s abar q : ℝ) : ℝ :=
  q * deriv (deriv p) (effort p h γ s abar q + h s abar) +
    (1 - q) * deriv (deriv p) (effort p h γ s abar q + h s 0)

end HumanAIProd


