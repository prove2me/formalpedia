-- Prove2me | Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
-- name    : SelDisclosure_MainTextData
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:28.406975+00:00
-- url     : https://prove2.me/theorems/d29a2450-d561-5216-ba02-4dd94a883cdc
-- title:
--   Main-text data-mass assumption: g state-independent, continuous, g(1) = 0, infinitely left-differentiable
-- statement:
--   In the main text the data mass $\mu\in[0,1]$ has a state-independent density $g$ (so $g_j=g$ for every state), which is continuous, supported on $[0,1]$, satisfies $g(1)=0$, and is infinitely left-differentiable.
--
--   **Formalization Note** Continuity is required on $[0,1]$; together with $g(1)=0$ and $g=0$ outside $[0,1]$ this makes $g$ continuous on $\mathbb R_+$ (footnote 5); $g(0)>0$ is allowed. "Infinitely left-differentiable" is read as: every iterated left derivative ($n$-th derivative within $(-\infty,x]$) exists at every point $x\in(0,1]$; this is what the construction of Appendix A uses (derivatives in $\alpha$ of $g(\alpha\tilde\mu)$ at $\alpha=1$).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2, p. 5 (PDF 6), footnotes 4–5

import Mathlib
import Definitions.hex_68.hex_dd.Def_SelDisclosure_Game

namespace SelDisclosure

/-- Iterated left derivatives: `leftDerivIter g 0 = g` and
`leftDerivIter g (n+1) x` is the left derivative of `leftDerivIter g n` at `x`
(`derivWithin` along `(-∞, x]`). -/
noncomputable def leftDerivIter (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | n + 1 => fun x => derivWithin (leftDerivIter g n) (Set.Iic x) x

/-- The main-text standing assumption on the data mass (Gao, arXiv:2204.07191v3, Section 2,
p. 5 (PDF 6), with footnotes 4–5): the density of `μ` is **state-independent**, `g_j = g` for
every state; `g` is continuous on `[0,1]` (it is supported on `[0,1]` by `Game.g_support`), has
`g(1) = 0` (so it is continuous on `ℝ₊`), and is infinitely left-differentiable: every iterated
left derivative of `g` exists at every point of `(0,1]`. -/
def MainTextData {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) : Prop :=
  ∃ g : ℝ → ℝ, (∀ j, G.g j = g) ∧ ContinuousOn g (Set.Icc 0 1) ∧ g 1 = 0 ∧
    ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (leftDerivIter g n) (Set.Iic x) x

end SelDisclosure


