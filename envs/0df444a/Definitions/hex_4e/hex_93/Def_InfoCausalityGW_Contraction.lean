-- Prove2me | Definitions.hex_4e.hex_93.Def_InfoCausalityGW_Contraction
-- name    : InfoCausalityGW_Contraction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:07.255991+00:00
-- url     : https://prove2.me/theorems/4e9329a5-c8f0-5223-a1b2-dcf7af507292
-- title:
--   The contraction criterion: channels W_xy (48) and the hypotheses (50)-(51) of Theorem 2
-- statement:
--   For a behaviour $P$: $W_{xy}(b|a)=p(a,b|x,y)/p_A(a|x)$ (48), $(Ww)(b)=\sum_aW(b|a)w(a)$. $P$ satisfies the **contraction criterion** when it is non-signalling, $p_A(a|x)>0$ for all $a,x$, and there are constants $\eta_{xy}\ge0$ with $\sum_y\eta_{xy}\le1$ for every $x$ (50) and
--   $$D_{KL}(W_{xy}w\,\|\,W_{xy}p_{A|x})\le\eta_{xy}D_{KL}(w\,\|\,p_{A|x})\quad(51)$$
--   for every $(x,y)$ and every distribution $w$ of Alice's outcomes.
--
--   **Formalization Note** Since $p_A(a|x)>0$, both divergences in (51) are finite for every $w$; logarithms base 2 (both sides scale together).
-- source:
--   arXiv:2610.06604v1, Theorem 2, Eqs. (48)-(51), p. 9

import Mathlib
import Definitions.hex_a8.hex_5d.Def_InfoCausalityGW_Info
import Definitions.hex_e8.hex_60.Def_InfoCausalityGW_Behavior

/-!
# The contraction criterion (hypotheses of Theorem 2)

Pompili and Weilenmann, arXiv:2610.06604v1, Sec. III B, Eq. (15) (p. 5) and Sec. V,
Eqs. (48)–(51) (p. 9).
-/

namespace InfoCausalityGW

open scoped BigOperators

noncomputable section

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

/-- The channel `W_xy(b | a) = p(a, b | x, y) / pA(a | x)` from Alice's outcome to Bob's (48). -/
def chanW (P : Behavior IA IB OA OB) (x : IA) (y : IB) (b : OB) (a : OA) : ℝ :=
  P a b x y / margA P a x

/-- Output distribution `(W w)(b) = ∑_a W(b | a) w(a)` of a channel `W` on the input law `w`. -/
def applyChan (W : OB → OA → ℝ) (w : OA → ℝ) (b : OB) : ℝ :=
  ∑ a, W b a * w a

/-- **Contraction criterion** (the hypotheses of Theorem 2): `P` is a normalized non-signalling
behaviour with `pA(a | x) > 0` for all `a, x`, and there are constants `η_xy ≥ 0` with
`∑_y η_xy ≤ 1` for every `x` (50) such that for every `(x, y)` and every distribution `w` of
Alice's outcomes `D(W_xy w ‖ W_xy pA|x) ≤ η_xy D(w ‖ pA|x)` (51). -/
def ContractionCriterion (P : Behavior IA IB OA OB) : Prop :=
  IsNonSignaling P ∧ (∀ a x, 0 < margA P a x) ∧
  ∃ η : IA → IB → ℝ, (∀ x y, 0 ≤ η x y) ∧ (∀ x, ∑ y, η x y ≤ 1) ∧
    ∀ (x : IA) (y : IB) (w : OA → ℝ), IsProbVec w →
      klDiv (applyChan (chanW P x y) w) (applyChan (chanW P x y) (fun a => margA P a x)) ≤
        η x y * klDiv w (fun a => margA P a x)

end

end InfoCausalityGW


