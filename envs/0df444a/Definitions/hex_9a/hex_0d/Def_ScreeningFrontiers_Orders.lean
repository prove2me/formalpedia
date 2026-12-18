-- Prove2me | Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
-- name    : ScreeningFrontiers_Orders
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:49.911572+00:00
-- url     : https://prove2.me/theorems/9a0d19f9-5ae0-50be-8b04-2e41fc5d2d0b
-- title:
--   Surplus and elasticity orders, surplus-elasticity and strong frontiers (§3.1–3.2)
-- statement:
--   In type space (eqs. (1), (2), p. 12): $x\preceq_{surplus}y$ iff $v(x,t)\le v(y,t)$ for all $t\in[\underline t,\overline t]$, strict ($\prec$) iff $v(x,t)<v(y,t)$ for all interior $t$; $x\preceq_{elasticity}y$ iff $\tfrac{d}{dt}\log v(x,t)\ge\tfrac{d}{dt}\log v(y,t)$ for all $t$ (with the outside option of elasticity $+\infty$), strict on interior types. A **surplus-elasticity frontier** is a compact $X^\star$ such that $v>0$ off the outside option, every $x\notin X^\star$ ($x\ne\emptyset$) is dominated in both orders by some element of $X^\star$, and $X^\star=\{x_s\}_{s\in S}$, $S\subseteq\mathbb R$, with $x_s\prec_{surplus}x_{s'}$ and $x_s\succ_{elasticity}x_{s'}$ for $s<s'$. A menu has the **ordered incremental elasticity property** if it is strictly surplus-ordered, its increments $v(x_{s'},t)-v(x_s,t)$ are nondecreasing in $t$, and $\tfrac{d}{dt}\log(v(x_{s_2})-v(x_{s_1}))<\tfrac{d}{dt}\log(v(x_{s_3})-v(x_{s_2}))$ on interior types for $s_1<s_2<s_3$ (footnote 17). A **strong frontier** is a surplus-elasticity frontier $X^\star$ whose menu $X^\star\cup\{\emptyset\}$ has this property.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 2, pp. 11–12; Section 3.1, p. 12; Section 3.2, p. 16

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set

namespace ScreeningFrontiers

variable {X : Type*}

/-- The surplus order `x ⪯surplus y` (arXiv:2602.20087v2, p. 11), in its type-space form (1),
p. 12: `v(x,t) ≤ v(y,t)` for all `t ∈ [t̲, t̄]`.

**Formalization Note.** The paper defines it by `P(x,q) ≤ P(y,q)` for all quantiles `q`, where
`P(x,q) = v(x, F⁻¹(1 − q))`; since `F` is a strictly increasing bijection `[t̲,t̄] → [0,1]` the two
are equivalent, and the type-space form does not depend on `F`. -/
def surplusLE (v : X → ℝ → ℝ) (tl th : ℝ) (x y : X) : Prop :=
  ∀ t ∈ Icc tl th, v x t ≤ v y t

/-- The strict surplus order `x ≺surplus y` (arXiv:2602.20087v2, p. 12): the inequality holds
strictly for every `q ∈ (0,1)`, i.e. for every interior type `t ∈ (t̲, t̄)`. -/
def surplusLT (v : X → ℝ → ℝ) (tl th : ℝ) (x y : X) : Prop :=
  ∀ t ∈ Ioo tl th, v x t < v y t

/-- The elasticity order `x ⪯elasticity y`, i.e. `η(x,q) ≤ η(y,q)` for all `q`
(arXiv:2602.20087v2, p. 11), in its type-space form (2), p. 12:
`d/dt log v(x,t) ≥ d/dt log v(y,t)` for all `t ∈ [t̲, t̄]`, where `d/dt log v = vt / v`. The outside
option `o` has elasticity `+∞` (footnote 12): every `x` satisfies `x ⪯elasticity o`, and
`o ⪯elasticity y` only for `y = o`. -/
def elasLE (v vt : X → ℝ → ℝ) (o : X) (tl th : ℝ) (x y : X) : Prop :=
  y = o ∨ (x ≠ o ∧ ∀ t ∈ Icc tl th, vt y t / v y t ≤ vt x t / v x t)

/-- The strict elasticity order `x ≺elasticity y` (`η(x,q) < η(y,q)` for all `q ∈ (0,1)`,
arXiv:2602.20087v2, p. 12): `d/dt log v(x,t) > d/dt log v(y,t)` for all `t ∈ (t̲, t̄)`, with the
convention `η(o, ·) = +∞`. -/
def elasLT (v vt : X → ℝ → ℝ) (o : X) (tl th : ℝ) (x y : X) : Prop :=
  (y = o ∧ x ≠ o) ∨ (x ≠ o ∧ y ≠ o ∧ ∀ t ∈ Ioo tl th, vt y t / v y t < vt x t / v x t)

/-- The log-derivative in `t` of the incremental value `v(y,t) − v(x,t)`:
`(v_t(y,t) − v_t(x,t)) / (v(y,t) − v(x,t))` (arXiv:2602.20087v2, footnote 17, p. 16, and Lemma 5,
p. 46). -/
noncomputable def incLogDeriv (v vt : X → ℝ → ℝ) (x y : X) (t : ℝ) : ℝ :=
  (vt y t - vt x t) / (v y t - v x t)

/-- A surplus-elasticity frontier (arXiv:2602.20087v2, Section 3.1, p. 12): a compact `Xs ⊆ X` with
(i) domination: every `x ∉ Xs` (other than the outside option, which every menu contains) is
weakly dominated by some `y ∈ Xs` in both the surplus and the elasticity order; (ii) anti-chain:
`Xs = {x_s}_{s ∈ S}` for some `S ⊆ ℝ` with `x_s ≺surplus x_{s'}` and `x_s ≻elasticity x_{s'}` for
`s < s'`. The first clause is the standing positivity `v(x,t) > 0` for `x ≠ ∅` under which the
elasticity comparisons are defined (p. 12). -/
def IsSEFrontier [TopologicalSpace X] (v vt : X → ℝ → ℝ) (o : X) (tl th : ℝ) (Xs : Set X) : Prop :=
  (∀ x, x ≠ o → ∀ t ∈ Icc tl th, 0 < v x t) ∧
  IsCompact Xs ∧
  (∀ x, x ∉ Xs → x ≠ o → ∃ y ∈ Xs, surplusLE v tl th x y ∧ elasLE v vt o tl th x y) ∧
  ∃ (S : Set ℝ) (ξ : ℝ → X), Xs = ξ '' S ∧
    ∀ s ∈ S, ∀ s' ∈ S, s < s' →
      surplusLT v tl th (ξ s) (ξ s') ∧ elasLT v vt o tl th (ξ s') (ξ s)

/-- The ordered incremental elasticity property of a menu `Y` (arXiv:2602.20087v2, Section 3.2,
eq. (7), p. 16), in its type-space form (footnote 17): `Y = {x_s}_{s ∈ S}` is strictly ordered by
surplus, every incremental demand curve is downward sloping (`v(x_{s'},t) − v(x_s,t)` is
nondecreasing in `t` for `s < s'`), and for `s₁ < s₂ < s₃`
`d/dt log(v(x_{s₂},t) − v(x_{s₁},t)) < d/dt log(v(x_{s₃},t) − v(x_{s₂},t))` for all `t ∈ (t̲, t̄)`
(equivalently `η(x_{s₂},q | x_{s₁}) > η(x_{s₃},q | x_{s₂})` for all `q ∈ (0,1)`). -/
def HasOIE (v vt : X → ℝ → ℝ) (tl th : ℝ) (Y : Set X) : Prop :=
  ∃ (S : Set ℝ) (ξ : ℝ → X), Y = ξ '' S ∧
    (∀ s ∈ S, ∀ s' ∈ S, s < s' → surplusLT v tl th (ξ s) (ξ s')) ∧
    (∀ s ∈ S, ∀ s' ∈ S, s < s' → MonotoneOn (fun t => v (ξ s') t - v (ξ s) t) (Icc tl th)) ∧
    (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, s₁ < s₂ → s₂ < s₃ → ∀ t ∈ Ioo tl th,
      incLogDeriv v vt (ξ s₁) (ξ s₂) t < incLogDeriv v vt (ξ s₂) (ξ s₃) t)

/-- A strong frontier (arXiv:2602.20087v2, p. 16): a surplus-elasticity frontier whose menu (with
the outside option, which every menu contains, footnote 11) has the ordered incremental elasticity
property. -/
def IsStrongFrontier [TopologicalSpace X] (v vt : X → ℝ → ℝ) (o : X) (tl th : ℝ) (Xs : Set X) : Prop :=
  IsSEFrontier v vt o tl th Xs ∧ HasOIE v vt tl th (insert o Xs)

end ScreeningFrontiers


