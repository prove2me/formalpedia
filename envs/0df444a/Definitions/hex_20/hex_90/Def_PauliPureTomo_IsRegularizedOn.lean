-- Prove2me | Definitions.hex_20.hex_90.Def_PauliPureTomo_IsRegularizedOn
-- name    : PauliPureTomo_IsRegularizedOn
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:38.212345+00:00
-- url     : https://prove2.me/theorems/2090f196-0b26-5367-968c-8e36146a8aa0
-- title:
--   Definition 6 — $\varphi$-regularized functions; the two readings of “unimodal”
-- statement:
--   Let $I\subseteq\mathbb R$ be an interval and $g:I\to\mathbb R$. For $S\subseteq I$ write $\operatorname{osc}_S(g)=\sup_S g-\inf_S g$. Definition 6 (p. 10): $g$ is **$\varphi$-regularized** on $I$ if for every subinterval $I'=[u,u+w]\subseteq I$,
--   $$\operatorname{osc}_{I'}(g)\le\varphi\cdot\operatorname{osc}_{\{u+w/4,\;u+w/2,\;u+3w/4\}}(g).$$
--
--   The paper never defines **unimodal** and uses it in two senses:
--
--   - **valley-shaped** on $I$: there is $m\in I$ with $g$ nonincreasing on $I\cap(-\infty,m]$ and nondecreasing on $I\cap[m,\infty)$ (monotone functions included). This is what Claim 7 and Fact 9 need ("some minimizer of $g|_J$ lies in …", p. 25).
--   - **at most one turning point** on $I$: $g$ or $-g$ is valley-shaped. This is what Lemma 25(2) and Fact 8 assert ("any interval of length at most $\pi$ contains at most one such extremum in its interior", p. 27); in the valley sense they would be false (e.g. $\sqrt{A-B\cos t}$, $B>0$, has its maximum at $\pi$ inside $[\pi/2,3\pi/2]$).
--
--   **Formalization Note** $\operatorname{osc}_{I'}(g)\le c$ is written as $g(a)-g(b)\le c$ for all $a,b\in I'$, the same condition, which also fails (as an infinite oscillation would) when $g$ is unbounded on $I'$. The degenerate subintervals $w=0$ are included and impose nothing.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Definition 6, p. 10; proof of Claim 7, p. 25; proof of Lemma 25, p. 27

import Mathlib

/-!
# `φ`-regularized functions and the two readings of "unimodal"

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, Definition 6 (p. 10).

Definition 6: `g : I → ℝ` is `φ`-regularized if for every subinterval `[u, u+w] ⊆ I`,
`osc_{[u,u+w]}(g) ≤ φ · osc_{{u+w/4, u+w/2, u+3w/4}}(g)`, where
`osc_S(g) = sup_S g − inf_S g`. Here `osc_{[u,u+w]}(g) ≤ c` is written as
`g a − g b ≤ c` for all `a, b ∈ [u,u+w]`, which is the same condition and is false (as the
`+∞` oscillation would make it) when `g` is unbounded on the subinterval.

"Unimodal" is not defined in the paper. Two readings are needed (see the mission notes):
* `IsValleyOn g I` — there is `m ∈ I` with `g` antitone on `I ∩ (−∞,m]` and monotone on
  `I ∩ [m,∞)` (used by Claim 7 and Fact 9; monotone functions are the cases `m` = an endpoint);
* `IsSingleTurnOn g I` — `g` or `−g` is valley-shaped on `I`, i.e. `g` has at most one turning
  point in `I` (used by Lemma 25(2) and Fact 8, whose proof says "any interval of length at most
  π contains at most one such extremum in its interior").
-/

set_option autoImplicit false
noncomputable section

namespace PauliPureTomo

/-- `osc` of `g` on the three points `u + w/4, u + w/2, u + 3w/4`. -/
def osc3 (g : ℝ → ℝ) (u w : ℝ) : ℝ :=
  max (max (g (u + w / 4)) (g (u + w / 2))) (g (u + 3 * w / 4)) -
    min (min (g (u + w / 4)) (g (u + w / 2))) (g (u + 3 * w / 4))

/-- Definition 6: `g` is `φ`-regularized on `I`. -/
def IsRegularizedOn (φ : ℝ) (g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ u w : ℝ, 0 ≤ w → Set.Icc u (u + w) ⊆ I →
    ∀ a ∈ Set.Icc u (u + w), ∀ b ∈ Set.Icc u (u + w), g a - g b ≤ φ * osc3 g u w

/-- Valley-shaped ("unimodal" in Claim 7 and Fact 9): nonincreasing, then nondecreasing. -/
def IsValleyOn (g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ m ∈ I, AntitoneOn g (I ∩ Set.Iic m) ∧ MonotoneOn g (I ∩ Set.Ici m)

/-- At most one turning point ("unimodal" in Lemma 25(2) and Fact 8): valley- or hill-shaped. -/
def IsSingleTurnOn (g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsValleyOn g I ∨ IsValleyOn (fun t => - g t) I

end PauliPureTomo


