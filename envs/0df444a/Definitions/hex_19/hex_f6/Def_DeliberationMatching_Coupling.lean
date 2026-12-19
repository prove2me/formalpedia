-- Prove2me | Definitions.hex_19.hex_f6.Def_DeliberationMatching_Coupling
-- name    : DeliberationMatching_Coupling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:19.763246+00:00
-- url     : https://prove2.me/theorems/19f6109b-d5b0-55de-a288-5d171d436b2e
-- title:
--   Couplings of the laws $D_X$, $D_Y$, counter-monotonicity and the objective of a coupling
-- statement:
--   $D_X$ and $D_Y$ are finitely supported probability distributions on $\mathbb R$. A **coupling** is a finitely supported nonnegative weight $\pi$ on $\mathbb R^2$ with marginals $D_X$ and $D_Y$. It is **counter-monotone** if no two support points $(x_1,y_1),(x_2,y_2)$ have $x_1<x_2$ and $y_1<y_2$. Its objective is
--   $$\Phi_R(\pi)=\mathbb E_\pi\big[x+(R+1)y+R\,Z_{\min}(x,y)\big],$$
--   where $Z_{\min}$ is Eq. (10) with $\|X\|_\infty=\max_{\operatorname{supp}D_X}|x|$, $\|Y\|_\infty=\max_{\operatorname{supp}D_Y}|y|$ and $\|X+Y\|_\infty=\max_{(x,y)\in\operatorname{supp}\pi}|x+y|$.
--
--   **Formalization Note** The paper's coupling is a joint assignment $\{(X(v),Y(v))\}$ preserving $D_X,D_Y$ under $\rho$; its law is such a $\pi$. Counter-monotonicity uses the strict premise $x_1<x_2$ (see Lemma 5.3).
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 5.3, p. 14 (PDF 16); Lemma 5.3

import Mathlib

set_option autoImplicit false

namespace DeliberationMatching

/-- A finitely supported **probability distribution on `ℝ`** (the law `D_X` of `X` or `D_Y` of `Y`
under the voter mass): nonnegative weights summing to `1`.

arXiv:2511.00986v2, Section 5.2, p. 12 (PDF 14): "X, Y : V → ℝ … determine f(AC), f(CB) through
their one-dimensional distributions, denoted D_X, D_Y". -/
def IsFinDist (P : ℝ →₀ ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ P.sum (fun _ m => m) = 1

open scoped Classical in
/-- `π` is a **coupling** of `P` and `Q`: a nonnegative finitely supported weight on `ℝ × ℝ` whose
marginals are `P` and `Q`.

arXiv:2511.00986v2, Section 5.3, p. 14 (PDF 16): "We define a coupling of X and Y to be any joint
assignment {(X(v), Y(v)) : v ∈ V} that preserves the distributions D_X, D_Y under ρ." -/
def IsCoupling (P Q : ℝ →₀ ℝ) (π : (ℝ × ℝ) →₀ ℝ) : Prop :=
  (∀ p, 0 ≤ π p) ∧
  (∀ x, π.sum (fun p m => if p.1 = x then m else 0) = P x) ∧
  (∀ y, π.sum (fun p m => if p.2 = y then m else 0) = Q y)

/-- `π` is **counter-monotone**: no two support points `(x₁, y₁)`, `(x₂, y₂)` have `x₁ < x₂` and
`y₁ < y₂`; i.e. `x₁ < x₂ → y₁ ≥ y₂` on the support.

arXiv:2511.00986v2, Lemma 5.3, p. 14 (PDF 16): "coupled counter-monotonically: if X(v₁) ⩽ X(v₂)
then Y(v₁) ⩾ Y(v₂)"; p. 15 (PDF 17): "as long as the coupling involves pairs … with x₁ < x₂ and
y₁ < y₂, swapping them … does not increase EZ".

**Formalization Note.** The premise is strict (`x₁ < x₂`); see Lemma 5.3's item for why the
printed non-strict premise is read this way. -/
def IsCounterMonotone (π : (ℝ × ℝ) →₀ ℝ) : Prop :=
  ∀ p ∈ π.support, ∀ q ∈ π.support, p.1 < q.1 → q.2 ≤ p.2

/-- `max_{x ∈ supp P} |x|`: the sup-norm of a variable with finitely supported law `P`. -/
noncomputable def lawSupNorm (P : ℝ →₀ ℝ) : ℝ :=
  ((P.support.sup fun x => ‖x‖₊ : NNReal) : ℝ)

/-- The objective `Φ_R` of a coupling `π` of `P = D_X` and `Q = D_Y`:
`Φ_R(π) = E_π[x + (R + 1) y + R · Z_min(x, y)]`, where `Z_min` is Eq. (10) with
`∥X∥∞ = max_{supp P} |x|`, `∥Y∥∞ = max_{supp Q} |y|` and `∥X + Y∥∞ = max_{(x,y) ∈ supp π} |x + y|`.

arXiv:2511.00986v2, Section 5.2, p. 14 (PDF 16) and Lemma 5.3, p. 14 (PDF 16). -/
noncomputable def couplingPhi (R : ℝ) (P Q : ℝ →₀ ℝ) (π : (ℝ × ℝ) →₀ ℝ) : ℝ :=
  π.sum (fun p m => m * (p.1 + (R + 1) * p.2 + R *
    max (max ((lawSupNorm P + p.1) / 2) ((lawSupNorm Q - p.2) / 2))
      ((((π.support.sup fun q => ‖q.1 + q.2‖₊ : NNReal) : ℝ) + p.1 - p.2) / 2)))

end DeliberationMatching


