-- Prove2me | Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
-- name    : CortildKetels2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:09:35.402119+00:00
-- url     : https://prove2.me/theorems/c675fe86-cca1-511f-a482-65160ecbda00
-- title:
--   L-smooth functions, the PL inequality, the GD rate phi, gradient descent, weak convexity, prox and subdifferential
-- statement:
--   On a real Hilbert space E: LSmooth L f means f is differentiable with L-Lipschitz gradient. PLIneq mu f means f is bounded below and f(x) - inf f <= |grad f(x)|^2/(2 mu) for all x. StronglyConvexGrad is the gradient form (SC) of strong convexity. TwoPointPL is the two-point inequality of Lemma 2.1. gdRate L mu gamma is the factor phi(gamma) of Theorem 3.1 ((1 - gamma mu)^2 for gamma L <= 1, 1 - gamma mu (3 - gamma L - mu/L) for 1 <= gamma L <= 2 - mu/L, (1 - gamma L)^2 above). gdIter is gradient descent x_(k+1) = x_k - gamma_k grad f(x_k). WeaklyConvex m f means f + (m/2)|.|^2 is convex. For h : E -> EReal: ConvexExt is convexity, ProperExt means finite somewhere and never -infinity, subdiff h z is the convex subdifferential, and IsProx h gamma v p means p minimizes h(z) + |z - v|^2/(2 gamma), i.e. p = prox_(gamma h)(v).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Section 1 (PL, SC), Lemma 2.1, Theorem 3.1, Section 4 (weak convexity, PGD, prox, subdifferential)

import Mathlib

/-!
# Definitions for Cortild and Ketels (2026), arXiv:2612.26582

"Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality".
`E` is a real Hilbert space (a complete real inner product space), as in the paper.
-/

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient

namespace CortildKetels2026

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `f` is `L`-smooth: differentiable with an `L`-Lipschitz gradient. -/
def LSmooth (L : ℝ) (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖

/-- The Polyak-Lojasiewicz inequality (PL) with parameter `μ`:
`f x - inf f ≤ ‖∇ f x‖² / (2μ)` for all `x`. As in the paper, `inf f` is a real number, which is
recorded by the hypothesis that `f` is bounded below. -/
def PLIneq (μ : ℝ) (f : E → ℝ) : Prop :=
  BddBelow (Set.range f) ∧ ∀ x, f x - (⨅ y, f y) ≤ ‖∇ f x‖ ^ 2 / (2 * μ)

/-- Strong convexity in the gradient form (SC) used in the paper. -/
def StronglyConvexGrad (μ : ℝ) (f : E → ℝ) : Prop :=
  ∀ x y, f y - f x ≥ ⟪∇ f x, y - x⟫ + μ / 2 * ‖x - y‖ ^ 2

/-- The two-point inequality of Lemma 2.1. -/
def TwoPointPL (L μ : ℝ) (f : E → ℝ) : Prop :=
  ∀ x y, f y - f x
      + (max (Real.sqrt (2 * μ * (f y - ⨅ z, f z)) - L * ‖y - x + (1 / L) • ∇ f x‖) 0) ^ 2
        / (2 * (L - μ))
    ≤ -‖∇ f x‖ ^ 2 / (2 * L) + L / 2 * ‖y - x + (1 / L) • ∇ f x‖ ^ 2

/-- The per-step factor `φ(γ)` of Theorem 3.1. -/
noncomputable def gdRate (L μ γ : ℝ) : ℝ :=
  if γ * L ≤ 1 then (1 - γ * μ) ^ 2
  else if γ * L ≤ 2 - μ / L then 1 - γ * μ * (3 - γ * L - μ / L)
  else (1 - γ * L) ^ 2

/-- Gradient descent (GD): `x_{k+1} = x_k - γ_k ∇ f (x_k)`. -/
noncomputable def gdIter (f : E → ℝ) (γ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => gdIter f γ x₀ k - γ k • ∇ f (gdIter f γ x₀ k)

/-- `f` is `m`-weakly convex: `f + (m/2)‖·‖²` is convex. -/
def WeaklyConvex (m : ℝ) (f : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ fun x => f x + m / 2 * ‖x‖ ^ 2

/-- Convexity of an extended-real-valued function. -/
def ConvexExt (h : E → EReal) : Prop :=
  ∀ x y (t : ℝ), 0 ≤ t → t ≤ 1 →
    h (t • x + (1 - t) • y) ≤ (t : EReal) * h x + ((1 - t : ℝ) : EReal) * h y

/-- Proper: finite somewhere and never `-∞`. -/
def ProperExt (h : E → EReal) : Prop :=
  (∃ z, h z ≠ ⊤) ∧ ∀ z, h z ≠ ⊥

/-- The convex subdifferential `∂h(z)`. -/
def subdiff (h : E → EReal) (z : E) : Set E :=
  {g | ∀ w, h z + ((⟪g, w - z⟫ : ℝ) : EReal) ≤ h w}

/-- `p` is the proximal point `prox_{γ h}(v)`: it minimizes `h z + ‖z - v‖² / (2γ)`. -/
def IsProx (h : E → EReal) (γ : ℝ) (v p : E) : Prop :=
  ∀ z, h p + ((‖p - v‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤ h z + ((‖z - v‖ ^ 2 / (2 * γ) : ℝ) : EReal)

end CortildKetels2026


