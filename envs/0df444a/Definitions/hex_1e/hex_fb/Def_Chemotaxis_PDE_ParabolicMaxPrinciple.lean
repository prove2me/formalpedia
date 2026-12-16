-- Prove2me | Definitions.hex_1e.hex_fb.Def_Chemotaxis_PDE_ParabolicMaxPrinciple
-- name    : Chemotaxis_PDE_ParabolicMaxPrinciple
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:29.613901+00:00
-- url     : https://prove2.me/theorems/1efb7e61-193c-5df0-9f8c-4d14d18a03a3
-- title:
--   Classical comparison classes for semilinear diffusion on the real line
-- statement:
--   The definitions introduce the time derivative $w_t$, the first spatial derivative $w_x$, the iterated spatial derivative $w_{xx}$ and the operator $\mathcal P w=w_t-w_{xx}$. Strip boundedness means that there exists $M\ge0$ such that $|w(t,x)|\le M$ for every $t\in[0,T]$ and $x\in\mathbb R$. The local Lipschitz condition on $g$ requires that for every $R>0$ there exist $L\ge0$ such that $|g(a)-g(b)|\le L|a-b|$ for all real $a,b$ with $|a|,|b|\le R$.
--
--   Classical subsolutions, supersolutions and linear subsolutions are jointly continuous on $[0,T]\times[-R,R]$ for every real $R$ and possess the ordinary time derivative and the first and second spatial derivatives at points of $(0,T]\times\mathbb R$. Their respective inequalities are
--   $$
--   \mathcal P u\le g(u),\qquad \mathcal P v\ge g(v),\qquad \mathcal P w\le cw\quad\text{where }w>0.
--   $$
--   The exponential weighting is $e^{-\lambda t}w(t,x)$. A time profile $b$ defines the spatially constant function $(t,x)\mapsto b(t)$. The ordinary differential supersolution class requires continuity of this function on the same rectangles and differentiability of $b$ with $b'(t)\ge g(b(t))$ for $0<t\le T$.
--
--   These definitions specify the regularity and inequality hypotheses for whole-line comparison. The linear inequality is restricted to the positive set of a comparison difference, the exponential weighting is used with $\lambda>c$ for strict comparison at positive maxima, and the spatially constant supersolution supplies an upper comparison profile.
-- source:
--   Chemotaxis/PDE/ParabolicMaxPrinciple.lean, lines 23-1562, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
open Set
open scoped Topology
namespace Chemotaxis
namespace PDE
namespace ParabolicMaxPrinciple
/-- Time derivative of a function `u t x`. -/
def dt (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ : ℝ => u τ x) t
/-- First spatial derivative of a function `u t x`. -/
def dx (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y : ℝ => u t y) x
/-- Second spatial derivative of a function `u t x`. -/
def dxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y : ℝ => dx u t y) x
/-- The parabolic operator `∂ₜu - ∂ₓₓu`. -/
def parabolicOp (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  dt u t x - dxx u t x
/-- Boundedness on the finite parabolic strip `[0,T] × ℝ`. -/
def BoundedOnStrip (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u t x| ≤ M
/--
A convenient real-line local Lipschitz hypothesis.

For every closed ball `[-R,R]`, there is a Lipschitz constant `L`.
-/
def LocallyLipschitzReal (g : ℝ → ℝ) : Prop :=
  ∀ R : ℝ,
    0 < R →
      ∃ L : ℝ,
        0 ≤ L ∧
          ∀ a b : ℝ,
            |a| ≤ R →
            |b| ≤ R →
            |g a - g b| ≤ L * |a - b|
/--
Classical subsolution of

`uₜ = uₓₓ + g(u)`,

i.e.

`uₜ - uₓₓ ≤ g(u)`.
-/
structure IsClassicalSubSolution
    (g : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  continuousOn_rect :
    ∀ R : ℝ,
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2)
        (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-R) R)
  time_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun τ : ℝ => u τ x) (dt u t x) t
  space_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun y : ℝ => u t y) (dx u t x) x
  space_second_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun y : ℝ => dx u t y) (dxx u t x) x
  pde_le :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        parabolicOp u t x ≤ g (u t x)
  bounded :
    BoundedOnStrip T u
/--
Classical supersolution of

`uₜ = uₓₓ + g(u)`,

i.e.

`vₜ - vₓₓ ≥ g(v)`.
-/
structure IsClassicalSuperSolution
    (g : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  continuousOn_rect :
    ∀ R : ℝ,
      ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2)
        (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-R) R)
  time_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun τ : ℝ => v τ x) (dt v t x) t
  space_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun y : ℝ => v t y) (dx v t x) x
  space_second_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun y : ℝ => dx v t y) (dxx v t x) x
  pde_ge :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        g (v t x) ≤ parabolicOp v t x
  bounded :
    BoundedOnStrip T v
/--
A positive-part linear subsolution.

This is the Lean-friendly form needed for comparison.  It only requires

`wₜ - wₓₓ ≤ c w`

at points where `w > 0`, which is exactly what follows from a two-sided
Lipschitz condition on `g` when `w = u - v`.
-/
structure IsClassicalLinearSubSolution
    (c : ℝ) (T : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  continuousOn_rect :
    ∀ R : ℝ,
      ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2)
        (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-R) R)
  time_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun τ : ℝ => w τ x) (dt w t x) t
  space_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun y : ℝ => w t y) (dx w t x) x
  space_second_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt (fun y : ℝ => dx w t y) (dxx w t x) x
  pde_le_of_pos :
    ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        0 < w t x →
          parabolicOp w t x ≤ c * w t x
  bounded :
    BoundedOnStrip T w
/--
The exponential barrier

`w̃(t,x) = exp(-λt) w(t,x)`.

For `λ > c`, one obtains a strict inequality at positive maxima.
-/
def expBarrier (lam : ℝ) (w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-(lam * t)) * w t x
/-- Spatially constant function generated by a time profile `bar`. -/
def spatiallyConstant (bar : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t _x => bar t
/--
A spatially constant ODE supersolution.

For an upper comparison function for

`uₜ = uₓₓ + g(u)`,

the correct supersolution inequality is

`bar' ≥ g(bar)`,

i.e.

`g (bar t) ≤ deriv bar t`.
-/
structure IsClassicalODESuperSolution
    (g : ℝ → ℝ) (T : ℝ) (bar : ℝ → ℝ) : Prop where
  continuousOn_rect :
    ∀ R : ℝ,
      ContinuousOn (fun p : ℝ × ℝ => bar p.1)
        (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-R) R)
  time_hasDerivAt :
    ∀ ⦃t : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        HasDerivAt bar (deriv bar t) t
  ode_ge :
    ∀ ⦃t : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
        g (bar t) ≤ deriv bar t
  bounded :
    ∃ M : ℝ,
      0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, |bar t| ≤ M
end ParabolicMaxPrinciple
end PDE
end Chemotaxis
end
end


