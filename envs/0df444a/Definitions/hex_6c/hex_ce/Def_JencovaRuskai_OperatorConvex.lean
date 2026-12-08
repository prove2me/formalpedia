-- Prove2me | Definitions.hex_6c.hex_ce.Def_JencovaRuskai_OperatorConvex
-- name    : JencovaRuskai_OperatorConvex
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:19.170285+00:00
-- url     : https://prove2.me/theorems/6cce91e5-6631-5f2f-974c-17fedf1c72a5
-- title:
--   Operator convex and operator concave functions on $[0,\infty)$; density matrices
-- statement:
--   A function $f:[0,\infty)\to\mathbb R$ (represented by $f:\mathbb R\to\mathbb R$; only its values on $[0,\infty)$ enter) is **operator convex** if for every dimension $k$, all positive semidefinite $X,Y\in M_k$ and $\mu\in[0,1]$, $f(\mu X+(1-\mu)Y)\le\mu f(X)+(1-\mu)f(Y)$ in the Loewner order, matrix functions by the spectral theorem; **operator concave** with the reverse inequality. A **density matrix** is positive semidefinite with trace one.
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Lemma 4, p. 8

import Mathlib

set_option autoImplicit false

/-!
# Operator convex and operator concave functions on `[0, ∞)`; density matrices

Jenčová and Ruskai, arXiv:0903.2895v4, Lemma 4 (p. 8).

A function `f : [0, ∞) → ℝ` is represented by `f : ℝ → ℝ`; only its values on `[0, ∞)` enter,
because it is applied by the functional calculus `cfc` to positive semidefinite matrices only.
-/

noncomputable section

namespace JencovaRuskai

open Matrix
open scoped ComplexOrder

/-- `f` is operator convex on `[0, ∞)`: for every dimension `k`, all positive semidefinite
`X, Y ∈ M_k` and `μ ∈ [0, 1]`, `f(μX + (1−μ)Y) ≤ μ f(X) + (1−μ) f(Y)` in the Loewner order. -/
def OperatorConvexOnNonneg (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (X Y : Matrix (Fin k) (Fin k) ℂ), X.PosSemidef → Y.PosSemidef →
    ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      (μ • cfc f X + (1 - μ) • cfc f Y - cfc f (μ • X + (1 - μ) • Y)).PosSemidef

/-- `f` is operator concave on `[0, ∞)`: `f(μX + (1−μ)Y) ≥ μ f(X) + (1−μ) f(Y)` in the
Loewner order for positive semidefinite `X, Y` of every dimension and `μ ∈ [0, 1]`. -/
def OperatorConcaveOnNonneg (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (X Y : Matrix (Fin k) (Fin k) ℂ), X.PosSemidef → Y.PosSemidef →
    ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      (cfc f (μ • X + (1 - μ) • Y) - (μ • cfc f X + (1 - μ) • cfc f Y)).PosSemidef

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensityMatrix {n : Type} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  A.PosSemidef ∧ Matrix.trace A = 1

end JencovaRuskai


