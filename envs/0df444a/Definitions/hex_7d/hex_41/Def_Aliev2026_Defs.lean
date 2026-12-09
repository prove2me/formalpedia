-- Prove2me | Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
-- name    : Aliev2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:06:12.711895+00:00
-- url     : https://prove2.me/theorems/7d41febd-a0f1-5702-9cbc-1b91534df7a0
-- title:
--   Definitions: cone ridge arguments, Lagrange weights at 0, ridge sums, wild profiles
-- statement:
--   The ridge argument x1 + t x2 + t^2 x3 for the cone direction (1, t, t^2); the Lagrange weights at 0, w_k = prod_{j != k} t_j / (t_j - t_k); the predicate that F is a sum of ridge functions along the directions (1, t_k, t_k^2) with profiles satisfying a property; the target P(x) = x2^2; and the wild profiles h_k(u) = w_k t_k^2 D(u)^2 for a Q-derivation D.
-- source:
--   R. A. Aliev, A Counterexample to a Smoothness Problem for Sums of Ridge Functions, arXiv:2612.10456v1 (2026), Sections 2 and 3

import Mathlib

/-!
# Definitions for Aliev (2026), *A Counterexample to a Smoothness Problem for Sums of Ridge Functions*

Source: Rashid A. Aliev, arXiv:2612.10456v1 (2026), Sections 2 and 3.

Points of `ℝ³` are functions `x : Fin 3 → ℝ`, with the paper's `(x₁, x₂, x₃)` shifted to
`(x 0, x 1, x 2)`. The directions are `aᵏ = (1, t_k, t_k²)` on the quadratic cone, so the ridge
argument is `aᵏ · x = x₁ + t_k x₂ + t_k² x₃`. A `ℚ`-derivation of `ℝ` is an additive map satisfying
the Leibniz rule; in Mathlib this is `Derivation ℚ ℝ ℝ` (additivity forces `ℚ`-linearity).
-/

namespace Aliev2026

/-- The ridge argument `a · x = x₁ + t x₂ + t² x₃` for the direction `a = (1, t, t²)`. -/
def ridgeArg (t : ℝ) (x : Fin 3 → ℝ) : ℝ := x 0 + t * x 1 + t ^ 2 * x 2

/-- The Lagrange weight at `0` for the nodes `t`: `w_k = ∏_{j ≠ k} t_j / (t_j - t_k)`. -/
noncomputable def lagrangeWeight {n : ℕ} (t : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase k, t j / (t j - t k)

/-- `F` is a sum of ridge functions along the directions `(1, t_k, t_k²)` whose profiles all
satisfy the property `P`: `F(x) = ∑_k g_k(aᵏ · x)` for some `g_k` with `P g_k`. -/
def IsRidgeSum {m : ℕ} (t : Fin m → ℝ) (P : (ℝ → ℝ) → Prop) (F : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ g : Fin m → ℝ → ℝ, (∀ k, P (g k)) ∧ ∀ x, F x = ∑ k, g k (ridgeArg (t k) x)

/-- The target polynomial `P(x) = x₂²`. -/
def target (x : Fin 3 → ℝ) : ℝ := x 1 ^ 2

/-- The paper's wild profiles `h_k(u) = w_k t_k² D(u)²` built from a `ℚ`-derivation `D`. -/
noncomputable def wildProfile {n : ℕ} (D : Derivation ℚ ℝ ℝ) (t : Fin n → ℝ) (k : Fin n) (u : ℝ) :
    ℝ :=
  lagrangeWeight t k * t k ^ 2 * D u ^ 2

end Aliev2026


