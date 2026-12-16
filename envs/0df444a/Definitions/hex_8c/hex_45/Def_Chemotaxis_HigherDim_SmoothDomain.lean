-- Prove2me | Definitions.hex_8c.hex_45.Def_Chemotaxis_HigherDim_SmoothDomain
-- name    : Chemotaxis_HigherDim_SmoothDomain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:19.951042+00:00
-- url     : https://prove2.me/theorems/8c45a08f-9b4d-5db0-a194-7313699d1c13
-- title:
--   Smooth bounded domains and homogeneous Neumann data
-- statement:
--   The domain $\Omega\subseteq\mathbb R^n$ is open, bounded and connected. It is described by a global $C^\infty$ function $\phi$ satisfying
--
--   $$\Omega=\{x\in\mathbb R^n\mid\phi(x)<0\},\qquad \nabla\phi(x)\ne0\quad\text{whenever }\phi(x)=0.$$
--
--   For a scalar function $u$, the homogeneous Neumann condition is
--
--   $$D_{\overline\Omega}u(x)[\nabla\phi(x)]=0\qquad\text{for every }x\in\partial\Omega.$$
--
--   The defining function specifies the smooth boundary and an outward normal direction. The boundary condition imposes a vanishing normal derivative taken within $\overline\Omega$, without requiring a unit normal.
-- source:
--   Chemotaxis/HigherDim/SmoothDomain.lean, lines 21-36, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff
namespace Chemotaxis.HigherDim
/-- A bounded connected domain `Ω ⊆ ℝⁿ` with `C^∞` boundary, presented by a global
`C^∞` defining function `φ`: `Ω = {φ < 0}` and `∇φ ≠ 0` on `{φ = 0}`. -/
structure IsSmoothBoundedDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  isConnected : IsConnected Ω
  smooth : ContDiff ℝ ∞ φ
  eq_sublevel : Ω = {x | φ x < 0}
  gradient_ne_zero : ∀ x, φ x = 0 → gradient φ x ≠ 0
/-- The homogeneous Neumann condition `∇u · ∇φ = 0` on `∂Ω`, with the derivative of `u` taken
within `Ω̄`. -/
def NeumannBC {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, fderivWithin ℝ u (closure Ω) x (gradient φ x) = 0
end Chemotaxis.HigherDim
end


