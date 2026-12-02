-- Prove2me | Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
-- name    : SquareMaximality_Rectangle_Reduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:04:52.355136+00:00
-- url     : https://prove2.me/theorems/04f50b5c-600c-5c99-9603-0994d4eaeefa
-- title:
--   Reduction
-- statement:
--   Definitions and structural lemmas for Reduction, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Rectangle
def residualSum (R : ℕ → ℕ → ℝ) (a t u : ℕ) : ℝ :=
  ∑ v ∈ Finset.Ico t u, R a v
structure AnalyticInputs (κ : ℝ) where
  C : ℕ → ℝ
  epsilon : ℕ → ℝ
  residual : ℕ → ℕ → ℝ
  alpha : ℝ
  logDeterminant : ℕ → ℕ → ℝ
  logProduct : ℕ → ℕ → ℝ
  /-- Matrix--Tree interface for this reduction layer. -/
  matrixTreeLog : ∀ {a t : ℕ}, 0 < a → 0 < t →
    Real.log (tauRect a t : ℝ) = logDeterminant a t
  /-- Rectangular determinant/product interface for this reduction layer. -/
  rectangularProductLog : ∀ {a t : ℕ}, 0 < a → 0 < t →
    logDeterminant a t = logProduct a t
  hyperbolicIncrement : ∀ {a t : ℕ}, 0 < a → 0 < t →
    logProduct a (t + 1) - logProduct a t = C a + residual a t
  cError : ∀ {a : ℕ}, 0 < a →
    C a = (a : ℝ) * κ - alpha - epsilon a
  epsilon_nonneg : ∀ {a : ℕ}, 0 < a → 0 ≤ epsilon a
  /-- Division-free form of `ε_a/a` being nonincreasing. -/
  epsilon_scaled_antitone : ∀ {a b : ℕ}, 0 < a → a ≤ b →
    (a : ℝ) * epsilon b ≤ (b : ℝ) * epsilon a
  residual_nonneg : ∀ {a t : ℕ}, 0 < a → 0 < t → 0 ≤ residual a t
  /-- The `K ≤ 1/32` part of equation `residual-bound`. -/
  residualInterval_lt_one_thirtysecond : ∀ {a t u : ℕ},
    0 < a → a ≤ t → t < u →
      residualSum residual a t u < (1 : ℝ) / 32
  one_thirtysecond_lt_alpha : (1 : ℝ) / 32 < alpha
  /-- The special residual `R_{a+1}(a) < 1/4` in the square-growth branch. -/
  secondDiagonalResidual_lt_quarter : ∀ {a : ℕ}, 0 < a →
    residual (a + 1) a < (1 : ℝ) / 4
  /-- The explicit margin `1/32 + 1/4 < 2α`. -/
  diagonalMargin : (1 : ℝ) / 32 + (1 : ℝ) / 4 < 2 * alpha
namespace AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
end AnalyticInputs
end SquareMaximality.Rectangle


