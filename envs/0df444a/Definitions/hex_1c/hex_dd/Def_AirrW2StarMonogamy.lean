-- Prove2me | Definitions.hex_1c.hex_dd.Def_AirrW2StarMonogamy
-- name    : AirrW2StarMonogamy
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:42:59.972727+00:00
-- url     : https://prove2.me/theorems/1cdd6343-6129-52b9-bb85-37c9ecc26843
-- title:
--   Weighted Star Half-Laplacian $\lambda^*(w)$, Rotated-SOCP Star Body $\mathcal{M}_k^\downarrow$, and Polymatroid LP
-- statement:
--   Exact real definitions of the weighted star half-Laplacian Rayleigh quotient `starHalfLapQuad`, largest eigenvalue `lambdaStar w`, the nonlinear rotated-SOCP star-monogamy marginal body `InStarMonogamyBody x`, and the all-subset polymatroid star LP `InPolymatroidStarLP x`.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-1HPCTNM8W29W0V4P`](https://airr.science/papers/ARR-2026-1HPCTNM8W29W0V4P/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1HPCTNM8W29W0V4P, https://airr.science/papers/ARR-2026-1HPCTNM8W29W0V4P/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-1HPCTNM8W29W0V4P)
  Exact Weighted Star Monogamy for Quantum Max-Cut: Secular Law, Rotated-SOCP Duality & LP Gap
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace AirrW2StarMonogamy

open Finset

/-- Rayleigh quadratic form `v^T ((1/2) L(K_{1,k}, w)) v = (1/2) ∑_{j=1}^k w_j (v_0 - v_{j+1})^2`
    of the half-Laplacian of the weighted star `K_{1,k}`. -/
noncomputable def starHalfLapQuad {k : ℕ} (w : Fin k → ℝ) (v : Fin (k + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin k, w j * (v 0 - v j.succ) ^ 2

/-- Squared Euclidean norm `∑_{i=0}^k v_i^2`. -/
noncomputable def normSq {k : ℕ} (v : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), (v i) ^ 2

/-- Exact largest eigenvalue `λ*(w) = λ_max((1/2) L(K_{1,k}, w))` via the Rayleigh quotient. -/
noncomputable def lambdaStar {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin (k + 1) → ℝ, normSq v = 1 ∧ r = starHalfLapQuad w v }

/-- The exact rotated-SOCP nonlinear star-monogamy marginal body `M_k^↓`:
    `x ∈ M_k^↓` iff `x >= 0` and `∃ t >= 0, t^2 + ∑_j (max(√x_j - t, 0))^2 <= 1/2`. -/
def InStarMonogamyBody {k : ℕ} (x : Fin k → ℝ) : Prop :=
  (∀ j : Fin k, 0 ≤ x j) ∧
  ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 + ∑ j : Fin k, (max (Real.sqrt (x j) - t) 0) ^ 2 ≤ 1 / 2

/-- The exponential all-subset polymatroid star LP polytope:
    `x ∈ [0, 1]^k` and `∑_{j ∈ S} x_j <= (|S| + 1) / 2` for every nonempty `S ⊆ Fin k`. -/
def InPolymatroidStarLP {k : ℕ} (x : Fin k → ℝ) : Prop :=
  (∀ j : Fin k, 0 ≤ x j ∧ x j ≤ 1) ∧
  ∀ S : Finset (Fin k), S.Nonempty → ∑ j ∈ S, x j ≤ ((S.card : ℝ) + 1) / 2

end AirrW2StarMonogamy


