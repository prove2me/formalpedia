-- Prove2me | Definitions.hex_2d.hex_ba.Def_PurifMetrology_msem
-- name    : PurifMetrology_msem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:17.530389+00:00
-- url     : https://prove2.me/theorems/2dbafa46-8cfb-5799-8f5c-0fa63fcdc798
-- title:
--   Eq. (1) — POVMs, estimators and the mean squared error matrix
-- statement:
--   A POVM with finitely many outcomes is a family {M_ℓ} of positive semidefinite operators with Σ_ℓ M_ℓ = 1; on a state ρ it gives the outcome law p(ℓ) = Tr(ρ M_ℓ). For an estimator θ̂ : outcomes → ℝ^m and a law p, the mean is E[θ̂] = Σ_ℓ p(ℓ) θ̂(ℓ) and the mean squared error matrix at θ is (Eq. (1))
--
--   V_ij = Σ_ℓ (θ̂(ℓ)_i − θ_i)(θ̂(ℓ)_j − θ_j) p(ℓ).
--
--   **Formalization Note** Outcome sets are finite. Estimates are vectors of ℝ^m (the paper's Preliminaries say an estimator maps outcomes to Θ; its Theorem 2 estimator is an average of per-copy estimates in ℝ^m).
-- source:
--   arXiv:2605.03975v3, Eq. (1), p. 2

import Mathlib

/-!
# POVMs, estimators and the mean squared error matrix, Eq. (1)

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3, Eq. (1),
p. 2.

A measurement with finitely many outcomes `ℓ ∈ O` and an estimator `θ̂ : O → ℝ^m` induce the outcome
law `p(ℓ) = Tr(ρ_θ M_ℓ)`.  For a law `p` the mean of the estimator is `Σ_ℓ p(ℓ) θ̂(ℓ)` and the MSEM
at `θ` is `V_ij = Σ_ℓ (θ̂(ℓ)_i − θ_i)(θ̂(ℓ)_j − θ_j) p(ℓ)`.
-/

namespace PurifMetrology

open Matrix
open scoped ComplexOrder

/-- A POVM with finitely many outcomes: positive semidefinite elements summing to `1`. -/
def IsPOVM {O n : Type*} [Fintype O] [Fintype n] [DecidableEq n] (M : O → Matrix n n ℂ) : Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-- The outcome law `ℓ ↦ Tr(ρ M_ℓ)` of a POVM on a state `ρ`. -/
noncomputable def outcomeLaw {O n : Type*} [Fintype n] (ρ : Matrix n n ℂ)
    (M : O → Matrix n n ℂ) (ℓ : O) : ℝ :=
  (ρ * M ℓ).trace.re

/-- The mean `E[θ̂] = Σ_ℓ p(ℓ) θ̂(ℓ)` of an estimator under the outcome law `p`. -/
noncomputable def estMean {O : Type*} [Fintype O] {m : ℕ} (p : O → ℝ)
    (est : O → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∑ ℓ, p ℓ • est ℓ

/-- The mean squared error matrix of Eq. (1) at `θ`:
`V_ij = Σ_ℓ (θ̂(ℓ)_i − θ_i)(θ̂(ℓ)_j − θ_j) p(ℓ)`. -/
noncomputable def msem {O : Type*} [Fintype O] {m : ℕ} (p : O → ℝ)
    (est : O → EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ ℓ, (est ℓ i - θ i) * (est ℓ j - θ j) * p ℓ

end PurifMetrology


