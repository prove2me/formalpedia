-- Prove2me | Definitions.hex_cd.hex_c2.Def_PauliPureTomo_QueryAlg
-- name    : PauliPureTomo_QueryAlg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:39.007529+00:00
-- url     : https://prove2.me/theorems/cdc20709-5d24-5ad2-88fa-379ac6ee85d3
-- title:
--   Adaptive query algorithms against a noisy value oracle
-- statement:
--   The model of Claim 7 (p. 10). An **adaptive algorithm** with $q$ queries chooses its $i$-th query point $t_i$ as a function of the $i$ answers received so far and returns a point $\hat t$ that is a function of all $q$ answers. The oracle answers a query $t\in I$ with an estimate $\tilde g(t)$ satisfying $|\tilde g(t)-g(t)|\le\eta$; repeated queries may receive different answers, so the oracle is modelled as an adversarial answer sequence $a_0,a_1,\dots$ that is **admissible** when $|a_i-g(t_i)|\le\eta$ for every query $t_i\in I$ (answers at points outside $I$ are unconstrained).
--
--   **Formalization Note** The algorithm is deterministic and makes a fixed number of queries; quantifying over all admissible answer sequences covers every adaptive adversary, because the query points are themselves functions of the earlier answers.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Claim 7, p. 10 (restated p. 25)

import Mathlib

/-!
# Adaptive query algorithms against a noisy value oracle (Claim 7)

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, Claim 7 (p. 10).

An adaptive algorithm makes `numQueries` queries; the `i`-th query point is `next` applied to
the list of the `i` answers received so far, and the returned point is `output` of all answers.
The oracle is adversarial: an answer sequence `a` is admissible for `g`, `I`, `η` when every
answer to a query point in `I` is within `η` of the value of `g` there (repeated queries may get
different answers; answers to points outside `I` are unconstrained).
-/

set_option autoImplicit false
noncomputable section

namespace PauliPureTomo

/-- A deterministic adaptive query algorithm with a fixed number of queries. -/
structure QueryAlg where
  numQueries : ℕ
  next : List ℝ → ℝ
  output : List ℝ → ℝ

/-- The `i`-th query point when the oracle answers `a 0, a 1, …`. -/
def QueryAlg.point (A : QueryAlg) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  A.next ((List.range i).map a)

/-- The point returned when the oracle answers `a 0, a 1, …`. -/
def QueryAlg.result (A : QueryAlg) (a : ℕ → ℝ) : ℝ :=
  A.output ((List.range A.numQueries).map a)

/-- The answers `a` are `η`-accurate for `g` on every query of `A` that lies in `I`. -/
def QueryAlg.Admissible (A : QueryAlg) (g : ℝ → ℝ) (I : Set ℝ) (η : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ i < A.numQueries, A.point a i ∈ I → |a i - g (A.point a i)| ≤ η

end PauliPureTomo


