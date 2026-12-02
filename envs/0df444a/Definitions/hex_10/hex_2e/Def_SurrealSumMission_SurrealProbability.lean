-- Prove2me | Definitions.hex_10.hex_2e.Def_SurrealSumMission_SurrealProbability
-- name    : SurrealSumMission_SurrealProbability
-- status  : Definition
-- author  : @opfromthestart
-- created : 2026-12-01T20:17:13.901832+00:00
-- url     : https://prove2.me/theorems/102e14a1-e203-5cb2-b5bc-f3966d605017
-- title:
--   Surreal-valued probability
-- statement:
--   Infinitesimality, the predicate that a summation operator has an infinite constant-one value (with omega the genetic-interpretation candidate), and a probability measure with Kolmogorov axioms whose countable additivity uses that sum.
-- source:
--   Conjectures proposed by the mission owner for using a surreal infinite sum as a non-euclidean probability.

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp

variable (F : Type*) [SurrealSumMission_SurrealLike F]

/-- An element is infinitesimal if it is smaller in absolute value than `1/n`
for every positive natural `n`. -/
def SurrealSumMission_IsInfinitesimal (x : F) : Prop :=
  ∀ n : ℕ, 0 < n → |x| < (1 : F) / (n : F)

/-- A summation operator is a surreal sum when the sum of the constant-one
family is infinite, i.e. larger than every natural number. The genetic
interpretation predicts the simplest such value, `ω`; that equality is a further
conjecture, not part of this definition. -/
def SurrealSumMission_IsSurrealSum (S : SurrealSumMission_SumOp F) : Prop :=
  ∀ n : ℕ, (n : F) < S.S (fun _ => (1 : F))

/-- A surreal-valued probability measure on a sample space `Ω`. The three fields
are the Kolmogorov axioms: total mass one, non-negativity, and countable additivity
for pairwise disjoint families, where the countable sum is the surreal sum `S`. -/
structure SurrealSumMission_SurrealProbability (Ω : Type*) where
  S : SurrealSumMission_SumOp F
  P : Set Ω → F
  univ : P Set.univ = 1
  nonneg : ∀ A : Set Ω, 0 ≤ P A
  countable_add : ∀ A : ℕ → Set Ω,
      Pairwise (fun i j => Disjoint (A i) (A j)) →
      P (⋃ i, A i) = S.S (fun i => P (A i))


