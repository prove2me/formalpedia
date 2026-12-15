-- Prove2me | Definitions.hex_0a.hex_d2.Def_E881_Basic
-- name    : E881_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:29:59.417449+00:00
-- url     : https://prove2.me/theorems/0ad22f41-c52c-59a6-abfb-b9875d6fba97
-- title:
--   Definitions from Basic: IsAsymptoticAddBasisOfOrder, IsMinimalAsymptoticAddBasisOfOrder, IsSumOf, Statement
-- statement:
--   Definitions used in the formal proof of Erdos Problem 881: `IsAsymptoticAddBasisOfOrder`, `IsMinimalAsymptoticAddBasisOfOrder`, `IsSumOf`, `Statement`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem881/Erdos881/Basic.lean

import Mathlib

open Filter

namespace Erdos881

/-- `n` is a sum of exactly `k` elements of `A` (repetitions allowed). -/
def IsSumOf (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n

/-- `A` is an asymptotic additive basis of order `k`: all but finitely many natural numbers are
sums of exactly `k` elements of `A`. -/
def IsAsymptoticAddBasisOfOrder (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n in cofinite, IsSumOf A k n

/-- The minimality notion of Problem 881, as in `formal-conjectures`. -/
def IsMinimalAsymptoticAddBasisOfOrder (k : ℕ) (A : Set ℕ) : Prop :=
  IsAsymptoticAddBasisOfOrder A k ∧
    ∀ ⦃B : Set ℕ⦄, B ⊆ A → B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) k

/-- The statement of Problem 881, as `erdos_881` in `formal-conjectures` (there it is negated). -/
def Statement : Prop :=
  ∀ (k : ℕ) (A : Set ℕ), IsMinimalAsymptoticAddBasisOfOrder k A →
    ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)

end Erdos881


