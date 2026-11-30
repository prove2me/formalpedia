-- Prove2me | Definitions.hex_41.hex_8e.Def_B66S0204
-- name    : B66S0204
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:39:20.623859+00:00
-- url     : https://prove2.me/theorems/418ee8ba-69c3-5c3a-9616-b357a8b164d9
-- title:
--   Finite nonnegative-weighted table mixtures
-- statement:
--   Finite retained cost columns, convex weight vectors, coordinatewise dominance, support sizes and the logarithmic budget.
-- source:
--   Formalized research result, inventory entry S02-04.

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

namespace S0204

/-- A finite family of retained cost vectors, with `m` cost coordinates. -/
def retainedCosts (m n : ℕ) := Fin n → Fin m → ℝ

/-- A convex mixture over the retained classes. -/
def isMixture {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i) = 1

/-- The coordinatewise expected cost of a mixture of retained vectors. -/
def mixtureCost {m n : ℕ} (cost : retainedCosts m n)
    (p : Fin n → ℝ) (c : Fin m) : ℝ :=
  ∑ i : Fin n, p i * cost i c

/-- A retained mixture is no smaller than the deleted column at every coordinate. -/
def dominates {m n : ℕ} (cost : retainedCosts m n) (p : Fin n → ℝ)
    (deleted : Fin m → ℝ) : Prop :=
  isMixture p ∧ ∀ c, deleted c ≤ mixtureCost cost p c

def weighted {m : ℕ} (w x : Fin m → ℝ) : ℝ := ∑ c, w c*x c

/-- No nonnegative weighting raises the removed class above every retained class. -/
def lossless {m n : ℕ} (cost : retainedCosts m n) (deleted : Fin m → ℝ) : Prop :=
  ∀ (w : Fin m → ℝ), (∀ c, 0≤w c) → ∃ i, weighted w deleted≤weighted w (cost i)

noncomputable def support {n : ℕ} (p : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0<p i

noncomputable def sampleBudget (m : ℕ) (eps : ℝ) : ℕ :=
  ⌊Real.log m/(2*eps^2)⌋₊+1

end S0204


