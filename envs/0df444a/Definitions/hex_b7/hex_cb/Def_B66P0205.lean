-- Prove2me | Definitions.hex_b7.hex_cb.Def_B66P0205
-- name    : B66P0205
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:28:18.109122+00:00
-- url     : https://prove2.me/theorems/b7cb48c3-9460-58e9-82bf-2e3e1e60f128
-- title:
--   Uniform laws on ordered samples and injective tuples
-- statement:
--   Ordered tuples record the full identity in each position. The without-replacement law is the uniform mass on injective tuples, extended by zero to the common sample space.
-- source:
--   Formalized research result, inventory entry P02-05.

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order

/-!
Finite ordered sampling without replacement is the uniform law on the injective
ordered tuples inside the with-replacement sample space.
-/
namespace B66P0205

/-- Ordered draws with replacement from an `N`-element identity set. -/
abbrev OrderedDraws (N r : Nat) := Fin r → Fin N

/-- All injective ordered tuples; every draw retains its identity and its position. -/
noncomputable def distinct (N r : Nat) : Finset (OrderedDraws N r) := by
  classical
  exact Finset.univ.filter Function.Injective
/- The descending factorial is `N (N-1) … (N-r+1)`. -/
def fallingFactorial (N r : Nat) : Nat := N.descFactorial r

/-- Uniform mass on the complete ordered sample space. -/
def withReplacementMass (N r : Nat) (x : OrderedDraws N r) : ℚ :=
  1 / (Fintype.card (OrderedDraws N r) : ℚ)

/-- Uniform mass on injective tuples, as a law on the full sample space. -/
noncomputable def withoutReplacementMass (N r : Nat) (x : OrderedDraws N r) : ℚ := by
  classical
  exact if x ∈ distinct N r then 1 / ((distinct N r).card : ℚ) else 0

/-- Total variation is one half of the finite L1 distance of the point masses. -/
def totalVariation {α : Type} [Fintype α] [DecidableEq α]
    (μ ν : α → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ x : α, |μ x - ν x|

end B66P0205


