-- Prove2me | Definitions.hex_11.hex_01.Def_Prove2MeNumericalSemigroupLeafType
-- name    : Prove2MeNumericalSemigroupLeafType
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:09:01.107601+00:00
-- url     : https://prove2.me/theorems/1101eb82-fb1a-5c69-b191-d884cfeff138
-- title:
--   Chappelon–Ramírez Alfonsín–Stamate leaf-type counterexamples at infinitely many genera — definitions
-- statement:
--   The genus counts gaps among the naturals. The type counts the actual pseudo-Frobenius integers. Above every gap each positive element of a leaf decomposes into a sum of two positive semigroup elements.
-- source:
--   Chappelon, Ramírez Alfonsín and Stamate, Numerical semigroup tree: type-representation, Conjecture 4.4, https://arxiv.org/html/2507.15006v2#S4.Thmconjecture4

import Mathlib

namespace Prove2MeNumericalSemigroupLeafType

def NumericalSemigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ Sᶜ.Finite ∧ ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S

def Leaf (S : Set ℕ) : Prop :=
  ∀ m ∈ S, 0 < m → (∀ g : ℕ, g ∉ S → g < m) →
    ∃ x ∈ S, ∃ y ∈ S, 0 < x ∧ 0 < y ∧ x+y = m

def memberInt (S : Set ℕ) (z : ℤ) : Prop := ∃ n ∈ S, z = (n : ℤ)

noncomputable def genus (S : Set ℕ) : ℕ := Sᶜ.ncard

noncomputable def semigroupType (S : Set ℕ) : ℕ :=
  {z : ℤ | ¬ memberInt S z ∧
    ∀ n ∈ S, 0 < n → memberInt S (z+(n : ℤ))}.ncard

def proposedBound (g : ℕ) : ℕ :=
  let q := g/4
  let r := g%4
  if r ≤ 1 then 2*q-1 else if r = 2 then 2*q else 2*q+1

end Prove2MeNumericalSemigroupLeafType


