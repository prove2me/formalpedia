-- Prove2me | Definitions.hex_95.hex_fb.Def_Prove2MeFanTringaliPowerLengths
-- name    : Prove2MeFanTringaliPowerLengths
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:34:29.751276+00:00
-- url     : https://prove2.me/theorems/95fbd863-fa7a-5f0e-805b-4b24bd9df5b1
-- title:
--   Every finite atomic length set in both Fan–Tringali power monoids — definitions
-- statement:
--   Products are literal pointwise finite subset products in the ambient monoid. Each length is the length of a finite word of atoms with ordered product A. Restricted atoms only test factors meeting the unit group.
-- source:
--   Fan and Tringali, Power monoids: A bridge between factorization theory and arithmetic combinatorics, §5, https://imsc.uni-graz.at/tringali/docs/Fan%26Tringali_-_PMs.pdf

import Mathlib

namespace Prove2MeFanTringaliPowerLengths

open scoped Pointwise

variable {H : Type*} [Monoid H] [DecidableEq H]

def MeetsUnits (A : Finset H) : Prop :=
  ∃ a ∈ A, IsUnit a

def Atom (A : Finset H) : Prop :=
  A.Nonempty ∧ Irreducible A

def RestrictedAtom (A : Finset H) : Prop :=
  MeetsUnits A ∧ ¬ IsUnit A ∧
    ∀ B C : Finset H, MeetsUnits B → MeetsUnits C →
      A=B*C → IsUnit B ∨ IsUnit C

def lengths (A : Finset H) : Set ℕ :=
  {k | ∃ L : List (Finset H), (∀ B ∈ L, Atom B) ∧ L.prod=A ∧ L.length=k}

def restrictedLengths (A : Finset H) : Set ℕ :=
  {k | ∃ L : List (Finset H), (∀ B ∈ L, RestrictedAtom B) ∧ L.prod=A ∧ L.length=k}

end Prove2MeFanTringaliPowerLengths


