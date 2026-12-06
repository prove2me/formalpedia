-- Prove2me | Definitions.hex_9e.hex_cb.Def_SscFamilies
-- name    : SscFamilies
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:52.613253+00:00
-- url     : https://prove2.me/theorems/9ecbe3e6-175e-5db5-94dd-10689d966811
-- title:
--   Finite families, unions, downward closure, and canonical cover weights
-- statement:
--   Finite subfamilies are represented by subsets of their index set. This module defines their unions, truncated levels and additive index weights.

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Nat.Defs

namespace Ssc

/-- The inputs are indexed by a finite labelled ground set. -/
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Downward {n : ℕ} (family : Family n) : Prop :=
  ∀ S ∈ family, ∀ T ⊆ S, T ∈ family

def small {n : ℕ} (family : Family n) (ell : ℕ) : Family n :=
  family.filter fun T => T.card ≤ ell

def covered {n m : ℕ} (sets : Fin m → Finset (Fin n)) (indices : Finset (Fin m)) :
    Finset (Fin n) := indices.biUnion sets

/-- The paper numbers input sets from 1. The exponent for 0-based index i is m - 1 - i. -/
def indexWeight {m : ℕ} (i : Fin m) : ℕ := 2 ^ m - 2 ^ (m - 1 - i.val)

def minimumForUnion {n m : ℕ} (sets : Fin m → Finset (Fin n))
    (weight : Fin m → ℕ) (S : Finset (Fin m)) : Prop :=
  ∀ T : Finset (Fin m), covered sets T = covered sets S →
    S.sum weight ≤ T.sum weight

def canonical {n m : ℕ} (sets : Fin m → Finset (Fin n)) (S : Finset (Fin m)) : Prop :=
  minimumForUnion sets indexWeight S

end Ssc


