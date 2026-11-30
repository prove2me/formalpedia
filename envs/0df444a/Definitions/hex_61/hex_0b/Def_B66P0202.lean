-- Prove2me | Definitions.hex_61.hex_0b.Def_B66P0202
-- name    : B66P0202
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:27:11.121339+00:00
-- url     : https://prove2.me/theorems/610ba1b0-fa9c-585e-9dcd-d1ce8ba6f132
-- title:
--   Hard coordinate queries and weight cuts
-- statement:
--   Finite Boolean words, permitted weight classes, feasible initial replies, observation orders, decoders and exact success counts.
-- source:
--   Formalized research result, inventory entry P02-02.

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Interval.Finset.Nat

namespace HardBudget

abbrev Word (n : ℕ) := Fin n → Bool

def weight {n : ℕ} (x : Word n) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

def family (n : ℕ) (K : Finset ℕ) : Finset (Word n) :=
  Finset.univ.filter fun x => weight x ∈ K

def reply {q m : ℕ} (x : Word (q+m)) : Word q := fun i => x (Fin.castAdd m i)

def neighbors (q m : ℕ) (K : Finset ℕ) : Finset (Word q) :=
  (family (q+m) K).image reply

def reorder {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Word n) : Word n := fun i => x (e i)

/-- The observed order is encoded as a permutation; only its first `q`
    coordinates are queried. A distinct-query adaptive tree produces such an
    order for each input, after padding unused positions. For the upper bound
    this model even allows an arbitrary input-dependent order. -/
structure Plan (q m : ℕ) where
  order : Word (q+m) → Equiv.Perm (Fin (q+m))
  guess : Word q → Word (q+m)

def result {q m : ℕ} (p : Plan q m) (x : Word (q+m)) : Word (q+m) :=
  p.guess (reply (reorder (p.order x) x))

def wins {q m : ℕ} {I : Type} [Fintype I] (plans : I → Plan q m) (x : Word (q+m)) : ℕ :=
  (Finset.univ.filter fun i => result (plans i) x = x).card

end HardBudget


