-- Prove2me | Definitions.hex_30.hex_e7.Def_B66P0102
-- name    : B66P0102
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:40:00.846294+00:00
-- url     : https://prove2.me/theorems/30e708d8-beeb-5289-86de-77554117565a
-- title:
--   Binary parity-fiber packings
-- statement:
--   Binary words indexed by all m-bit vectors; fiber validity uses parity, Hamming distance, and edge disjointness.
-- source:
--   Formalized research result, inventory entry P01-02.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace P0102

abbrev Color (m : ℕ) := Fin m → ZMod 2
abbrev Word (m : ℕ) := Color m → ZMod 2

def parity {m : ℕ} (x : Word m) : ZMod 2 := ∑ i,x i
def syndrome {m : ℕ} (x : Word m) : Color m := fun j => ∑ i,x i*i j
def flip {m : ℕ} (i : Color m) (x : Word m) : Word m := x+Pi.single i 1

def hamming {m : ℕ} (x y : Word m) : ℕ := (Finset.univ.filter fun i => x i≠y i).card

/-- A coloring of the chosen induced exterior subgraph by the q coordinate labels. -/
def colorable {V : Type*} (m : ℕ) (edge : V→V→Prop) (s : Finset V) : Prop :=
  ∃ color : V→Color m, ∀ ⦃u v⦄, u∈s → v∈s → edge u v → color u≠color v

/-- Packed fibers in one fixed total-parity layer. Two distinct flips encode
distance two within a parity fiber; equal free words are disallowed across an
exterior distance-two edge. -/
def packed {V : Type*} {m : ℕ} (edge : V→V→Prop) (freeParity : V→ZMod 2)
    (f : V→Finset (Word m)) : Prop :=
  (∀ v x, x∈f v → parity x=freeParity v) ∧
  (∀ v x, x∈f v → ∀ i j, i≠j → flip i (flip j x)∉f v) ∧
  (∀ u v, edge u v → Disjoint (f u) (f v))

def packedByDistance {V : Type*} {m : ℕ} (edge : V→V→Prop) (freeParity : V→ZMod 2)
    (f : V→Finset (Word m)) : Prop :=
  (∀ v x, x∈f v → parity x=freeParity v) ∧
  (∀ v x, x∈f v → ∀ y∈f v, x≠y → 4≤hamming x y) ∧
  (∀ u v, edge u v → Disjoint (f u) (f v))

def packingSize {V : Type*} [Fintype V] {m : ℕ} (f : V→Finset (Word m)) : ℕ :=
  ∑ v,(f v).card

def capacity (m : ℕ) : ℕ := 2^((2^m)-1)/(2^m)

end P0102


