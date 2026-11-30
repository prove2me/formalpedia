-- Prove2me | Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
-- name    : MarkovScatteringPlanar_Interleavings
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:12:50.266717+00:00
-- url     : https://prove2.me/theorems/f6092a4b-ff11-559d-8069-edcdabb9ca5b
-- title:
--   Planar scattering definitions and support in Interleavings
-- statement:
--   Defines all order-preserving interleavings of two lists.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/Interleavings.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings

open scoped BigOperators

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V]

/-- All merges of two lists that preserve the order within each list. -/
def shuffles : List V → List V → Finset (List V)
  | [], v => {v}
  | a :: u, [] => {a :: u}
  | a :: u, b :: v =>
      (shuffles u (b :: v)).map (prependLetter a) ∪ (shuffles (a :: u) v).map (prependLetter b)
termination_by u v => u.length + v.length

@[simp] theorem shuffles_nil_left (v : List V) : shuffles [] v = {v} := by
  rw [shuffles]

@[simp] theorem shuffles_nil_right (u : List V) : shuffles u [] = {u} := by
  cases u <;> rw [shuffles]

/-- For different leading letters, the two ways to choose a leading letter give disjoint sums. -/
theorem sum_shuffles_cons [AddCommMonoid K] (f : List V → K) (a b : V)
    (u v : List V) (hab : a ≠ b) :
    (∑ l ∈ shuffles (a :: u) (b :: v), f l) =
      (∑ l ∈ shuffles u (b :: v), f (a :: l)) + ∑ l ∈ shuffles (a :: u) v, f (b :: l) := by
  rw [shuffles, Finset.sum_union]
  · simp only [Finset.sum_map]
    rfl
  · rw [Finset.disjoint_left]
    intro l hl hr
    obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hl
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hr
    exact hab (List.cons.inj (ht.trans hw.symm)).1

theorem perm_of_mem_shuffles (u v : List V) {l : List V} (hl : l ∈ shuffles u v) :
    l.Perm (u ++ v) := by
  cases u with
  | nil =>
    have he : l = v := by simpa using hl
    subst l
    simp
  | cons a u =>
    cases v with
    | nil =>
      have he : l = a :: u := by simpa using hl
      subst l
      simp
    | cons b v =>
      rw [shuffles, Finset.mem_union] at hl
      rcases hl with hl | hl
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hl
        exact (perm_of_mem_shuffles u (b :: v) ht).cons a
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hl
        exact ((perm_of_mem_shuffles (a :: u) v ht).cons b).trans List.perm_middle.symm
termination_by u.length + v.length

/-- The letters of a merge are the union of the letters of its two input lists. -/
theorem toFinset_of_mem_shuffles {u v l : List V} (hl : l ∈ shuffles u v) :
    l.toFinset = u.toFinset ∪ v.toFinset := by
  rw [List.toFinset_eq_of_perm _ _ (perm_of_mem_shuffles u v hl), List.toFinset_append]

end MarkovScattering


