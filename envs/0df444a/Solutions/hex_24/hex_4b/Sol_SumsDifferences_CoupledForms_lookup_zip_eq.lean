-- Prove2me | solution 1 for SumsDifferences.CoupledForms.lookup_zip_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:39:37.72213+00:00
-- url     : https://prove2.me/submissions/c8ae935b-a326-49dc-9e2c-35ea435f3474

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_35.hex_37.Def_SumDifference_LinearFormsPairs

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.CoupledForms
open NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {α β : Type*} [DecidableEq α] [Zero β] (L : List α) (g : α → β) {j : α}
    (hj : j ∈ L) : ((L.zip (L.map g)).lookup j).getD 0 = g j := by
  induction L with
  | nil => simp at hj
  | cons x L ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases h : j = x
    · subst h; simp
    · have hj' : j ∈ L := by simpa [h] using hj
      have : (j == x) = false := by simpa using h
      rw [this]; exact ih hj'
end SumsDifferences.CoupledForms
