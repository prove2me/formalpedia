-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_eq_9a735d6e5f74
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:22.197044+00:00
-- url     : https://prove2.me/submissions/89b649ed-fadf-4820-ae66-28dbb91a8838

import Mathlib.Data.Set.Card.Arithmetic
set_option autoImplicit false
open scoped BigOperators

theorem solution {ι α : Type*} (F : Finset ι) (S : ι → Set α)
    (h : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (S i) (S j)) :
    (⋃ i ∈ F, S i).encard = ∑ i ∈ F, (S i).encard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have hd : Disjoint (S i) (⋃ j ∈ F, S j) := by
      simp only [Set.disjoint_iUnion_right]
      intro j hj
      exact h i (Finset.mem_insert_self i F) j (Finset.mem_insert_of_mem hj)
        (by intro hij; subst j; exact hi hj)
    rw [Finset.set_biUnion_insert, Set.encard_union_eq hd, Finset.sum_insert hi]
    rw [ih (fun a ha b hb hab => h a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb) hab)]
