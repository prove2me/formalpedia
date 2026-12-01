-- Prove2me | solution 1 for GreedyUniformity.swap_mem_iff_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:12.030039+00:00
-- url     : https://prove2.me/submissions/eb3cc77a-733e-44fa-9fb1-4256c455d893

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    {R : Finset V} {a b x : V} (ha : a ∈ R) (hb : b ∈ R) :
    Equiv.swap a b x ∈ R ↔ x ∈ R := by
  by_cases hab : a = b
  · subst b
    simp
  · by_cases hxa : x = a
    · subst x
      simp [ha, hb]
    · by_cases hxb : x = b
      · subst x
        simp [ha, hb]
      · have hs : Equiv.swap a b x = x :=
          Equiv.swap_apply_of_ne_of_ne hxa hxb
        rw [hs]
end GreedyUniformity
