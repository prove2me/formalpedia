-- Prove2me | solution 1 for NUS.multiset_pair_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:01:53.950628+00:00
-- url     : https://prove2.me/submissions/6b381917-18d0-4098-b7c7-f84a9e66c015

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs

set_option autoImplicit false
open NUS
open Finset
namespace NUS
theorem _root_.solution {α : Type*} {a b c d : α} :
    ({a, b} : Multiset α) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  constructor
  · intro h
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_eq_cons] at h
    rcases h with ⟨hac, hbd⟩ | ⟨_, cs, hb, hd⟩
    · exact Or.inl ⟨hac, Multiset.singleton_inj.mp hbd⟩
    · rw [Multiset.singleton_eq_cons_iff] at hb hd
      exact Or.inr ⟨hd.1.symm, hb.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.pair_comm a b
end NUS
