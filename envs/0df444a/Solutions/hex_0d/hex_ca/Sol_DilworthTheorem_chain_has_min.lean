-- Prove2me | solution 1 for DilworthTheorem.chain_has_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T10:31:00.210787+00:00
-- url     : https://prove2.me/submissions/27de9c47-d12d-4e2a-b7cd-092063c045f1

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Antichain
import Mathlib.Tactic
import Definitions.hex_67.hex_e5.Def_StableMarriageF6_DilworthTheorem
import Theorems.hex_c5.hex_90.Thm_DilworthTheorem_isChain_subset

set_option autoImplicit true
open DilworthTheorem
open Finset
open Classical
variable {α : Type*} [PartialOrder α]
namespace DilworthTheorem
theorem _root_.solution (C : Finset α) (hC_nonempty : C.Nonempty) (hC_chain : IsChain (C : Set α)) :
    ∃ m ∈ C, ∀ x ∈ C, m ≤ x := by
  induction' C using Finset.induction_on with a s ha ih
  · cases hC_nonempty.ne_empty rfl
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, mem_singleton_self a, by simp⟩
    · rcases ih hs (isChain_subset (subset_insert a s) hC_chain) with ⟨m, hm, hm_min⟩
      rcases hC_chain a m (mem_insert_self a s) (mem_insert_of_mem hm) with h | h
      · exact ⟨a, mem_insert_self a s, fun x hx => (mem_insert.mp hx).elim (fun e => e ▸ le_rfl) (fun hx => h.trans (hm_min x hx))⟩
      · exact ⟨m, mem_insert_of_mem hm, fun x hx => (mem_insert.mp hx).elim (fun e => e ▸ h) (hm_min x)⟩
end DilworthTheorem
