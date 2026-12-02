-- Prove2me | solution 1 for MarshallHall.mem_corePoints_of_generator_suffix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:50.997709+00:00
-- url     : https://prove2.me/submissions/e81dbc04-8d04-4645-bda0-586a084c28d9

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Theorems.hex_80.hex_24.Thm_MarshallHall_allActionStates_tail_mem
import Theorems.hex_ae.hex_14.Thm_MarshallHall_mem_corePoints_of_generator

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]
namespace MarshallHall
theorem _root_.solution [DecidableEq (FreeGroup α)]
    {S : Finset (FreeGroup α)} {g s : FreeGroup α} {u : List (α × Bool)}
    (hs : s ∈ S) (hu : u ∈ List.tails s.toWord)
    {x : FreeGroup α} (hx : x ∈ actionStates u) : x ∈ corePoints S g := by
  exact mem_corePoints_of_generator hs x
    (allActionStates_tail_mem s.toWord u hu x hx)
end MarshallHall
