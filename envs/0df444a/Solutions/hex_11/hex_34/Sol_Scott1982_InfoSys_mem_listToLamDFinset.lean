-- Prove2me | solution 1 for Scott1982.InfoSys.mem_listToLamDFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:28:37.693449+00:00
-- url     : https://prove2.me/submissions/8e24686f-75ca-4a6e-ad46-d6e97f8bfaa9

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {xs : List (RawLamToken α)}
    {h : ∀ t ∈ xs, IsLamWF A t} {p : LamDToken A} :
    p ∈ listToLamDFinset A xs h ↔ p.val ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro hp; exact False.elim (Finset.notMem_empty _ hp)
    · intro hp; cases hp
  | cons t ts ih =>
    constructor
    · intro hp
      rcases Finset.mem_insert.mp hp with hp | hp
      · subst hp; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.1 hp)
    · intro hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih.2 hp)
end Scott1982.InfoSys
