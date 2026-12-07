-- Prove2me | solution 2 for VerifiedHAMT.Set.ofMap_toMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:32.346698+00:00
-- url     : https://prove2.me/submissions/d2cab51e-8e35-4fe3-a241-77fbcb4653c1

module
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Lean.Data.PersistentHashSet
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Lean.Data.PersistentHashSet
import all Lean.Data.PersistentHashSet
public import Definitions.hex_ba.hex_f8.Def_VerifiedHAMT_Set
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Set
variable {α : Type u} [BEq α] [Hashable α]
theorem solution (set : Set α) : ofMap set.toMap = set := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
