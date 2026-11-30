-- Prove2me | solution 1 for VerifiedHAMT.not_mem_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T07:27:27.849104+00:00
-- url     : https://prove2.me/submissions/ecd2f357-9d23-48de-abf8-6c81960a11d2

module
public import Lean.Data.PersistentHashMap
public import Std
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Definitions.hex_69.hex_06.Def_VerifiedHAMT_Basic
public import Theorems.hex_9b.hex_52.Thm_VerifiedHAMT_hasKey_collision
public import Theorems.hex_a6.hex_86.Thm_VerifiedHAMT_hasKey_entries
public import Theorems.hex_86.hex_f7.Thm_VerifiedHAMT_hasKey_mkCollisionNode
public import Theorems.hex_a8.hex_da.Thm_VerifiedHAMT_slot_zero
public import Theorems.hex_1d.hex_fe.Thm_VerifiedHAMT_valid_empty
attribute [local simp] VerifiedHAMT.hasKey_collision
attribute [local simp] VerifiedHAMT.hasKey_mkCollisionNode
attribute [local simp] VerifiedHAMT.slot_zero
attribute [local simp] VerifiedHAMT.valid_empty

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open Lean.PersistentHashMap
variable {α : Type u} {β : Type v}
namespace VerifiedHAMT
theorem _root_.solution [BEq α] [Hashable α] (key : α) :
    ¬ Mem key (Lean.PersistentHashMap.empty : Lean.PersistentHashMap α β) := by
  simp [Mem, Lean.PersistentHashMap.empty, hasKey_entries, mkEmptyEntriesArray, EntryHasKey]
end VerifiedHAMT
