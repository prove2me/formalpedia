-- Prove2me | solution 1 for VerifiedHAMT.Map.not_mapsTo_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T08:04:41.97845+00:00
-- url     : https://prove2.me/submissions/cbdb9faa-d966-43f7-9650-c213217fa4ce

module
public import Definitions.hex_d5.hex_9f.Def_VerifiedHAMT_InsertProofs
public import Definitions.hex_07.hex_f5.Def_VerifiedHAMT_ContainsThenInsert
public import Definitions.hex_bf.hex_53.Def_VerifiedHAMT_Find
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Batteries.Tactic.Alias
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Theorems.hex_cf.hex_1e.Thm_VerifiedHAMT_Map_not_mem_empty
public import Theorems.hex_66.hex_79.Thm_VerifiedHAMT_EntryHasBinding_hasKey
public import Theorems.hex_92.hex_f7.Thm_VerifiedHAMT_HasBinding_hasKey
public import Theorems.hex_17.hex_61.Thm_VerifiedHAMT_not_mem_empty

attribute [local simp] VerifiedHAMT.Map.not_mem_empty

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Map
variable {α : Type u} {β : Type v} [BEq α] [Hashable α]
namespace VerifiedHAMT.Map
theorem _root_.solution (key : α) (value : β) :
    ¬ (∅ : Map α β).MapsTo key value :=
  fun h => not_mem_empty key h.hasKey
end VerifiedHAMT.Map
