-- Prove2me | solution 2 for VerifiedHAMT.Map.toRaw_ofRaw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:32.514188+00:00
-- url     : https://prove2.me/submissions/9bd8bddf-13f4-450c-ba03-4c0754c74ab5

module
public import Definitions.hex_d5.hex_9f.Def_VerifiedHAMT_InsertProofs
public import Definitions.hex_07.hex_f5.Def_VerifiedHAMT_ContainsThenInsert
public import Definitions.hex_bf.hex_53.Def_VerifiedHAMT_Find
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Batteries.Tactic.Alias
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Map
variable {α : Type u} {β : Type v} [BEq α] [Hashable α]
theorem solution (raw : Lean.PersistentHashMap α β)
    (valid : Valid raw) (unique : Unique raw.root) :
    (ofRaw raw valid unique).toRaw = raw := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
