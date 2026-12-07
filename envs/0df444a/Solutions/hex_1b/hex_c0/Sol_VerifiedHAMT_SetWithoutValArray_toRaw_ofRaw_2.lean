-- Prove2me | solution 2 for VerifiedHAMT.SetWithoutValArray.toRaw_ofRaw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:28.279244+00:00
-- url     : https://prove2.me/submissions/d03132e5-7fb4-479c-8c74-3a13eff74ae8

module
public import Definitions.hex_e0.hex_4f.Def_VerifiedHAMT_SetWithoutValArray_Unique
public import Definitions.hex_c4.hex_56.Def_VerifiedHAMT_SetWithoutValArray_InsertSized
public import Definitions.hex_7c.hex_6e.Def_VerifiedHAMT_SetWithoutValArray_Operations
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT VerifiedHAMT.SetWithoutValArray
variable {α : Type u} [BEq α] [Hashable α]
theorem solution (raw : Raw α)
    (valid : Raw.Valid raw) (unique : Raw.Unique raw.root) :
    (ofRaw raw valid unique).toRaw = raw := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
