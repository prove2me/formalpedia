-- Prove2me | solution 2 for VerifiedHAMT.SetWithoutValArray.size_ofRaw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:41.025476+00:00
-- url     : https://prove2.me/submissions/dce38420-94d2-41d9-97d1-11780c2a7503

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
    (ofRaw raw valid unique).size = Raw.keyCount raw.root := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
