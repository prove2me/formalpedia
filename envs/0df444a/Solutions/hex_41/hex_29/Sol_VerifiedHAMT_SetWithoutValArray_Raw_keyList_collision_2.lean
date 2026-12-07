-- Prove2me | solution 2 for VerifiedHAMT.SetWithoutValArray.Raw.keyList_collision
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:09.902485+00:00
-- url     : https://prove2.me/submissions/1c633669-6ba4-490f-abb5-7c96d3a58962

module
public import Definitions.hex_86.hex_66.Def_VerifiedHAMT_SetWithoutValArray_Basic
public import Definitions.hex_bb.hex_05.Def_VerifiedHAMT_SetWithoutValArray_Size
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT VerifiedHAMT.SetWithoutValArray VerifiedHAMT.SetWithoutValArray.Raw
variable {α : Type u}
theorem solution {keys : Array α} : keyList (.collision keys) = keys.toList := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
