-- Prove2me | solution 2 for Nock.Verb.editOk_editN_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:40:12.244511+00:00
-- url     : https://prove2.me/submissions/c02e7550-23cb-44ff-bb10-df61653d4f86

module
public import Definitions.hex_69.hex_bb.Def_LeanPool_PureNock_Verb
public import Definitions.hex_23.hex_be.Def_LeanPool_PureNock_Semantics
public import Definitions.hex_fe.hex_1a.Def_LeanPool_PureNock_Agreement
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
theorem solution {l r} : editOk (.node .edit l r) = (!Verb.isPending r && editOk l && editOk
  r) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
