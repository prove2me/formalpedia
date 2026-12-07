-- Prove2me | solution 2 for Nock.Verb.editOk_null_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:58.210958+00:00
-- url     : https://prove2.me/submissions/8bbfe7c3-18d3-488f-93d6-a31caf87fd8f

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
theorem solution {l r} : editOk (.node .null l r) = (editOk l && editOk r) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
