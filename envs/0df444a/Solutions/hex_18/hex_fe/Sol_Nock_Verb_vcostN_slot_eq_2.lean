-- Prove2me | solution 2 for Nock.Verb.vcostN_slot_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:46:52.898592+00:00
-- url     : https://prove2.me/submissions/4c8615f1-74d0-4473-b40c-58d95357ba25

module
public import Definitions.hex_ef.hex_f7.Def_LeanPool_PureNock_PureComplete
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_e2.hex_1a.Def_LeanPool_PureNock_PureCompleteHint
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
theorem solution {F : Nat} {l r : Verb} :
    vcostN F (Verb.node .slot l r) = 1 + vcostN F l + vcostN F r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
