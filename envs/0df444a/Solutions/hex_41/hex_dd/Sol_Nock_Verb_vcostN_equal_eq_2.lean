-- Prove2me | solution 2 for Nock.Verb.vcostN_equal_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:59.622583+00:00
-- url     : https://prove2.me/submissions/678ac0ef-56ff-420d-b042-67e28732633b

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
    vcostN F (Verb.node .equal l r) = 1 + vcostN F l + vcostN F r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
