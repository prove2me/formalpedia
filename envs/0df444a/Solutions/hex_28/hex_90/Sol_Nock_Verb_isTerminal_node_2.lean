-- Prove2me | solution 2 for Nock.Verb.isTerminal_node
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:26.472555+00:00
-- url     : https://prove2.me/submissions/6259bae3-b7ac-4d63-bac1-552c7c61d29b

module
public import Definitions.hex_74.hex_36.Def_LeanPool_PureNock_PureAgreement
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_ef.hex_f7.Def_LeanPool_PureNock_PureComplete
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
theorem solution {a : Action} {l r : Verb} :
    isTerminal (Verb.node a l r) = (a.isNull && isTerminal l && isTerminal r) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
