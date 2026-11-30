-- Prove2me | solution 1 for Nock.Verb.denP_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:03:09.027449+00:00
-- url     : https://prove2.me/submissions/11f45543-6651-44f6-bb0f-e9671cda088e

module
public import Definitions.hex_fe.hex_1a.Def_LeanPool_PureNock_Agreement
public import Definitions.hex_df.hex_71.Def_LeanPool_PureNock_Trace
public import Definitions.hex_8d.hex_db.Def_LeanPool_PureNock_PaperReference
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_74.hex_36.Def_LeanPool_PureNock_PureAgreement
public import Theorems.hex_93.hex_de.Thm_Nock_Verb_denP_succ
public import Theorems.hex_39.hex_79.Thm_Nock_Verb_Rel_refl


set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
namespace Nock.Verb
theorem _root_.solution {n m : Nat} {v : Verb} {r : Noun}
    (hle : n ≤ m) (h : denP n v = some r) : denP m v = some r := by
  induction hle with
  | refl => exact h
  | step _ ih => exact denP_succ ih
end Nock.Verb
