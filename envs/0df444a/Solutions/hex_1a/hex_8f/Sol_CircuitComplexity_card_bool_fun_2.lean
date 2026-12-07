-- Prove2me | solution 2 for CircuitComplexity.card_bool_fun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:53.68877+00:00
-- url     : https://prove2.me/submissions/de01abd0-08ff-435c-832a-4d38fd6e7a44

module
public import Definitions.hex_71.hex_9b.Def_LeanPool_CircuitComplexity_Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_19.hex_d4.Def_LeanPool_CircuitComplexity_Internal_CircDesc
set_option autoImplicit true
@[expose] public section
public section
open CircuitComplexity
theorem solution (N : Nat) :
    Fintype.card (BitString N → Bool) = 2 ^ 2 ^ N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
