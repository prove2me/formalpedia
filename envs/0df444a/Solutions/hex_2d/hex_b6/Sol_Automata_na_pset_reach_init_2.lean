-- Prove2me | solution 2 for Automata.na_pset_reach_init
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:34.390018+00:00
-- url     : https://prove2.me/submissions/cd1b128a-669d-488a-b8e9-0cb708227fc6

import Definitions.hex_d1.hex_a3.Def_AutomataTheory_Automata_Det
import Definitions.hex_9d.hex_3b.Def_AutomataTheory_Automata_PSet
set_option autoImplicit true
open Function Set Filter Stream'
attribute [local instance_reducible] Stream'
open Automata
variable {A : Type}
attribute [local instance_reducible] NA.PSet
variable {M : NA A}
theorem solution (as : Stream' A) :
    M.PSet.DetRun as 0 = M.init := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
