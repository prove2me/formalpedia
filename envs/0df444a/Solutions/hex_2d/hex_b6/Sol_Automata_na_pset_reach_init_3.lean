-- Prove2me | solution 3 for Automata.na_pset_reach_init
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:39.558009+00:00
-- url     : https://prove2.me/submissions/1fc10cfd-facb-424f-94a9-fb7eeaf06139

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold M.PSet.DetRun; try unfold M.init; first | rfl | ring | abel | norm_num | simp_all | grind)
