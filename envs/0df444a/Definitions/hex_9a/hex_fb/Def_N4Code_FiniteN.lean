-- Prove2me | Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
-- name    : N4Code_FiniteN
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:18:24.726527+00:00
-- url     : https://prove2.me/theorems/9afbcfb4-080b-42e4-ab01-361413438240
-- title:
--   Finite N
-- statement:
--   Definitions and structural lemmas for Finite N, from Shenghao Yang, Yanyan Dong (shhyang/n4code_lean; see pinned Apache-2.0 LICENSE)'s pinned N4Code: optimal finite-length block codes of size four for binary symmetric channels development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
set_option autoImplicit true
namespace N4Code
set_option maxRecDepth 1000000
def w00 : Word 2 := fun _ => false
def w01 : Word 2 := fun t => t.val = 1
def w10 : Word 2 := fun t => t.val = 0
def w11 : Word 2 := fun _ => true
def F2 : Code 2 := fun t => if t.val = 0 then col3 else col5
def InSet3 (C : Code 3) : Prop := ∃ C' : Code 3, Equivalent C C' ∧ InOptimal3 C'
def StrictBetter3 (C : Code 3) : Prop := ∃ D : Code 3, UniversalStrictBetter D C
def code1xx (colX : Column) : Code 3 := fun t => if t.val = 0 then col1 else colX
def code133 : Code 3 := code1xx col3
def code155 : Code 3 := code1xx col5
def code166 : Code 3 := code1xx col6
def code111 : Code 3 := fun _ => col1
def code113 : Code 3 := fun t => if t.val ≤ 1 then col1 else col3
def rho01 : Equiv (Fin 4) (Fin 4) := Equiv.swap (0 : Fin 4) (1 : Fin 4)
def code11x (colX : Column) : Code 3 := fun t => if t.val = 2 then colX else col1
def code115 : Code 3 := code11x col5
def code116 : Code 3 := code11x col6
def code335 : Code 3 := fun t => if t.val = 2 then col5 else col3
end N4Code


