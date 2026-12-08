-- Prove2me | solution 2 for OBdd.high_root_eq_high
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:34:17.950842+00:00
-- url     : https://prove2.me/submissions/f88d9814-2339-45d5-aca3-7f77d84bb0f4

import Mathlib.Data.Fintype.Sum
import Init.Data.ToString.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Linarith
import Definitions.hex_eb.hex_5b.Def_Bdd_Nary
import Definitions.hex_54.hex_a8.Def_Bdd_DecisionTree
import Definitions.hex_1c.hex_88.Def_Bdd_Basic
set_option autoImplicit true
open Pointer
open Bdd
attribute [local instance_reducible] OBdd Bdd.Ordered
theorem solution {O : OBdd n m} {h : O.1.root = node j} : (O.high h).1.root = O.1.heap[j].high := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
