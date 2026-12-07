-- Prove2me | solution 2 for CircuitComplexity.DNF.size_toCircuit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:36.688274+00:00
-- url     : https://prove2.me/submissions/d27fe204-744c-4148-a9b4-2ae31abd039b

module
public import Definitions.hex_2d.hex_c3.Def_LeanPool_CircuitComplexity_NF_Defs
public import Definitions.hex_cc.hex_28.Def_LeanPool_CircuitComplexity_AON_Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_8a.hex_d8.Def_LeanPool_CircuitComplexity_Internal_NF
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit true
set_option autoImplicit true
open CircuitComplexity
open CircuitComplexity.DNF
theorem solution [NeZero N] (φ : DNF N) :
    φ.toCircuit.size = φ.complexity + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
