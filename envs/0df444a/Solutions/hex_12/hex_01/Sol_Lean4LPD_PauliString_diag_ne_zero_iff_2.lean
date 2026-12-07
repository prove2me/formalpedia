-- Prove2me | solution 2 for Lean4LPD.PauliString.diag_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:51:36.372925+00:00
-- url     : https://prove2.me/submissions/8b1fe6b3-2c67-438d-ae82-da73ccfbb639

module
public import Definitions.hex_06.hex_56.Def_LeanPool_LowWeightPauliDynamics_Pauli_Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_1c.hex_16.Def_LeanPool_LowWeightPauliDynamics_Pauli_Trace
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {s t u : PauliString n}
theorem solution (u : PauliString n) (a : Bits n) :
    a = a + u.x ↔ u.x = 0 := by 
  first | exact Iff.rfl | rfl | simp | tauto
