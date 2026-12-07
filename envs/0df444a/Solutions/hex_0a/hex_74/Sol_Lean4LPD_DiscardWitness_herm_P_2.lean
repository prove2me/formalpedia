-- Prove2me | solution 2 for Lean4LPD.DiscardWitness.herm_P
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:56.447611+00:00
-- url     : https://prove2.me/submissions/bef6e3b0-2093-4bd2-89e8-551ee4f21cb6

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : herm (cls P) = P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
