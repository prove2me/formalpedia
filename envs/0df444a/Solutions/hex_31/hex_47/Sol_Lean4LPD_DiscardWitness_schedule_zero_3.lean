-- Prove2me | solution 3 for Lean4LPD.DiscardWitness.schedule_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:53.449485+00:00
-- url     : https://prove2.me/submissions/47863849-5da3-459d-812c-ca7999689b00

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : trotterSchedule (n := 2) 2 1 0 = univ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold univ; first | rfl | simp_all | ring | omega | grind | aesop)
