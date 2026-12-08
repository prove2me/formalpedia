-- Prove2me | solution 3 for Lean4LPD.DiscardWitness.herm_P
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:16.689485+00:00
-- url     : https://prove2.me/submissions/1deb61c2-c3d1-4bb2-8434-4db9444c8277

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : herm (cls P) = P := by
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
  | (try unfold cls; first | rfl | ring | abel | norm_num | simp_all | grind)
