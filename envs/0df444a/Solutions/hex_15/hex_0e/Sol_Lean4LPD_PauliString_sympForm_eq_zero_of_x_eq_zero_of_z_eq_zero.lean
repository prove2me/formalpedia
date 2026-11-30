-- Prove2me | solution 1 for Lean4LPD.PauliString.sympForm_eq_zero_of_x_eq_zero_of_z_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:08:18.315712+00:00
-- url     : https://prove2.me/submissions/f7cf03f1-e007-41b8-bc8f-ecd4d2b2b32c

module
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Definitions.hex_60.hex_5e.Def_LeanPool_LowWeightPauliDynamics_Pauli_Basic
public import Theorems.hex_5b.hex_6a.Thm_Lean4LPD_PauliString_sympForm_self
public import Theorems.hex_95.hex_9e.Thm_Lean4LPD_PauliString_phaseMul_x
public import Theorems.hex_30.hex_cb.Thm_Lean4LPD_PauliString_phaseMul_z
public import Theorems.hex_29.hex_7a.Thm_Lean4LPD_PauliString_phaseMul_phase
public import Theorems.hex_00.hex_88.Thm_Lean4LPD_PauliString_sympForm_phaseMul_right
public import Theorems.hex_00.hex_49.Thm_Lean4LPD_PauliString_sympForm_phaseMul_left
public import Theorems.hex_e7.hex_17.Thm_Lean4LPD_PauliString_sympForm_mul_self_right
public import Theorems.hex_f8.hex_2b.Thm_Lean4LPD_PauliString_phaseMul_zero
public import Theorems.hex_d5.hex_74.Thm_Lean4LPD_PauliString_phaseMul_eq_phaseMul_iff
public import Theorems.hex_7a.hex_21.Thm_Lean4LPD_PauliString_phaseMul_eq_self_iff
attribute [local simp] Lean4LPD.PauliString.sympForm_self
attribute [local simp] Lean4LPD.PauliString.phaseMul_x
attribute [local simp] Lean4LPD.PauliString.phaseMul_z
attribute [local simp] Lean4LPD.PauliString.phaseMul_phase
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_right
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_left
attribute [local simp] Lean4LPD.PauliString.sympForm_mul_self_right
attribute [local simp] Lean4LPD.PauliString.phaseMul_zero
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_phaseMul_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_self_iff

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {s t u : PauliString n}
namespace Lean4LPD.PauliString
theorem _root_.solution {s t : PauliString n}
    (hx : s.x = 0) (hz : s.z = 0) : sympForm s t = 0 := by
  simp [sympForm, hx, hz]
end Lean4LPD.PauliString
