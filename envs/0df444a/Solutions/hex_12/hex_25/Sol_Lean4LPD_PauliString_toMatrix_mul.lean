-- Prove2me | solution 1 for Lean4LPD.PauliString.toMatrix_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:13:39.325184+00:00
-- url     : https://prove2.me/submissions/67f5956d-527a-44f1-8f5c-6fdd9b705899

module
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Definitions.hex_60.hex_5e.Def_LeanPool_LowWeightPauliDynamics_Pauli_Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Definitions.hex_06.hex_56.Def_LeanPool_LowWeightPauliDynamics_Pauli_Matrix
public import Theorems.hex_06.hex_81.Thm_Lean4LPD_iPow_two
public import Theorems.hex_d9.hex_de.Thm_Lean4LPD_iPow_add
public import Theorems.hex_ab.hex_8e.Thm_Lean4LPD_negOnePow_zero
public import Theorems.hex_8c.hex_c0.Thm_Lean4LPD_negOnePow_one
public import Theorems.hex_b0.hex_f5.Thm_Lean4LPD_negOnePow_add
public import Theorems.hex_7e.hex_2e.Thm_Lean4LPD_iPow_signPhase
public import Theorems.hex_01.hex_70.Thm_Lean4LPD_negOnePow_mul_self
public import Theorems.hex_31.hex_88.Thm_Lean4LPD_conj_negOnePow
public import Theorems.hex_31.hex_9d.Thm_Lean4LPD_star_negOnePow
public import Theorems.hex_d9.hex_d0.Thm_Lean4LPD_PauliString_toMatrix_apply_add
public import Theorems.hex_1c.hex_36.Thm_Lean4LPD_PauliString_toMatrix_apply_ne
public import Theorems.hex_39.hex_d3.Thm_Lean4LPD_PauliString_toMatrix_one
public import Theorems.hex_7a.hex_91.Thm_Lean4LPD_PauliString_toMatrix_phaseMul
public import Theorems.hex_d5.hex_74.Thm_Lean4LPD_PauliString_phaseMul_eq_phaseMul_iff
public import Theorems.hex_7a.hex_21.Thm_Lean4LPD_PauliString_phaseMul_eq_self_iff
public import Theorems.hex_29.hex_7a.Thm_Lean4LPD_PauliString_phaseMul_phase
public import Theorems.hex_95.hex_9e.Thm_Lean4LPD_PauliString_phaseMul_x
public import Theorems.hex_30.hex_cb.Thm_Lean4LPD_PauliString_phaseMul_z
public import Theorems.hex_f8.hex_2b.Thm_Lean4LPD_PauliString_phaseMul_zero
public import Theorems.hex_e7.hex_17.Thm_Lean4LPD_PauliString_sympForm_mul_self_right
public import Theorems.hex_00.hex_49.Thm_Lean4LPD_PauliString_sympForm_phaseMul_left
public import Theorems.hex_00.hex_88.Thm_Lean4LPD_PauliString_sympForm_phaseMul_right
public import Theorems.hex_5b.hex_6a.Thm_Lean4LPD_PauliString_sympForm_self
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_phaseMul_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_self_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_phase
attribute [local simp] Lean4LPD.PauliString.phaseMul_x
attribute [local simp] Lean4LPD.PauliString.phaseMul_z
attribute [local simp] Lean4LPD.PauliString.phaseMul_zero
attribute [local simp] Lean4LPD.PauliString.sympForm_mul_self_right
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_left
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_right
attribute [local simp] Lean4LPD.PauliString.sympForm_self


attribute [local simp] Lean4LPD.iPow_two
attribute [local simp] Lean4LPD.negOnePow_zero
attribute [local simp] Lean4LPD.negOnePow_one
attribute [local simp] Lean4LPD.iPow_signPhase
attribute [local simp] Lean4LPD.negOnePow_mul_self
attribute [local simp] Lean4LPD.conj_negOnePow
attribute [local simp] Lean4LPD.star_negOnePow
attribute [local simp] Lean4LPD.PauliString.toMatrix_one
attribute [local simp] Lean4LPD.PauliString.toMatrix_phaseMul

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {G s t : PauliString n}
namespace Lean4LPD.PauliString
theorem _root_.solution (s t : PauliString n) :
    toMatrix s * toMatrix t = toMatrix (s * t) := by
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single (c + t.x)]
  · rw [toMatrix_apply_add t c, toMatrix_apply, toMatrix_apply, mul_x, mul_z, mul_phase]
    by_cases h : a = c + (s.x + t.x)
    · have h' : a = c + t.x + s.x := by rw [h]; abel
      rw [if_pos h', if_pos h, dotProduct_add, negOnePow_add, add_dotProduct,
        negOnePow_add, iPow_add, iPow_add, iPow_signPhase]
      ring
    · have h' : ¬ a = c + t.x + s.x := fun hc => h (by rw [hc]; abel)
      rw [if_neg h', if_neg h, zero_mul]
  · intro b _ hb
    rw [toMatrix_apply_ne t hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
end Lean4LPD.PauliString
