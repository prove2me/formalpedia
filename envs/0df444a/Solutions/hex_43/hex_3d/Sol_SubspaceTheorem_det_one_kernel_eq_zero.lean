-- Prove2me | solution 1 for SubspaceTheorem.det_one_kernel_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T11:00:01.505341+00:00
-- url     : https://prove2.me/submissions/9a8f8628-2c84-4b12-9f66-943040818fe1

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

-- Target: SubspaceTheorem.det_one_kernel_eq_zero (433d78a5-fc3f-54a7-9f5a-86b1a6884a8f)
theorem solution
    (n : ℕ) (F : Type*) [Field F]
    (M : Matrix (Fin n) (Fin n) F)
    (hdet : M.det = 1) :
    ∀ v : Fin n → F, M.mulVec v = 0 → v = 0 := by
  intro v hv
  have hM_unit : IsUnit M.det := hdet ▸ isUnit_one
  have key : M⁻¹.mulVec (M.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  calc v = M⁻¹.mulVec (M.mulVec v) := key.symm
    _ = M⁻¹.mulVec 0 := by rw [hv]
    _ = 0 := Matrix.mulVec_zero _
