-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:10.015167+00:00
-- url     : https://prove2.me/submissions/e8221685-aa54-444c-bade-75ff779625f6

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_e5.hex_8e.Thm_Spinor_spinSpecialOrthogonalPairGenerator_apply_dualProd_lineScaling
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
namespace Spinor
theorem _root_.solution
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (a b : Kˣ) :
    spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
        (-(((a : K)⁻¹) • f), (a : K) • w)
        (-(((b : K)⁻¹) • f), (b : K) • w)
        (by simp [QuadraticForm.dualProd, hf])
        (by simp [QuadraticForm.dualProd, hf]) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := f) (w := w) hf ((a / b) ^ 2)) := by
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  rcases x with ⟨d, u⟩
  rw [spinSpecialOrthogonalPairGenerator_apply_dualProd_lineScaling
    (K := K) (W := W) (f := f) (w := w) hf (a := a) (b := b) (d := d) (u := u)]
  rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_lineScalingLinearEquiv
    (K := K) (W := W) (f := f) (w := w) hf (t := (a / b) ^ 2) (d := d) (u := u)]
  apply Prod.ext
  · ext y
    simp [smul_eq_mul, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
  · simp [smul_eq_mul, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
end Spinor
