-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalPairGenerator_apply_dualProd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:02:22.523136+00:00
-- url     : https://prove2.me/submissions/68622990-45af-4441-8c99-ccf69d3be8ae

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
import Theorems.hex_77.hex_c8.Thm_Spinor_pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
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
    (f δ : Module.Dual K W) (w : W) (hf : f w = 1) (hδ : δ w = 0)
    (d : Module.Dual K W) (u : W) :
    (spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
        (-(f + δ), w) (-f, w)
        (by simp [QuadraticForm.dualProd, hf, hδ])
        (by simp [QuadraticForm.dualProd, hf])).1
        (d, u) =
      (d + ((d w - f u) : K) • δ + (δ u : K) • (f + δ), u - (δ u : K) • w) := by
  have hsum : (f + δ) w = 1 := by
    simp [hf, hδ]
  rw [coe_spinSpecialOrthogonalPairGenerator, QuadraticMap.IsometryEquiv.mul_apply,
    pinIsometryRepresentation_apply, pinIsometryEquiv_apply,
    pinIsometryRepresentation_apply, pinIsometryEquiv_apply]
  rw [pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one (f := f) (w := w) hf
    (d := d) (u := u)]
  rw [pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
    (f := f + δ) (w := w) hsum
    (d := ((d w - f u : K) • f - d)) (u := (-(d w - f u : K) • w - u))]
  apply Prod.ext
  · ext x
    simp [hf, hδ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    ring
  · have hcoef : (f u + (-δ u + -d w) : K) - (f u + -d w) = -(δ u) := by
      ring
    simp [hf, hδ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    calc
      (f u + (-δ u + -d w)) • w + -((f u + -d w) • w)
          = ((f u + (-δ u + -d w) : K) - (f u + -d w)) • w := by
              simp [sub_eq_add_neg, add_smul]
      _ = -(δ u) • w := by rw [hcoef]
      _ = -(δ u • w) := by simp
end Spinor
