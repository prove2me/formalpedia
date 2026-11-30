-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_complementaryLineScalings_eq_transvection_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:04:13.546651+00:00
-- url     : https://prove2.me/submissions/b1d518e2-12f6-4d66-809c-dec68716335e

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
import Theorems.hex_c4.hex_57.Thm_Spinor_complementaryLineScalings_eq_transvection_four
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
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (f g : Module.Dual K W) (w u : W)
    (hf : f w = 1) (hg : g u = 1) (hfu : f u = 0) (hgw : g w = 0)
    (a : Kˣ) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := f) (w := w) hf a *
          lineScalingLinearEquiv (f := g) (w := u) hg a⁻¹) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -g) (v := (((1 : K) - (a : K)) • w))
          (by simp [hgw])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -f) (v := ((-1 : K) • u))
          (by simp [hfu])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -g) (v := (((1 : K) - (a : K)⁻¹) • w))
          (by simp [hgw])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -f) (v := ((a : K) • u))
          (by simp [hfu])) := by
  have h :=
    congrArg (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))
      (complementaryLineScalings_eq_transvection_four (K := K) (W := W)
        (f := f) (g := g) (w := w) (u := u) hf hg hfu hgw a)
  rw [← dualProdSpecialOrthogonalOfLinearEquivHom_apply, h]
  simp [dualProdSpecialOrthogonalOfLinearEquivHom_apply, map_mul]
end Spinor
