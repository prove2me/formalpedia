-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_lineScalingLinearEquiv_sq_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:48.147317+00:00
-- url     : https://prove2.me/submissions/528a2d67-f353-4502-a68e-4a7a36e71239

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
import Theorems.hex_0f.hex_05.Thm_Spinor_spinSpecialOrthogonalPairGeneratorSet_subset_range
import Theorems.hex_01.hex_09.Thm_Spinor_spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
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
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := f) (w := w) hf (t ^ 2)) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W)) := by
  have hpair :
      spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
          (-(((t : K)⁻¹) • f), (t : K) • w)
          (-f, w)
          (by simp [QuadraticForm.dualProd, hf])
          (by simp [QuadraticForm.dualProd, hf]) ∈
        MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W)) := by
    exact spinSpecialOrthogonalPairGeneratorSet_subset_range (Q := QuadraticForm.dualProd K W)
      ⟨⟨((-(((t : K)⁻¹) • f), (t : K) • w), (-f, w)),
          by simp [QuadraticForm.dualProd, hf]⟩, rfl⟩
  have hEq :
      spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
          (-(((t : K)⁻¹) • f), (t : K) • w)
          (-f, w)
          (by simp [QuadraticForm.dualProd, hf])
          (by simp [QuadraticForm.dualProd, hf]) =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K)
          (lineScalingLinearEquiv (f := f) (w := w) hf (t ^ 2)) := by
    simpa using
      (spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
        (K := K) (W := W) (f := f) (w := w) hf (a := t) (b := (1 : Kˣ)))
  exact hEq ▸ hpair
end Spinor
