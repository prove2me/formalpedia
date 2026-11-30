-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_lineScalingLinearEquiv_mul_noncommProd_two_update_mul_list_basisTransvection_of_det_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:21:49.550476+00:00
-- url     : https://prove2.me/submissions/296aa40d-6c38-4d53-b7df-1e9faccf84e4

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
import Theorems.hex_a6.hex_38.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
import Theorems.hex_f5.hex_14.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) (u : Kˣ)
    (hdet : LinearEquiv.det e = u ^ 2) :
    ∃ (L L' : List (Matrix.TransvectionStruct ι K)) (t : ι → Kˣ),
      (∏ j, t j) = u ^ 2 ∧
      dualProdSpecialOrthogonalOfLinearEquiv (K := K) e =
        (L.map (fun s =>
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisTransvectionLinearEquiv (K := K) (W := W) b s))).prod *
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (lineScalingLinearEquiv (f := b.coord i) (w := b i)
              (by simp [Module.Basis.coord_apply]) (u ^ 2)) *
          (Finset.univ.erase i).noncommProd
            (fun j =>
              dualProdSpecialOrthogonalOfLinearEquiv (K := K)
                (basisScalingLinearEquiv (K := K) (W := W) b
                  (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹)))
            (by
              intro j hj k hk hjk
              exact
                (basisScalingLinearEquiv_two_update_pairwise
                  (K := K) (W := W) (b := b) (i := i) (t := t) hj hk hjk).map
                  (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))) *
          (L'.map (fun s =>
            dualProdSpecialOrthogonalOfLinearEquiv (K := K)
              (basisTransvectionLinearEquiv (K := K) (W := W) b s))).prod := by
  rcases
      dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
        (K := K) (W := W) (b := b) (e := e) (u := u) hdet with
    ⟨L, L', t, htprod, he⟩
  refine ⟨L, L', t, htprod, ?_⟩
  rw [he,
    dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
      (K := K) (W := W) (b := b) (i := i) (t := t) (u := u) htprod]
  simp [mul_assoc]
end Spinor
