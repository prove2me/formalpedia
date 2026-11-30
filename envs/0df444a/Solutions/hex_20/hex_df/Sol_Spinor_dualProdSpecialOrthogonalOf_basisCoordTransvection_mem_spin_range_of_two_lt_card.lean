-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range_of_two_lt_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:23.898245+00:00
-- url     : https://prove2.me/submissions/0d35293d-c1a2-4d3e-9b03-69fd1149a8c9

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
import Theorems.hex_f4.hex_bc.Thm_Spinor_spinSpecialOrthogonalRepresentation_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_f9.hex_9d.Thm_Spinor_exists_ne_ne_of_two_lt_card
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι)
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (c : K) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord j)) (v := c • b i)
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by
  rcases exists_ne_ne_of_two_lt_card hcard i j with ⟨k, hki, hkj⟩
  let aux : Module.Dual K W × W := (-b.coord k, b k)
  refine
    ⟨dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
      (K := K) (W := W) (δ := b.coord j) (w := c • b i)
      (hδ := by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])
      (c := aux)
      (by
        change (-b.coord k) (b k) = -1
        simp [Module.Basis.coord_apply])
      (by
        change
          QuadraticMap.polar (QuadraticForm.dualProd K W)
              (b.coord j, 0) (-b.coord k, b k) = 0
        simp [QuadraticMap.polar, QuadraticForm.dualProd, Module.Basis.coord_apply,
          hkj, hkj.symm])
      (by
        change
          QuadraticMap.polar (QuadraticForm.dualProd K W)
              (0, c • b i) (-b.coord k, b k) = 0
        simp [QuadraticMap.polar, QuadraticForm.dualProd, Module.Basis.coord_apply,
          hki, hki.symm]),
      ?_⟩
  simpa [aux] using
    (spinSpecialOrthogonalRepresentation_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
      (K := K) (W := W) (δ := b.coord j) (w := c • b i)
      (hδ := by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])
      (c := aux)
      (by
        change (-b.coord k) (b k) = -1
        simp [Module.Basis.coord_apply])
      (by
        change
          QuadraticMap.polar (QuadraticForm.dualProd K W)
              (b.coord j, 0) (-b.coord k, b k) = 0
        simp [QuadraticMap.polar, QuadraticForm.dualProd, Module.Basis.coord_apply,
          hkj, hkj.symm])
      (by
        change
          QuadraticMap.polar (QuadraticForm.dualProd K W)
              (0, c • b i) (-b.coord k, b k) = 0
        simp [QuadraticMap.polar, QuadraticForm.dualProd, Module.Basis.coord_apply,
          hki, hki.symm]))
end Spinor
