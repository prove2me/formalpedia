-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalPairGeneratorSet_dualProdLine_subset_squareScalingSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:57.218871+00:00
-- url     : https://prove2.me/submissions/0fcf80cd-3dd0-499d-9f2d-9472e5c7668a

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
import Theorems.hex_88.hex_7a.Thm_Spinor_spinSpecialOrthogonalPairGenerator_eq_squareScaling_of_dualProd_line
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
variable {K : Type*} [Field K] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution :
    spinSpecialOrthogonalPairGeneratorSet (Q := QuadraticForm.dualProd K K) ⊆
      dualProdLineSquareScalingSubgroup (K := K) := by
  rintro _ ⟨p, rfl⟩
  rcases spinSpecialOrthogonalPairGenerator_eq_squareScaling_of_dualProd_line
      (K := K) (h₁ := p.2.1) (h₂ := p.2.2) with ⟨t, ht⟩
  exact ⟨t, by
    simpa [dualProdLineSquareScalingSubgroup, dualProdLineScalingHom] using ht.symm⟩
end Spinor
