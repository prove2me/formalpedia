-- Prove2me | solution 1 for Spinor.dualProdLineSquareScalingSubgroup_eq_top_of_square_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:16:09.490589+00:00
-- url     : https://prove2.me/submissions/7a736920-fac9-44c8-97b8-fff46eb88e2e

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
import Theorems.hex_d0.hex_53.Thm_Spinor_dualProdLineScalingHom_surjective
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
theorem _root_.solution
    (hsq : Function.Surjective (powMonoidHom (α := Kˣ) 2)) :
    dualProdLineSquareScalingSubgroup (K := K) = ⊤ := by
  apply le_antisymm le_top
  intro g hg
  rcases dualProdLineScalingHom_surjective (K := K) g with ⟨t, rfl⟩
  rcases hsq t with ⟨s, hs⟩
  exact ⟨s, by
    simpa [dualProdLineSquareScalingSubgroup, dualProdLineScalingHom] using
      congrArg (dualProdLineScalingHom (K := K)) hs⟩
end Spinor
