-- Prove2me | solution 1 for Spinor.dualProdLineScalingHom_not_mem_squareScalingSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:59.620984+00:00
-- url     : https://prove2.me/submissions/07df723a-d607-40d6-8591-636c0fb63d24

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
import Theorems.hex_dd.hex_6b.Thm_Spinor_dualProdLineScalingHom_injective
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
theorem _root_.solution {u : Kˣ}
    (hu : u ∉ MonoidHom.range (powMonoidHom (α := Kˣ) 2)) :
    dualProdLineScalingHom (K := K) u ∉ dualProdLineSquareScalingSubgroup (K := K) := by
  rintro ⟨t, ht⟩
  apply hu
  refine ⟨t, ?_⟩
  apply dualProdLineScalingHom_injective (K := K)
  simpa [dualProdLineSquareScalingSubgroup, dualProdLineScalingHom] using ht
end Spinor
