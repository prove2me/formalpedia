-- Prove2me | solution 1 for Spinor.finrank_le_of_isTotallyIsotropic_dualProd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:24:45.379058+00:00
-- url     : https://prove2.me/submissions/5adcb20a-f38f-40f4-8b41-cec66bc9e5e9

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_d5.hex_d2.Thm_Spinor_dualProd_nondegenerate
import Theorems.hex_11.hex_4d.Thm_QuadraticForm_IsTotallyIsotropic_isOrtho
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution
    {U : Submodule K (Module.Dual K W × W)}
    (hU : (QuadraticForm.dualProd K W).IsTotallyIsotropic U) :
    Module.finrank K U ≤ Module.finrank K W := by
  have hle :
      U ≤ LinearMap.BilinForm.orthogonal (QuadraticForm.dualProd K W).associated U := by
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    exact (QuadraticMap.associated_isOrtho (Q := QuadraticForm.dualProd K W)).2
      (hU.isOrtho ⟨v, hv⟩ ⟨u, hu⟩)
  have hUorth :
      Module.finrank K U ≤
        Module.finrank K (LinearMap.BilinForm.orthogonal (QuadraticForm.dualProd K W).associated U) :=
    Submodule.finrank_mono hle
  have horth :
      Module.finrank K (LinearMap.BilinForm.orthogonal (QuadraticForm.dualProd K W).associated U) =
        Module.finrank K (Module.Dual K W × W) - Module.finrank K U := by
    simpa using
      (LinearMap.BilinForm.finrank_orthogonal
        ((QuadraticMap.nondegenerate_associated_iff (Q := QuadraticForm.dualProd K W)).2
          (dualProd_nondegenerate (K := K) (V := V) W))
        U)
  have hambient : Module.finrank K (Module.Dual K W × W) = 2 * Module.finrank K W := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq]
    ring
  have hbound :
      Module.finrank K U ≤ Module.finrank K (Module.Dual K W × W) - Module.finrank K U := by
    rwa [horth] at hUorth
  omega
end Spinor
