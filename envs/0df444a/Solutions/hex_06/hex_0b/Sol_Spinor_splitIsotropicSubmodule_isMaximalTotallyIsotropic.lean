-- Prove2me | solution 1 for Spinor.splitIsotropicSubmodule_isMaximalTotallyIsotropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:20.435076+00:00
-- url     : https://prove2.me/submissions/5e81d2fc-6446-44d6-956d-4400fc8fd5e5

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_8e.hex_0f.Thm_Spinor_splitIsotropicSubmodule_isTotallyIsotropic
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_07.hex_a3.Thm_Spinor_finrank_le_of_isTotallyIsotropic_dualProd
import Theorems.hex_0d.hex_b2.Thm_QuadraticForm_finrank_le_wittIndex
import Theorems.hex_04.hex_4c.Thm_QuadraticForm_isMaximalTotallyIsotropic_of_finrank_eq_wittIndex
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
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (W : Submodule K V) :
    (QuadraticForm.dualProd K W).IsMaximalTotallyIsotropic
      (splitIsotropicSubmodule (K := K) (V := V) W) := by
  apply QuadraticForm.isMaximalTotallyIsotropic_of_finrank_eq_wittIndex
    (Q := QuadraticForm.dualProd K W)
  · exact splitIsotropicSubmodule_isTotallyIsotropic (K := K) (V := V) W
  · apply Nat.le_antisymm
    · exact (QuadraticForm.dualProd K W).finrank_le_wittIndex
        (splitIsotropicSubmodule_isTotallyIsotropic (K := K) (V := V) W)
    · calc
        (QuadraticForm.dualProd K W).wittIndex ≤ Module.finrank K W := by
          simpa [QuadraticForm.finrank_wittSubspace] using
            finrank_le_of_isTotallyIsotropic_dualProd
              (K := K) (V := V) (W := W)
              ((QuadraticForm.dualProd K W).wittSubspace_isTotallyIsotropic)
        _ = Module.finrank K (splitIsotropicSubmodule (K := K) (V := V) W) := by
          exact (LinearMap.finrank_range_of_inj
            (f := LinearMap.inr K (Module.Dual K W) W)
            LinearMap.inr_injective).symm
end Spinor
