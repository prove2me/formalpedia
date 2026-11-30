-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_iff_square_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:36:13.382902+00:00
-- url     : https://prove2.me/submissions/f4c85f5c-ba56-4364-a838-14c58989a6c2

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Theorems.hex_b5.hex_98.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_range_dualProdLine_eq_squareScalingSubgroup
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_dd.hex_6b.Thm_Spinor_dualProdLineScalingHom_injective
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_27.hex_9e.Thm_Spinor_isotropicSubmodule_ofIsCompl
import Theorems.hex_cc.hex_ad.Thm_Spinor_negativeHalfSpinorCliffordModule_smul
import Theorems.hex_e5.hex_60.Thm_Spinor_negativeSplitWittCliffordModule_smul
import Theorems.hex_4d.hex_a8.Thm_Spinor_negativeWittCliffordModule_smul
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_25.hex_02.Thm_Spinor_oddSplitWittCliffordModule_smul
import Theorems.hex_19.hex_75.Thm_Spinor_oddWittCliffordModule_smul
import Theorems.hex_3f.hex_f8.Thm_Spinor_positiveHalfSpinorCliffordModule_smul
import Theorems.hex_f0.hex_31.Thm_Spinor_positiveSplitWittCliffordModule_smul
import Theorems.hex_78.hex_4f.Thm_Spinor_positiveWittCliffordModule_smul
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_a6.hex_4e.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_of_square_surjective
import Theorems.hex_d5.hex_a0.Thm_Spinor_splitSpinorCliffordAction_sq_apply
import Theorems.hex_e4.hex_fe.Thm_Spinor_splitSpinorCliffordModule_smul
import Theorems.hex_bc.hex_36.Thm_Spinor_splitWittCliffordAction_sq_apply
import Theorems.hex_d5.hex_df.Thm_Spinor_splitWittCliffordModule_smul
import Theorems.hex_30.hex_8e.Thm_Spinor_splitWittPresentation_W
import Theorems.hex_de.hex_60.Thm_Spinor_splitWittPresentation_iso
import Theorems.hex_30.hex_a4.Thm_Spinor_splitWittPresentation_isotropicSubmodule
import Theorems.hex_4e.hex_c3.Thm_Spinor_splitWittSpinMulAction_smul
import Theorems.hex_00.hex_82.Thm_Spinor_wittCliffordAction_sq_apply
import Theorems.hex_49.hex_84.Thm_Spinor_wittSpinMulAction_smul
attribute [local simp] P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
attribute [local simp] P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.evenSplitWittCliffordModule_smul
attribute [local simp] Spinor.evenWittCliffordModule_smul
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.isotropicSubmodule_ofIsCompl
attribute [local simp] Spinor.negativeHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.negativeSplitWittCliffordModule_smul
attribute [local simp] Spinor.negativeWittCliffordModule_smul
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitWittCliffordModule_smul
attribute [local simp] Spinor.oddWittCliffordModule_smul
attribute [local simp] Spinor.positiveHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.positiveSplitWittCliffordModule_smul
attribute [local simp] Spinor.positiveWittCliffordModule_smul
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff
attribute [local simp] Spinor.splitSpinorCliffordAction_sq_apply
attribute [local simp] Spinor.splitSpinorCliffordModule_smul
attribute [local simp] Spinor.splitWittCliffordAction_sq_apply
attribute [local simp] Spinor.splitWittCliffordModule_smul
attribute [local simp] Spinor.splitWittPresentation_W
attribute [local simp] Spinor.splitWittPresentation_iso
attribute [local simp] Spinor.splitWittPresentation_isotropicSubmodule
attribute [local simp] Spinor.splitWittSpinMulAction_smul
attribute [local simp] Spinor.wittCliffordAction_sq_apply
attribute [local simp] Spinor.wittSpinMulAction_smul



set_option autoImplicit false
open Spinor
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M]
open CliffordAlgebra
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional
      (Q := QuadraticForm.dualProd K K)) ↔
      Function.Surjective (powMonoidHom (α := Kˣ) 2) := by
  constructor
  · intro hspin u
    have hmemRange :
        dualProdLineScalingHom (K := K) u ∈
          MonoidHom.range
            (spinSpecialOrthogonalRepresentationFiniteDimensional
              (Q := QuadraticForm.dualProd K K)) := by
      exact hspin (dualProdLineScalingHom (K := K) u)
    have hmemSquare :
        dualProdLineScalingHom (K := K) u ∈ dualProdLineSquareScalingSubgroup (K := K) := by
      simpa [spinSpecialOrthogonalRepresentationFiniteDimensional_range_dualProdLine_eq_squareScalingSubgroup
        (K := K)] using hmemRange
    rcases hmemSquare with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    exact dualProdLineScalingHom_injective (K := K) ht
  · intro hsq
    exact spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_of_square_surjective
      (K := K) hsq
end Spinor
