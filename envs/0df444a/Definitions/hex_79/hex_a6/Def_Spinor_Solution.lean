-- Prove2me | Definitions.hex_79.hex_a6.Def_Spinor_Solution
-- name    : Spinor_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T09:36:32.972839+00:00
-- url     : https://prove2.me/theorems/79a6171c-f8b0-5a0f-ba7d-7c794d453ab6
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Solution.lean

import Definitions.hex_de.hex_1f.Def_Spinor
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1f.hex_9e.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_append
import Theorems.hex_17.hex_aa.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_cons
import Theorems.hex_cc.hex_9b.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_nil
import Theorems.hex_b4.hex_6f.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_reverse
import Theorems.hex_9d.hex_1b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append
import Theorems.hex_c2.hex_b1.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
import Theorems.hex_0d.hex_3d.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_append_self_append
import Theorems.hex_d0.hex_c0.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons
import Theorems.hex_af.hex_99.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_self
import Theorems.hex_8f.hex_6b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons
import Theorems.hex_b1.hex_7a.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
import Theorems.hex_a9.hex_f0.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_nil
import Theorems.hex_75.hex_69.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_reverse
import Theorems.hex_52.hex_2f.Thm_Spinor_cliffordVectorProductNormScalar_append
import Theorems.hex_55.hex_fc.Thm_Spinor_cliffordVectorProductNormScalar_cons
import Theorems.hex_bb.hex_14.Thm_Spinor_cliffordVectorProductNormScalar_nil
import Theorems.hex_2f.hex_cc.Thm_Spinor_cliffordVectorProductNormScalar_reverse
import Theorems.hex_fd.hex_d6.Thm_Spinor_cliffordVectorProduct_append
import Theorems.hex_c5.hex_91.Thm_Spinor_cliffordVectorProduct_cons
import Theorems.hex_74.hex_2c.Thm_Spinor_cliffordVectorProduct_map_invertibleQuadraticVector_val
import Theorems.hex_3f.hex_ba.Thm_Spinor_cliffordVectorProduct_nil
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_74.hex_f0.Thm_Spinor_coe_cliffordInvertibleVectorNormUnit
import Theorems.hex_b8.hex_8b.Thm_Spinor_coe_cliffordInvertibleVectorProductNormUnit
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
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_nil
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_reverse
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_self_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_self
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_nil
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_reverse
attribute [local simp] Spinor.cliffordVectorProductNormScalar_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_cons
attribute [local simp] Spinor.cliffordVectorProductNormScalar_nil
attribute [local simp] Spinor.cliffordVectorProductNormScalar_reverse
attribute [local simp] Spinor.cliffordVectorProduct_append
attribute [local simp] Spinor.cliffordVectorProduct_cons
attribute [local simp] Spinor.cliffordVectorProduct_map_invertibleQuadraticVector_val
attribute [local simp] Spinor.cliffordVectorProduct_nil
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.coe_cliffordInvertibleVectorNormUnit
attribute [local simp] Spinor.coe_cliffordInvertibleVectorProductNormUnit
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
namespace Palomar
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)]
theorem cliffordIota_injective : Function.Injective (CliffordAlgebra.ι Q) := by
  intro m₁ m₂ h
  have h' : ExteriorAlgebra.ι K m₁ = ExteriorAlgebra.ι K m₂ := by
    simpa [CliffordAlgebra.equivExterior] using congrArg (CliffordAlgebra.equivExterior Q) h
  exact (ExteriorAlgebra.ι_inj K _ _).mp h'
theorem cliffordAlgebraMap_injective : Function.Injective (algebraMap K (CliffordAlgebra Q)) := by
  intro r s h
  have h' : algebraMap K (ExteriorAlgebra K V) r = algebraMap K (ExteriorAlgebra K V) s := by
    simpa only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
      CliffordAlgebra.changeForm_algebraMap] using congrArg (CliffordAlgebra.equivExterior Q) h
  exact (ExteriorAlgebra.algebraMap_leftInverse (R := K) V).injective h'
noncomputable def cliffordIotaRangeEquiv :
    V ≃ₗ[K] LinearMap.range (CliffordAlgebra.ι Q) :=
  LinearEquiv.ofInjective (CliffordAlgebra.ι Q) (cliffordIota_injective Q)
@[simp]
theorem cliffordIotaRangeEquiv_apply (m : V) :
    ((cliffordIotaRangeEquiv Q) m : CliffordAlgebra Q) = CliffordAlgebra.ι Q m := rfl
@[simp]
theorem cliffordIotaRangeEquiv_symm_apply (x : LinearMap.range (CliffordAlgebra.ι Q)) :
    CliffordAlgebra.ι Q ((cliffordIotaRangeEquiv Q).symm x) = x := by
  exact congrArg Subtype.val ((cliffordIotaRangeEquiv Q).apply_symm_apply x)
noncomputable def spinConjAlgEquiv (x : spinGroup Q) :
    CliffordAlgebra Q ≃ₐ[K] CliffordAlgebra Q :=
  MulSemiringAction.toAlgEquiv K (CliffordAlgebra Q)
    (ConjAct.toConjAct (spinGroup.toUnits x))
@[simp]
theorem spinConjAlgEquiv_apply (x : spinGroup Q) (a : CliffordAlgebra Q) :
    spinConjAlgEquiv Q x a =
      ConjAct.toConjAct (spinGroup.toUnits x) • a := rfl
noncomputable def spinRangeAction (x : spinGroup Q) :
    LinearMap.range (CliffordAlgebra.ι Q) →ₗ[K] LinearMap.range (CliffordAlgebra.ι Q) where
  toFun y := by
    let z := spinConjAlgEquiv Q x y
    refine ⟨z, ?_⟩
    let m : V := Classical.choose y.property
    have hm : CliffordAlgebra.ι Q m = (y : CliffordAlgebra Q) := Classical.choose_spec y.property
    exact by
      change ConjAct.toConjAct (spinGroup.toUnits x) • (y : CliffordAlgebra Q) ∈
        LinearMap.range (CliffordAlgebra.ι Q)
      rw [← hm]
      exact spinGroup.conjAct_smul_ι_mem_range_ι
        (Q := Q) (x := spinGroup.toUnits x) x.prop m
  map_add' y z := by
    apply Subtype.ext
    simp [spinConjAlgEquiv]
  map_smul' a y := by
    apply Subtype.ext
    simp [spinConjAlgEquiv]
@[simp]
theorem spinRangeAction_apply (x : spinGroup Q)
    (y : LinearMap.range (CliffordAlgebra.ι Q)) :
    ((spinRangeAction Q x y : LinearMap.range (CliffordAlgebra.ι Q)) : CliffordAlgebra Q) =
      spinConjAlgEquiv Q x y := rfl
noncomputable def spinVectorAction (x : spinGroup Q) : V →ₗ[K] V :=
  (cliffordIotaRangeEquiv Q).symm.toLinearMap.comp
    ((spinRangeAction Q x).comp (cliffordIotaRangeEquiv Q).toLinearMap)
@[simp]
theorem spinVectorAction_ι (x : spinGroup Q) (m : V) :
    CliffordAlgebra.ι Q (spinVectorAction Q x m) =
      ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q m := by
  simp [spinVectorAction, spinConjAlgEquiv]
noncomputable def spinLinearEquiv (x : spinGroup Q) : V ≃ₗ[K] V :=
  { spinVectorAction Q x with
    invFun := spinVectorAction Q x⁻¹
    left_inv := by
      intro m
      apply cliffordIota_injective Q
      simp [spinVectorAction_ι]
    right_inv := by
      intro m
      apply cliffordIota_injective Q
      simp [spinVectorAction_ι] }
@[simp]
theorem spinLinearEquiv_apply (x : spinGroup Q) (m : V) :
    spinLinearEquiv Q x m = spinVectorAction Q x m := rfl
@[simp]
theorem spinLinearEquiv_ι (x : spinGroup Q) (m : V) :
    CliffordAlgebra.ι Q (spinLinearEquiv Q x m) =
      ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q m :=
  spinVectorAction_ι Q x m
theorem spinVector_preserves_quadratic (x : spinGroup Q) (m : V) :
    Q (spinLinearEquiv Q x m) = Q m := by
  have hsquare :
      CliffordAlgebra.ι Q (spinLinearEquiv Q x m) * CliffordAlgebra.ι Q (spinLinearEquiv Q x m) =
        algebraMap K (CliffordAlgebra Q) (Q m) := by
    calc
      CliffordAlgebra.ι Q (spinLinearEquiv Q x m) * CliffordAlgebra.ι Q (spinLinearEquiv Q x m) =
          spinConjAlgEquiv Q x (CliffordAlgebra.ι Q m) *
            spinConjAlgEquiv Q x (CliffordAlgebra.ι Q m) := by
              rw [spinLinearEquiv_ι Q x m]
              simp [spinConjAlgEquiv]
      _ = spinConjAlgEquiv Q x
            (CliffordAlgebra.ι Q m * CliffordAlgebra.ι Q m) := by
              symm
              exact (spinConjAlgEquiv Q x).map_mul _ _
      _ = spinConjAlgEquiv Q x (algebraMap K (CliffordAlgebra Q) (Q m)) := by
              rw [CliffordAlgebra.ι_sq_scalar (Q := Q)]
      _ = algebraMap K (CliffordAlgebra Q) (Q m) := by
              simp [spinConjAlgEquiv]
  have hsquare' :
      CliffordAlgebra.ι Q (spinLinearEquiv Q x m) * CliffordAlgebra.ι Q (spinLinearEquiv Q x m) =
        algebraMap K (CliffordAlgebra Q) (Q (spinLinearEquiv Q x m)) :=
    CliffordAlgebra.ι_sq_scalar (Q := Q) _
  apply cliffordAlgebraMap_injective Q
  exact hsquare'.symm.trans hsquare
noncomputable def spinIsometryEquiv (x : spinGroup Q) : Q.IsometryEquiv Q where
  toLinearEquiv := spinLinearEquiv Q x
  map_app' := spinVector_preserves_quadratic Q x
end Palomar


