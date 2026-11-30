-- Prove2me | Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
-- name    : Spinor_OddClassification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:33:05.582202+00:00
-- url     : https://prove2.me/theorems/450f93b0-bd91-5d27-ac41-b307a665399b
-- title:
--   Odd Classification
-- statement:
--   Definitions and structural lemmas for Odd Classification, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OddClassification.lean

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_80.hex_39.Thm_Spinor_finrank_evenExterior
import Theorems.hex_74.hex_a3.Thm_Spinor_finrank_oddExterior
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
namespace Spinor
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M]
open CliffordAlgebra
@[simps!]
def QuadraticMap.IsometryEquiv.prodAssoc
    {M₁ : Type*} {M₂ : Type*} {M₃ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
    [Module K M₁] [Module K M₂] [Module K M₃]
    (Q₁ : QuadraticForm K M₁) (Q₂ : QuadraticForm K M₂) (Q₃ : QuadraticForm K M₃) :
    ((Q₁.prod Q₂).prod Q₃).IsometryEquiv (Q₁.prod (Q₂.prod Q₃)) where
  toLinearEquiv := LinearEquiv.prodAssoc K M₁ M₂ M₃
  map_app' x := by
    rcases x with ⟨⟨x₁, x₂⟩, x₃⟩
    simp [QuadraticMap.prod_apply, add_assoc]
abbrev oddSplitForm (M : Type uM) [AddCommGroup M] [Module K M] :
    QuadraticForm K ((Module.Dual K M × M) × K) :=
  (QuadraticForm.dualProd K M).prod (QuadraticMap.sq (R := K))
section OddSplitOneUp
variable [FiniteDimensional K M] [Invertible (2 : K)]
theorem sq_nondegenerate :
    (QuadraticMap.sq (R := K) : QuadraticForm K K).Nondegenerate := by
  have hAssoc :
      (QuadraticMap.associated (QuadraticMap.sq (R := K) : QuadraticForm K K)).Nondegenerate := by
    rw [QuadraticMap.associated_sq]
    have hRefl : (LinearMap.mul K K).IsRefl := by
      intro x y
      simp [mul_comm]
    rw [hRefl.nondegenerate_iff_separatingLeft]
    intro x hx
    have h1 := hx 1
    simpa using h1
  exact (QuadraticMap.nondegenerate_associated_iff
    (Q := (QuadraticMap.sq (R := K) : QuadraticForm K K))).mp hAssoc
noncomputable def oddSplitOneUpIsometry :
    (CliffordAlgebra.EquivEven.Q' (oddSplitForm (K := K) M)).IsometryEquiv
      (QuadraticForm.dualProd K (⊤ : Submodule K (M × K))) := by
  let eAssoc :
      (CliffordAlgebra.EquivEven.Q' (oddSplitForm (K := K) M)).IsometryEquiv
        ((QuadraticForm.dualProd K M).prod
          ((QuadraticMap.sq (R := K) : QuadraticForm K K).prod (-QuadraticMap.sq (R := K)))) := by
    simpa [oddSplitForm, CliffordAlgebra.EquivEven.Q'] using
      (QuadraticMap.IsometryEquiv.prodAssoc
        (QuadraticForm.dualProd K M)
        (QuadraticMap.sq (R := K) : QuadraticForm K K)
        (-QuadraticMap.sq (R := K)))
  let eSq :
      ((QuadraticMap.sq (R := K) : QuadraticForm K K).prod (-QuadraticMap.sq (R := K))).IsometryEquiv
        (QuadraticForm.dualProd K K) :=
    QuadraticForm.toDualProdEquiv (K := K) (V := K)
      (QuadraticMap.sq (R := K)) (sq_nondegenerate (K := K))
  let eProd :
      ((QuadraticForm.dualProd K M).prod
        ((QuadraticMap.sq (R := K) : QuadraticForm K K).prod (-QuadraticMap.sq (R := K)))).IsometryEquiv
          ((QuadraticForm.dualProd K M).prod (QuadraticForm.dualProd K K)) :=
    (QuadraticMap.IsometryEquiv.refl (QuadraticForm.dualProd K M)).prod eSq
  let eDual :
      ((QuadraticForm.dualProd K M).prod (QuadraticForm.dualProd K K)).IsometryEquiv
        (QuadraticForm.dualProd K (M × K)) :=
    (QuadraticForm.dualProdProdIsometry (R := K) (M := M) (N := K)).symm
  let eTop :
      (QuadraticForm.dualProd K (M × K)).IsometryEquiv
        (QuadraticForm.dualProd K (⊤ : Submodule K (M × K))) :=
    QuadraticForm.dualProdIsometry (R := K)
      (Submodule.topEquiv.symm : (M × K) ≃ₗ[K] (⊤ : Submodule K (M × K)))
  exact eAssoc.trans (eProd.trans (eDual.trans eTop))
noncomputable def oddSplitEvenCliffordMap :
    CliffordAlgebra.even (CliffordAlgebra.EquivEven.Q' (oddSplitForm (K := K) M)) →ₐ[K]
      CliffordAlgebra.even (QuadraticForm.dualProd K (⊤ : Submodule K (M × K))) where
  toFun a := ⟨CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry a.1,
    cliffordMap_mem_evenOdd_zero (K := K) (oddSplitOneUpIsometry (K := K) (M := M)) a.2⟩
  map_zero' := by
    ext
    simp
  map_add' := by
    intro a b
    ext
    simp [map_add]
  map_one' := by
    ext
    simp
  map_mul' := by
    intro a b
    ext
    simp [map_mul]
  commutes' := by
    intro r
    ext
    simp
omit [FiniteDimensional K M] in
/-- The transported even Clifford map for the odd split one-up form is surjective. -/
theorem oddSplitEvenCliffordMap_surjective :
    Function.Surjective (oddSplitEvenCliffordMap (K := K) (M := M)) := by
  intro a
  refine ⟨⟨CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry a.1,
      cliffordMap_mem_evenOdd_zero (K := K) (oddSplitOneUpIsometry (K := K) (M := M)).symm a.2⟩, ?_⟩
  ext
  have hright :
      (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry.comp
          (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry =
        QuadraticMap.Isometry.id (QuadraticForm.dualProd K (⊤ : Submodule K (M × K))) := by
    ext v <;> simp [QuadraticMap.Isometry.comp_apply]
  have hmap :
      CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry
          (CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry a.1) =
        CliffordAlgebra.map
          ((oddSplitOneUpIsometry (K := K) (M := M)).toIsometry.comp
            (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry) a.1 := by
    change
      ((CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry).comp
          (CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry)) a.1 =
        CliffordAlgebra.map
          ((oddSplitOneUpIsometry (K := K) (M := M)).toIsometry.comp
            (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry) a.1
    exact congrArg (fun φ => φ a.1)
      (CliffordAlgebra.map_comp_map
        (f := (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry)
        (g := (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry))
  change
    CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry
      (CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry a.1) = a.1
  rw [hmap, hright, CliffordAlgebra.map_id]
  rfl
omit [FiniteDimensional K M] in
/-- The transported even Clifford map for the odd split one-up form is injective. -/
theorem oddSplitEvenCliffordMap_injective :
    Function.Injective (oddSplitEvenCliffordMap (K := K) (M := M)) := by
  intro a b h
  apply Subtype.ext
  have hval :
      CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry a.1 =
        CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry b.1 :=
    congrArg Subtype.val h
  have hback := congrArg (CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry) hval
  have hleft :
      (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry.comp
          (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry =
        QuadraticMap.Isometry.id (CliffordAlgebra.EquivEven.Q' (oddSplitForm (K := K) M)) := by
    ext v <;> simp [QuadraticMap.Isometry.comp_apply]
  have hmapa :
      CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry
          (CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry a.1) =
        CliffordAlgebra.map
          ((oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry.comp
            (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry) a.1 := by
    change
      ((CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry).comp
          (CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry)) a.1 =
        CliffordAlgebra.map
          ((oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry.comp
            (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry) a.1
    exact congrArg (fun φ => φ a.1)
      (CliffordAlgebra.map_comp_map
        (f := (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry)
        (g := (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry))
  have hmapb :
      CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry
          (CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry b.1) =
        CliffordAlgebra.map
          ((oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry.comp
            (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry) b.1 := by
    change
      ((CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry).comp
          (CliffordAlgebra.map (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry)) b.1 =
        CliffordAlgebra.map
          ((oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry.comp
            (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry) b.1
    exact congrArg (fun φ => φ b.1)
      (CliffordAlgebra.map_comp_map
        (f := (oddSplitOneUpIsometry (K := K) (M := M)).symm.toIsometry)
        (g := (oddSplitOneUpIsometry (K := K) (M := M)).toIsometry))
  rw [hmapa, hmapb, hleft, CliffordAlgebra.map_id] at hback
  exact hback
noncomputable def oddSplitOneUpEvenEquivProdEnd :
    CliffordAlgebra.even (CliffordAlgebra.EquivEven.Q' (oddSplitForm (K := K) M)) ≃ₐ[K]
      Module.End K (evenExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) ×
        Module.End K (oddExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) :=
  (AlgEquiv.ofBijective (oddSplitEvenCliffordMap (K := K) (M := M))
      ⟨oddSplitEvenCliffordMap_injective (K := K) (M := M),
        oddSplitEvenCliffordMap_surjective (K := K) (M := M)⟩).trans
    (evenSplitCliffordEquivProdEnd (K := K) (W := (⊤ : Submodule K (M × K))))
noncomputable def oddSplitCliffordEquivProdEnd :
    CliffordAlgebra (oddSplitForm (K := K) M) ≃ₐ[K]
      Module.End K (evenExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) ×
        Module.End K (oddExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) :=
  (CliffordAlgebra.equivEven (oddSplitForm (K := K) M)).trans
    (oddSplitOneUpEvenEquivProdEnd (K := K) (M := M))
theorem finrank_evenOddSplitOneUpExterior :
    Module.finrank K (evenExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) =
      2 ^ Module.finrank K M ∧
    Module.finrank K (oddExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) =
      2 ^ Module.finrank K M := by
  have hTopFinrank :
      Module.finrank K (⊤ : Submodule K (M × K)) = Module.finrank K M + 1 := by
    have htopEquiv :=
      (LinearEquiv.finrank_eq
        (Submodule.topEquiv : (⊤ : Submodule K (M × K)) ≃ₗ[K] (M × K))).symm
    rw [Module.finrank_prod] at htopEquiv
    calc
      Module.finrank K (⊤ : Submodule K (M × K)) = Module.finrank K M + Module.finrank K K :=
        htopEquiv.symm
      _ = Module.finrank K M + 1 := by simp
  have htop : 0 < Module.finrank K (⊤ : Submodule K (M × K)) := by
    rw [hTopFinrank]
    exact Nat.succ_pos _
  constructor
  · simpa [hTopFinrank] using
      finrank_evenExterior (K := K) (⊤ : Submodule K (M × K)) htop
  · simpa [hTopFinrank] using
      finrank_oddExterior (K := K) (⊤ : Submodule K (M × K)) htop
noncomputable def oddSplitCliffordEquivProdMatrix :
    CliffordAlgebra (oddSplitForm (K := K) M) ≃ₐ[K]
      Matrix (Fin (2 ^ Module.finrank K M)) (Fin (2 ^ Module.finrank K M)) K ×
        Matrix (Fin (2 ^ Module.finrank K M)) (Fin (2 ^ Module.finrank K M)) K := by
  let bTop := Module.finBasis K (⊤ : Submodule K (M × K))
  letI : FiniteDimensional K (IsotropicExteriorModel (K := K) (⊤ : Submodule K (M × K))) :=
    bTop.ExteriorAlgebra.finiteDimensional_of_finite
  let hEven := (finrank_evenOddSplitOneUpExterior (K := K) (M := M)).1
  let hOdd := (finrank_evenOddSplitOneUpExterior (K := K) (M := M)).2
  let bEven :
      Module.Basis (Fin (2 ^ Module.finrank K M)) K
        (evenExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) :=
    Module.finBasisOfFinrankEq K
      (evenExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) hEven
  let bOdd :
      Module.Basis (Fin (2 ^ Module.finrank K M)) K
        (oddExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) :=
    Module.finBasisOfFinrankEq K
      (oddExteriorSubmodule (K := K) (⊤ : Submodule K (M × K))) hOdd
  exact (oddSplitCliffordEquivProdEnd (K := K) (M := M)).trans
    (AlgEquiv.prodCongr (LinearMap.toMatrixAlgEquiv bEven) (LinearMap.toMatrixAlgEquiv bOdd))
end OddSplitOneUp
section DualProdLine
noncomputable def dualProdLineTopIsometry :
    (QuadraticForm.dualProd K K).IsometryEquiv
      (QuadraticForm.dualProd K (⊤ : Submodule K K)) :=
  QuadraticForm.dualProdIsometry (R := K)
    (Submodule.topEquiv.symm : K ≃ₗ[K] (⊤ : Submodule K K))
noncomputable def dualProdLineEvenCliffordMap :
    CliffordAlgebra.even (QuadraticForm.dualProd K K) →ₐ[K]
      CliffordAlgebra.even (QuadraticForm.dualProd K (⊤ : Submodule K K)) where
  toFun a := ⟨CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry a.1,
    cliffordMap_mem_evenOdd_zero (K := K) (dualProdLineTopIsometry (K := K)) a.2⟩
  map_zero' := by
    ext
    simp
  map_add' := by
    intro a b
    ext
    simp [map_add]
  map_one' := by
    ext
    simp
  map_mul' := by
    intro a b
    ext
    simp [map_mul]
  commutes' := by
    intro r
    ext
    simp
theorem dualProdLineEvenCliffordMap_surjective :
    Function.Surjective (dualProdLineEvenCliffordMap (K := K)) := by
  intro a
  refine ⟨⟨CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry a.1,
      cliffordMap_mem_evenOdd_zero (K := K) (dualProdLineTopIsometry (K := K)).symm a.2⟩, ?_⟩
  ext
  have hright :
      (dualProdLineTopIsometry (K := K)).toIsometry.comp
          (dualProdLineTopIsometry (K := K)).symm.toIsometry =
        QuadraticMap.Isometry.id (QuadraticForm.dualProd K (⊤ : Submodule K K)) := by
    ext v <;> simp [QuadraticMap.Isometry.comp_apply]
  have hmap :
      CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry
          (CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry a.1) =
        CliffordAlgebra.map
          ((dualProdLineTopIsometry (K := K)).toIsometry.comp
            (dualProdLineTopIsometry (K := K)).symm.toIsometry) a.1 := by
    change
      ((CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry).comp
          (CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry)) a.1 =
        CliffordAlgebra.map
          ((dualProdLineTopIsometry (K := K)).toIsometry.comp
            (dualProdLineTopIsometry (K := K)).symm.toIsometry) a.1
    exact congrArg (fun φ => φ a.1)
      (CliffordAlgebra.map_comp_map
        (f := (dualProdLineTopIsometry (K := K)).toIsometry)
        (g := (dualProdLineTopIsometry (K := K)).symm.toIsometry))
  change
    CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry
      (CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry a.1) = a.1
  rw [hmap, hright, CliffordAlgebra.map_id]
  rfl
theorem dualProdLineEvenCliffordMap_injective :
    Function.Injective (dualProdLineEvenCliffordMap (K := K)) := by
  intro a b h
  apply Subtype.ext
  have hval :
      CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry a.1 =
        CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry b.1 :=
    congrArg Subtype.val h
  have hback :=
    congrArg (CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry) hval
  have hleft :
      (dualProdLineTopIsometry (K := K)).symm.toIsometry.comp
          (dualProdLineTopIsometry (K := K)).toIsometry =
        QuadraticMap.Isometry.id (QuadraticForm.dualProd K K) := by
    ext v <;> simp [dualProdLineTopIsometry, QuadraticMap.Isometry.comp_apply,
      QuadraticForm.dualProdIsometry]
  have hmapa :
      CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry
          (CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry a.1) =
        CliffordAlgebra.map
          ((dualProdLineTopIsometry (K := K)).symm.toIsometry.comp
            (dualProdLineTopIsometry (K := K)).toIsometry) a.1 := by
    change
      ((CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry).comp
          (CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry)) a.1 =
        CliffordAlgebra.map
          ((dualProdLineTopIsometry (K := K)).symm.toIsometry.comp
            (dualProdLineTopIsometry (K := K)).toIsometry) a.1
    exact congrArg (fun φ => φ a.1)
      (CliffordAlgebra.map_comp_map
        (f := (dualProdLineTopIsometry (K := K)).symm.toIsometry)
        (g := (dualProdLineTopIsometry (K := K)).toIsometry))
  have hmapb :
      CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry
          (CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry b.1) =
        CliffordAlgebra.map
          ((dualProdLineTopIsometry (K := K)).symm.toIsometry.comp
            (dualProdLineTopIsometry (K := K)).toIsometry) b.1 := by
    change
      ((CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).symm.toIsometry).comp
          (CliffordAlgebra.map (dualProdLineTopIsometry (K := K)).toIsometry)) b.1 =
        CliffordAlgebra.map
          ((dualProdLineTopIsometry (K := K)).symm.toIsometry.comp
            (dualProdLineTopIsometry (K := K)).toIsometry) b.1
    exact congrArg (fun φ => φ b.1)
      (CliffordAlgebra.map_comp_map
        (f := (dualProdLineTopIsometry (K := K)).symm.toIsometry)
        (g := (dualProdLineTopIsometry (K := K)).toIsometry))
  rw [hmapa, hmapb, hleft, CliffordAlgebra.map_id] at hback
  exact hback
variable [Invertible (2 : K)]
theorem finrank_evenOddDualProdLineExterior :
    Module.finrank K (evenExteriorSubmodule (K := K) (⊤ : Submodule K K)) = 1 ∧
      Module.finrank K (oddExteriorSubmodule (K := K) (⊤ : Submodule K K)) = 1 := by
  have hTopFinrank : Module.finrank K (⊤ : Submodule K K) = 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.topEquiv : (⊤ : Submodule K K) ≃ₗ[K] K)]
    simp
  have htop : 0 < Module.finrank K (⊤ : Submodule K K) := by
    rw [hTopFinrank]
    exact Nat.succ_pos 0
  constructor
  · simpa [hTopFinrank] using
      finrank_evenExterior (K := K) (⊤ : Submodule K K) htop
  · simpa [hTopFinrank] using
      finrank_oddExterior (K := K) (⊤ : Submodule K K) htop
noncomputable def dualProdLineEvenCliffordEquivProd :
    CliffordAlgebra.even (QuadraticForm.dualProd K K) ≃ₐ[K] K × K := by
  let bTop := Module.finBasis K (⊤ : Submodule K K)
  letI : FiniteDimensional K (IsotropicExteriorModel (K := K) (⊤ : Submodule K K)) :=
    bTop.ExteriorAlgebra.finiteDimensional_of_finite
  let hEven := (finrank_evenOddDualProdLineExterior (K := K)).1
  let hOdd := (finrank_evenOddDualProdLineExterior (K := K)).2
  let bEven :
      Module.Basis (Fin 1) K (evenExteriorSubmodule (K := K) (⊤ : Submodule K K)) :=
    Module.finBasisOfFinrankEq K
      (evenExteriorSubmodule (K := K) (⊤ : Submodule K K)) hEven
  let bOdd :
      Module.Basis (Fin 1) K (oddExteriorSubmodule (K := K) (⊤ : Submodule K K)) :=
    Module.finBasisOfFinrankEq K
      (oddExteriorSubmodule (K := K) (⊤ : Submodule K K)) hOdd
  let e : Fin 1 ≃ Unit := finOneEquiv
  exact
    (AlgEquiv.ofBijective (dualProdLineEvenCliffordMap (K := K))
      ⟨dualProdLineEvenCliffordMap_injective (K := K),
        dualProdLineEvenCliffordMap_surjective (K := K)⟩).trans
      ((evenSplitCliffordEquivProdEnd (K := K) (⊤ : Submodule K K)).trans
        (AlgEquiv.prodCongr
          ((LinearMap.toMatrixAlgEquiv bEven).trans
            ((Matrix.reindexAlgEquiv K K e).trans
              (Matrix.uniqueAlgEquiv (R := K) (A := K) (m := Unit))))
          ((LinearMap.toMatrixAlgEquiv bOdd).trans
            ((Matrix.reindexAlgEquiv K K e).trans
              (Matrix.uniqueAlgEquiv (R := K) (A := K) (m := Unit))))))
noncomputable def dualProdLineTopCoord : Module.Dual K (⊤ : Submodule K K) :=
  { toFun := fun x => x.1
    map_add' := by simp
    map_smul' := by simp }
noncomputable def dualProdLineTopPrimal : (⊤ : Submodule K K) := ⟨1, by simp⟩
noncomputable def dualProdLineTopEvenUnit :
    evenExteriorSubmodule (K := K) (⊤ : Submodule K K) := ⟨1, by
  refine (mem_evenExteriorSubmodule_of_mem_exteriorPower (K := K)
    (W := (⊤ : Submodule K K)) (n := 0)
    (x := (1 : IsotropicExteriorModel (K := K) (⊤ : Submodule K K)))) ?_ (by simp)
  change (1 : IsotropicExteriorModel (K := K) (⊤ : Submodule K K)) ∈
    (LinearMap.range (ExteriorAlgebra.ι K : (⊤ : Submodule K K) →ₗ[K]
      IsotropicExteriorModel (K := K) (⊤ : Submodule K K)) ^ 0)
  simp⟩
noncomputable def dualProdLineTopOddUnit :
    oddExteriorSubmodule (K := K) (⊤ : Submodule K K) :=
  ⟨ExteriorAlgebra.ι K (dualProdLineTopPrimal (K := K)), by
    refine (mem_oddExteriorSubmodule_of_mem_exteriorPower (K := K)
      (W := (⊤ : Submodule K K)) (n := 1)
      (x := ExteriorAlgebra.ι K (dualProdLineTopPrimal (K := K)))) ?_ (by simp)
    change ExteriorAlgebra.ι K (dualProdLineTopPrimal (K := K)) ∈
      (LinearMap.range (ExteriorAlgebra.ι K : (⊤ : Submodule K K) →ₗ[K]
        IsotropicExteriorModel (K := K) (⊤ : Submodule K K)) ^ 1)
    rw [pow_one]
    exact LinearMap.mem_range_self _ _⟩
noncomputable def dualProdLineTopDualGenerator :
    CliffordAlgebra (QuadraticForm.dualProd K (⊤ : Submodule K K)) :=
  CliffordAlgebra.ι _ (dualProdLineTopCoord (K := K), 0)
noncomputable def dualProdLineTopPrimalGenerator :
    CliffordAlgebra (QuadraticForm.dualProd K (⊤ : Submodule K K)) :=
  CliffordAlgebra.ι _ (0, dualProdLineTopPrimal (K := K))
noncomputable def dualProdLineTopProjectorLeft :
    CliffordAlgebra.even (QuadraticForm.dualProd K (⊤ : Submodule K K)) :=
  ⟨dualProdLineTopDualGenerator (K := K) * dualProdLineTopPrimalGenerator (K := K),
    CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero
      (Q := QuadraticForm.dualProd K (⊤ : Submodule K K))
      (dualProdLineTopCoord (K := K), 0) (0, dualProdLineTopPrimal (K := K))⟩
noncomputable def dualProdLineAmbientDualGenerator :
    CliffordAlgebra (QuadraticForm.dualProd K K) :=
  CliffordAlgebra.ι (QuadraticForm.dualProd K K) ((show Module.Dual K K from LinearMap.id), 0)
noncomputable def dualProdLineAmbientPrimalGenerator :
    CliffordAlgebra (QuadraticForm.dualProd K K) :=
  CliffordAlgebra.ι (QuadraticForm.dualProd K K) (0, (1 : K))
noncomputable def dualProdLineAmbientProjectorLeft :
    CliffordAlgebra.even (QuadraticForm.dualProd K K) :=
  ⟨dualProdLineAmbientDualGenerator (K := K) * dualProdLineAmbientPrimalGenerator (K := K),
    CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Q := QuadraticForm.dualProd K K)
      ((show Module.Dual K K from LinearMap.id), 0) (0, (1 : K))⟩
noncomputable def dualProdLineAmbientProjectorRight :
    CliffordAlgebra.even (QuadraticForm.dualProd K K) :=
  ⟨dualProdLineAmbientPrimalGenerator (K := K) * dualProdLineAmbientDualGenerator (K := K),
    CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Q := QuadraticForm.dualProd K K)
      (0, (1 : K)) ((show Module.Dual K K from LinearMap.id), 0)⟩
end DualProdLine
end Spinor


