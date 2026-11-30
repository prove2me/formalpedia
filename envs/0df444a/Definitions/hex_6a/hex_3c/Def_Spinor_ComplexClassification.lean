-- Prove2me | Definitions.hex_6a.hex_3c.Def_Spinor_ComplexClassification
-- name    : Spinor_ComplexClassification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:33:29.23825+00:00
-- url     : https://prove2.me/theorems/6a3ccf48-fc54-5b05-8998-6e55a0a7045c
-- title:
--   Complex Classification
-- statement:
--   Definitions and structural lemmas for Complex Classification, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ComplexClassification.lean

import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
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
open QuadraticMap
namespace Spinor
noncomputable section
abbrev complexSumSquares (ι : Type*) [Fintype ι] : QuadraticForm ℂ (ι → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (1 : ι → ℂ)
theorem complexSumSquares_nondegenerate (ι : Type*) [Fintype ι] :
    (complexSumSquares ι).Nondegenerate := by
  classical
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
  ext x
  constructor
  · intro hx
    ext i
    exact (Pi.mem_spanSubset_iff.mp hx) i (by simp)
  · intro hx
    rw [hx]
    simp
theorem complexSumSquares_prodNeg_comp_sumArrowLequivProdArrow
    (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (((complexSumSquares ι).prod (-complexSumSquares κ)).comp
        (LinearEquiv.sumArrowLequivProdArrow ι κ ℂ ℂ)) =
      QuadraticMap.weightedSumSquares ℂ
        (Sum.elim (fun _ : ι => (1 : ℂ)) (fun _ : κ => (-1 : ℂ))) := by
  refine QuadraticMap.ext fun x => ?_
  simp [complexSumSquares, QuadraticMap.weightedSumSquares_apply]
noncomputable def complexEvenSplitIsometry (n : ℕ) :
    (complexSumSquares (Fin n ⊕ Fin n)).IsometryEquiv
      ((complexSumSquares (Fin n)).prod (-complexSumSquares (Fin n))) := by
  let unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let splitIso :
      (complexSumSquares (Fin n ⊕ Fin n)).IsometryEquiv
        (QuadraticMap.weightedSumSquares ℂ
          (Sum.elim (fun _ : Fin n => (1 : ℂ)) (fun _ : Fin n => (-1 : ℂ)))) :=
    QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares
      (u := Sum.elim (fun _ : Fin n => (1 : ℂˣ)) (fun _ : Fin n => unitI))
      (w := (1 : (Fin n ⊕ Fin n) → ℂ))
      (w' := Sum.elim (fun _ : Fin n => (1 : ℂ)) (fun _ : Fin n => (-1 : ℂ)))
      (by
        intro i
        cases i <;> simp [unitI, Complex.I_sq])
  let prodIso :
      ((complexSumSquares (Fin n)).prod (-complexSumSquares (Fin n))).IsometryEquiv
        (QuadraticMap.weightedSumSquares ℂ
          (Sum.elim (fun _ : Fin n => (1 : ℂ)) (fun _ : Fin n => (-1 : ℂ)))) := by
    simpa [complexSumSquares_prodNeg_comp_sumArrowLequivProdArrow]
      using
        (QuadraticMap.isometryEquivOfCompLinearEquiv
          ((complexSumSquares (Fin n)).prod (-complexSumSquares (Fin n)))
          (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℂ ℂ))
  exact splitIso.trans prodIso.symm
noncomputable def complexEvenCliffordEquivMatrix (n : ℕ) :
    CliffordAlgebra (complexSumSquares (Fin n ⊕ Fin n)) ≃ₐ[ℂ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have hfin := Module.finrank_fintype_fun_eq_card (R := ℂ) (η := Fin n)
  rw [Fintype.card_fin] at hfin
  let e : Fin (2 ^ Module.finrank ℂ (Fin n → ℂ)) ≃ Fin (2 ^ n) :=
    Equiv.cast (by rw [hfin])
  exact
    ((CliffordAlgebra.equivOfIsometry (complexEvenSplitIsometry n)).trans
      (prodNegCliffordEquivMatrix (K := ℂ) (V := Fin n → ℂ)
        (complexSumSquares (Fin n)) (complexSumSquares_nondegenerate (ι := Fin n)))).trans
      (Matrix.reindexAlgEquiv ℂ ℂ e)
abbrev complexOddForm (n : ℕ) : QuadraticForm ℂ (((Fin n ⊕ Fin n) → ℂ) × ℂ) :=
  (complexSumSquares (Fin n ⊕ Fin n)).prod (QuadraticMap.sq (R := ℂ))
noncomputable def complexOddSplitIsometry (n : ℕ) :
    (complexOddForm n).IsometryEquiv
      (oddSplitForm (K := ℂ)
        (diagSubmodule (K := ℂ) (V := Fin n → ℂ))) := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let Q : QuadraticForm ℂ (Fin n → ℂ) := complexSumSquares (Fin n)
  let hQ : Q.Nondegenerate := complexSumSquares_nondegenerate (ι := Fin n)
  exact
    ((complexEvenSplitIsometry n).prod (QuadraticMap.IsometryEquiv.refl _)).trans
      ((prodNegSplitIsometry (K := ℂ) (V := Fin n → ℂ) Q hQ).prod
        (QuadraticMap.IsometryEquiv.refl _))
noncomputable def complexOddCliffordEquivProdMatrix (n : ℕ) :
    CliffordAlgebra (complexOddForm n) ≃ₐ[ℂ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ ×
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let M := diagSubmodule (K := ℂ) (V := Fin n → ℂ)
  have hfinM : Module.finrank ℂ M = n := by
    simpa [M, Fintype.card_fin] using
      (finrank_diagSubmodule (K := ℂ) (V := Fin n → ℂ)).trans
        (Module.finrank_fintype_fun_eq_card (R := ℂ) (η := Fin n))
  let e : Fin (2 ^ Module.finrank ℂ M) ≃ Fin (2 ^ n) :=
    Equiv.cast (by rw [hfinM])
  exact
    ((CliffordAlgebra.equivOfIsometry (complexOddSplitIsometry n)).trans
      (oddSplitCliffordEquivProdMatrix (K := ℂ) (M := M))).trans
        (AlgEquiv.prodCongr (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.reindexAlgEquiv ℂ ℂ e))
end
end Spinor


