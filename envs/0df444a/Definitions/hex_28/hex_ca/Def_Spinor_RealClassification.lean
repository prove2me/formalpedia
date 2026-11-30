-- Prove2me | Definitions.hex_28.hex_ca.Def_Spinor_RealClassification
-- name    : Spinor_RealClassification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:33:29.907672+00:00
-- url     : https://prove2.me/theorems/28cadb13-d6d7-519c-bc98-1a0477536f9f
-- title:
--   Real Classification
-- statement:
--   Definitions and structural lemmas for Real Classification, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/RealClassification.lean

import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.Matrix.Unique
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
namespace Spinor
noncomputable section
abbrev realSumSquares (ι : Type*) [Fintype ι] : QuadraticForm ℝ (ι → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ)
theorem realSumSquares_nondegenerate (ι : Type*) [Fintype ι] :
    (realSumSquares ι).Nondegenerate := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
  ext x
  constructor
  · intro hx
    ext i
    exact (Pi.mem_spanSubset_iff.mp hx) i (by simp)
  · intro hx
    rw [hx]
    simp
abbrev standardSignatureForm (p q : ℕ) : QuadraticForm ℝ ((Fin p ⊕ Fin q) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : Fin p => (1 : ℝ)) (fun _ : Fin q => (-1 : ℝ)))
theorem realSumSquares_prodNeg_comp_sumArrowLequivProdArrow
    (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (((realSumSquares ι).prod (-realSumSquares κ)).comp
        (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ)) =
      QuadraticMap.weightedSumSquares ℝ
        (Sum.elim (fun _ : ι => (1 : ℝ)) (fun _ : κ => (-1 : ℝ))) := by
  refine QuadraticMap.ext fun x => ?_
  simp [realSumSquares, QuadraticMap.weightedSumSquares_apply]
theorem standardSignatureForm_n_n_comp_sumArrowLequivProdArrow (n : ℕ) :
    (((realSumSquares (Fin n)).prod (-realSumSquares (Fin n))).comp
        (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ)) =
      standardSignatureForm n n := by
  simpa [standardSignatureForm] using
    realSumSquares_prodNeg_comp_sumArrowLequivProdArrow (Fin n) (Fin n)
noncomputable def realSplitIsometry (n : ℕ) :
    (standardSignatureForm n n).IsometryEquiv
      ((realSumSquares (Fin n)).prod (-realSumSquares (Fin n))) := by
  simpa [standardSignatureForm_n_n_comp_sumArrowLequivProdArrow] using
    (QuadraticMap.isometryEquivOfCompLinearEquiv
      ((realSumSquares (Fin n)).prod (-realSumSquares (Fin n)))
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ)).symm
noncomputable def realSplitCliffordEquivMatrix (n : ℕ) :
    CliffordAlgebra (standardSignatureForm n n) ≃ₐ[ℝ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hfin := Module.finrank_fintype_fun_eq_card (R := ℝ) (η := Fin n)
  rw [Fintype.card_fin] at hfin
  let e : Fin (2 ^ Module.finrank ℝ (Fin n → ℝ)) ≃ Fin (2 ^ n) :=
    Equiv.cast (by rw [hfin])
  exact
    ((CliffordAlgebra.equivOfIsometry (realSplitIsometry n)).trans
      (prodNegCliffordEquivMatrix (K := ℝ) (V := Fin n → ℝ)
        (realSumSquares (Fin n)) (realSumSquares_nondegenerate (Fin n)))).trans
      (Matrix.reindexAlgEquiv ℝ ℝ e)
noncomputable def realSplitEvenCliffordEquivProdMatrix (n : ℕ) (hn : 0 < n) :
    CliffordAlgebra.even (standardSignatureForm n n) ≃ₐ[ℝ]
      Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℝ ×
        Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℝ := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hfin := Module.finrank_fintype_fun_eq_card (R := ℝ) (η := Fin n)
  rw [Fintype.card_fin] at hfin
  have hV : 0 < Module.finrank ℝ (Fin n → ℝ) := by
    rw [hfin]
    exact hn
  let e : Fin (2 ^ (Module.finrank ℝ (Fin n → ℝ) - 1)) ≃ Fin (2 ^ (n - 1)) :=
    Equiv.cast (by rw [hfin])
  exact ((evenCliffordEquivOfIsometry (realSplitIsometry n)).trans
    (evenProdNegCliffordEquivProdMatrix (K := ℝ) (V := Fin n → ℝ)
      (realSumSquares (Fin n)) (realSumSquares_nondegenerate (Fin n)) hV)).trans
    (AlgEquiv.prodCongr (Matrix.reindexAlgEquiv ℝ ℝ e) (Matrix.reindexAlgEquiv ℝ ℝ e))
abbrev realOddSplitPositiveForm (n : ℕ) :
    QuadraticForm ℝ (((Fin n ⊕ Fin n) → ℝ) × ℝ) :=
  (standardSignatureForm n n).prod (QuadraticMap.sq (R := ℝ))
noncomputable def realOddSplitPositiveIsometry (n : ℕ) :
    (realOddSplitPositiveForm n).IsometryEquiv
      (oddSplitForm (K := ℝ) (diagSubmodule (K := ℝ) (V := Fin n → ℝ))) := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let Q : QuadraticForm ℝ (Fin n → ℝ) := realSumSquares (Fin n)
  let hQ : Q.Nondegenerate := realSumSquares_nondegenerate (Fin n)
  simpa [realOddSplitPositiveForm, oddSplitForm] using
    ((realSplitIsometry n).prod (QuadraticMap.IsometryEquiv.refl _)).trans
      ((prodNegSplitIsometry (K := ℝ) (V := Fin n → ℝ) Q hQ).prod
        (QuadraticMap.IsometryEquiv.refl _))
noncomputable def realOddSplitPositiveCliffordEquivProdMatrix (n : ℕ) :
    CliffordAlgebra (realOddSplitPositiveForm n) ≃ₐ[ℝ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ ×
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let M := diagSubmodule (K := ℝ) (V := Fin n → ℝ)
  have hfinM : Module.finrank ℝ M = n := by
    simpa [M, Fintype.card_fin] using
      (finrank_diagSubmodule (K := ℝ) (V := Fin n → ℝ)).trans
        (Module.finrank_fintype_fun_eq_card (R := ℝ) (η := Fin n))
  let e : Fin (2 ^ Module.finrank ℝ M) ≃ Fin (2 ^ n) :=
    Equiv.cast (by rw [hfinM])
  exact
    ((CliffordAlgebra.equivOfIsometry (realOddSplitPositiveIsometry n)).trans
      (oddSplitCliffordEquivProdMatrix (K := ℝ) (M := M))).trans
        (AlgEquiv.prodCongr (Matrix.reindexAlgEquiv ℝ ℝ e) (Matrix.reindexAlgEquiv ℝ ℝ e))
noncomputable def realCl11SplitIsometry :
    (standardSignatureForm 1 1).IsometryEquiv
      ((realSumSquares (Fin 1)).prod (-realSumSquares (Fin 1))) :=
  realSplitIsometry 1
noncomputable def realClifford_1_1_equivMatrix2 :
    CliffordAlgebra (standardSignatureForm 1 1) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := by
  simpa using realSplitCliffordEquivMatrix 1
namespace RealClassification
open scoped Quaternion
abbrev Q_0_0 : QuadraticForm ℝ Unit :=
  0
noncomputable def cl_0_0_equivReal :
    CliffordAlgebra Q_0_0 ≃ₐ[ℝ] ℝ := by
  simpa [Q_0_0] using (CliffordAlgebraRing.equiv (R := ℝ))
abbrev Q_n_n (n : ℕ) : QuadraticForm ℝ ((Fin n ⊕ Fin n) → ℝ) :=
  standardSignatureForm n n
noncomputable def cl_n_n_equivMatrix (n : ℕ) :
    CliffordAlgebra (Q_n_n n) ≃ₐ[ℝ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ := by
  simpa [Q_n_n] using realSplitCliffordEquivMatrix n
noncomputable def cl_n_n_even_equivProdMatrix (n : ℕ) (hn : 0 < n) :
    CliffordAlgebra.even (Q_n_n n) ≃ₐ[ℝ]
      Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℝ ×
        Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℝ := by
  simpa [Q_n_n] using realSplitEvenCliffordEquivProdMatrix n hn
abbrev Q_succ_n_n (n : ℕ) :
    QuadraticForm ℝ (((Fin n ⊕ Fin n) → ℝ) × ℝ) :=
  realOddSplitPositiveForm n
noncomputable def cl_succ_n_n_equivProdMatrix (n : ℕ) :
    CliffordAlgebra (Q_succ_n_n n) ≃ₐ[ℝ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ ×
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ := by
  simpa [Q_succ_n_n] using realOddSplitPositiveCliffordEquivProdMatrix n
abbrev Q_1_0 : QuadraticForm ℝ ℝ :=
  QuadraticMap.sq (R := ℝ)
noncomputable def cl_1_0_equivRealProd :
    CliffordAlgebra Q_1_0 ≃ₐ[ℝ] ℝ × ℝ := by
  let e : ℝ ≃ₗ[ℝ] (((Fin 0 ⊕ Fin 0) → ℝ) × ℝ) :=
    { toFun := fun r => (0, r)
      invFun := fun x => x.2
      left_inv := fun r => rfl
      right_inv := fun x => by
        rcases x with ⟨f, r⟩
        have hf : f = 0 := Subsingleton.elim _ _
        simp [hf]
      map_add' := fun x y => by
        ext <;> simp
      map_smul' := fun a x => by
        ext <;> simp }
  let iso : Q_1_0.IsometryEquiv (realOddSplitPositiveForm 0) :=
    { toLinearEquiv := e
      map_app' := fun r => by
        simp [e, Q_1_0, realOddSplitPositiveForm, standardSignatureForm] }
  let hodd :
      CliffordAlgebra (realOddSplitPositiveForm 0) ≃ₐ[ℝ]
        Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := by
    simpa using realOddSplitPositiveCliffordEquivProdMatrix 0
  let efin : Fin 1 ≃ Unit := finOneEquiv
  let emat : Matrix (Fin 1) (Fin 1) ℝ ≃ₐ[ℝ] ℝ :=
    (Matrix.reindexAlgEquiv ℝ ℝ efin).trans
      (Matrix.uniqueAlgEquiv (R := ℝ) (A := ℝ) (m := Unit))
  exact ((CliffordAlgebra.equivOfIsometry iso).trans hodd).trans
    (AlgEquiv.prodCongr emat emat)
abbrev Q_0_1 : QuadraticForm ℝ ℝ := CliffordAlgebraComplex.Q
noncomputable def cl_0_1_equivComplex :
    CliffordAlgebra Q_0_1 ≃ₐ[ℝ] ℂ :=
  CliffordAlgebraComplex.equiv
abbrev Q_0_2 : QuadraticForm ℝ (ℝ × ℝ) :=
  CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)
noncomputable def cl_0_2_equivQuaternion :
    CliffordAlgebra Q_0_2 ≃ₐ[ℝ] ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)] :=
  CliffordAlgebraQuaternion.equiv (R := ℝ) (c₁ := (-1 : ℝ)) (c₂ := (-1 : ℝ))
end RealClassification
end
end Spinor


