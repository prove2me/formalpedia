-- Prove2me | Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
-- name    : Spinor_ProdNeg
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:32:32.273222+00:00
-- url     : https://prove2.me/theorems/c7091a8c-075a-566b-9ef6-0e2665e0d31c
-- title:
--   Prod Neg
-- statement:
--   Definitions and structural lemmas for Prod Neg, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_80.hex_39.Thm_Spinor_finrank_evenExterior
import Theorems.hex_b2.hex_f5.Thm_Spinor_finrank_isotropicExteriorModel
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
namespace QuadraticForm
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
section ToDualProdInjective
variable [Invertible (2 : K)]
theorem toDualProd_injective (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    Function.Injective (QuadraticForm.toDualProd Q) := by
  have hzero :
      ∀ {x y : V}, (QuadraticForm.toDualProd Q).toLinearMap (x, y) = 0 → x = 0 ∧ y = 0 := by
    intro x y hz
    have hxy : x - y = 0 := by
      simpa [QuadraticForm.toDualProd] using congrArg Prod.snd hz
    have hy : y = x := by simpa using (sub_eq_zero.mp hxy).symm
    subst y
    have hassoc2 : (2 : K) • Q.associated x = 0 := by
      simpa [QuadraticForm.toDualProd, two_smul] using congrArg Prod.fst hz
    have hassoc : Q.associated x = 0 :=
      (isUnit_of_invertible (2 : K)).smul_eq_zero.mp hassoc2
    have hassoc_injective : Function.Injective Q.associated := by
      apply LinearMap.ker_eq_bot.mp
      rw [← QuadraticMap.radical_eq_ker_associated, hQ.radical_eq_bot]
    have hx : x = 0 := hassoc_injective (by simpa using hassoc)
    exact ⟨hx, hx⟩
  intro z w hzw
  rcases z with ⟨x₁, x₂⟩
  rcases w with ⟨y₁, y₂⟩
  have hz :
      (QuadraticForm.toDualProd Q).toLinearMap ((x₁, x₂) - (y₁, y₂)) = 0 := by
    rw [map_sub]
    simpa using sub_eq_zero.mpr hzw
  have hzero' := hzero hz
  ext
  · exact sub_eq_zero.mp hzero'.1
  · exact sub_eq_zero.mp hzero'.2
end ToDualProdInjective
section ToDualProdEquiv
variable [FiniteDimensional K V] [Invertible (2 : K)]
noncomputable def toDualProdEquiv (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (Q.prod <| -Q).IsometryEquiv (QuadraticForm.dualProd K V) where
  toLinearEquiv :=
    LinearEquiv.ofInjectiveOfFinrankEq (QuadraticForm.toDualProd Q).toLinearMap
      (toDualProd_injective (K := K) (V := V) Q hQ) <| by
        have hdual : Module.finrank K (Module.Dual K V) = Module.finrank K V := by
          classical exact LinearEquiv.finrank_eq (Module.Basis.ofVectorSpace K V).toDualEquiv.symm
        rw [Module.finrank_prod, Module.finrank_prod, hdual]
  map_app' x := by
    simpa [LinearEquiv.coe_ofInjectiveOfFinrankEq] using (QuadraticForm.toDualProd Q).map_app' x
end ToDualProdEquiv
end QuadraticForm
namespace Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
section DiagonalModel
def diagLinearMap : V →ₗ[K] V × V :=
  LinearMap.prod LinearMap.id LinearMap.id
def diagSubmodule : Submodule K (V × V) :=
  LinearMap.range (diagLinearMap (K := K) (V := V))
theorem diagLinearMap_injective : Function.Injective (diagLinearMap (K := K) (V := V)) := by
  intro x y hxy
  simpa [diagLinearMap] using congrArg Prod.fst hxy
noncomputable def diagLinearEquiv : V ≃ₗ[K] diagSubmodule (K := K) (V := V) :=
  LinearEquiv.ofInjective (diagLinearMap (K := K) (V := V))
    (diagLinearMap_injective (K := K) (V := V))
theorem finrank_diagSubmodule [FiniteDimensional K V] :
    Module.finrank K (diagSubmodule (K := K) (V := V)) = Module.finrank K V := by
  simpa using (LinearEquiv.finrank_eq (diagLinearEquiv (K := K) (V := V))).symm
end DiagonalModel
abbrev prodNegSpinorModule :=
  IsotropicExteriorModel (K := K) (diagSubmodule (K := K) (V := V))
noncomputable abbrev evenProdNegSpinorModule :=
  evenExteriorSubmodule (K := K) (diagSubmodule (K := K) (V := V))
noncomputable abbrev oddProdNegSpinorModule :=
  oddExteriorSubmodule (K := K) (diagSubmodule (K := K) (V := V))
section ProdNegDimensions
variable [FiniteDimensional K V]
theorem finrank_prodNegSpinorModule :
    Module.finrank K (prodNegSpinorModule (K := K) (V := V)) = 2 ^ Module.finrank K V := by
  rw [finrank_isotropicExteriorModel, finrank_diagSubmodule]
end ProdNegDimensions
section ProdNegTransport
variable [FiniteDimensional K V] [Invertible (2 : K)]
noncomputable def prodNegSplitIsometry (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (Q.prod <| -Q).IsometryEquiv
      (QuadraticForm.dualProd K (diagSubmodule (K := K) (V := V))) :=
  (QuadraticForm.toDualProdEquiv (K := K) (V := V) Q hQ).trans
    (QuadraticForm.dualProdIsometry (R := K) (diagLinearEquiv (K := K) (V := V)))
noncomputable def prodNegPresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    HyperbolicPresentation (((Q.prod <| -Q) : QuadraticForm K (V × V))) where
  W := diagSubmodule (K := K) (V := V)
  iso := prodNegSplitIsometry (K := K) (V := V) Q hQ
noncomputable def prodNegCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    CliffordAlgebra (Q.prod <| -Q) →ₐ[K] Module.End K (prodNegSpinorModule (K := K) (V := V)) :=
  HyperbolicPresentation.cliffordAction
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (prodNegPresentation (K := K) (V := V) Q hQ)
noncomputable def prodNegCliffordEquivEnd [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    CliffordAlgebra (Q.prod <| -Q) ≃ₐ[K]
      Module.End K (prodNegSpinorModule (K := K) (V := V)) :=
  HyperbolicPresentation.cliffordEquivEnd
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (prodNegPresentation (K := K) (V := V) Q hQ)
noncomputable def prodNegCliffordEquivMatrix [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    CliffordAlgebra (Q.prod <| -Q) ≃ₐ[K]
      Matrix (Fin (2 ^ Module.finrank K V)) (Fin (2 ^ Module.finrank K V)) K :=
  HyperbolicPresentation.cliffordEquivMatrixOfFinrankEq
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (P := prodNegPresentation (K := K) (V := V) Q hQ)
    (finrank_prodNegSpinorModule (K := K) (V := V))
noncomputable abbrev prodNegCliffordModule (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    Module (CliffordAlgebra (Q.prod <| -Q)) (prodNegSpinorModule (K := K) (V := V)) :=
  HyperbolicPresentation.cliffordModule
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (prodNegPresentation (K := K) (V := V) Q hQ)
@[simp]
theorem prodNegCliffordModule_smul (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (a : CliffordAlgebra (Q.prod <| -Q)) (x : prodNegSpinorModule (K := K) (V := V)) :
    letI := prodNegCliffordModule (K := K) (V := V) Q hQ
    a • x = prodNegCliffordAction (K := K) (V := V) Q hQ a x := rfl
noncomputable def prodNegSpinRepresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    spinGroup (Q.prod <| -Q) →*
      Module.End K (prodNegSpinorModule (K := K) (V := V)) :=
  HyperbolicPresentation.spinRepresentation
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (prodNegPresentation (K := K) (V := V) Q hQ)
noncomputable abbrev prodNegMulAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    MulAction (spinGroup (Q.prod <| -Q)) (prodNegSpinorModule (K := K) (V := V)) :=
  HyperbolicPresentation.spinMulAction
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (prodNegPresentation (K := K) (V := V) Q hQ)
@[simp]
theorem prodNegMulAction_smul (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (g : spinGroup (Q.prod <| -Q)) (x : prodNegSpinorModule (K := K) (V := V)) :
    letI := prodNegMulAction (K := K) (V := V) Q hQ
    g • x = prodNegSpinRepresentation (K := K) (V := V) Q hQ g x := rfl
noncomputable def evenProdNegSpinRepresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    spinGroup (Q.prod <| -Q) →*
      Module.End K (evenProdNegSpinorModule (K := K) (V := V)) :=
  HyperbolicPresentation.evenSpinRepresentation
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (prodNegPresentation (K := K) (V := V) Q hQ)
noncomputable def oddProdNegSpinRepresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    spinGroup (Q.prod <| -Q) →*
      Module.End K (oddProdNegSpinorModule (K := K) (V := V)) :=
  HyperbolicPresentation.oddSpinRepresentation
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (prodNegPresentation (K := K) (V := V) Q hQ)
noncomputable def evenProdNegCliffordEquivProdEnd [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    CliffordAlgebra.even (Q.prod <| -Q) ≃ₐ[K]
      Module.End K (evenProdNegSpinorModule (K := K) (V := V)) ×
        Module.End K (oddProdNegSpinorModule (K := K) (V := V)) :=
  HyperbolicPresentation.evenCliffordEquivProdEnd
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (prodNegPresentation (K := K) (V := V) Q hQ)
theorem finrank_evenProdNegSpinorModule (hV : 0 < Module.finrank K V) :
    Module.finrank K (evenProdNegSpinorModule (K := K) (V := V)) =
      2 ^ (Module.finrank K V - 1) := by
  have hdiag : 0 < Module.finrank K (diagSubmodule (K := K) (V := V)) := by
    simpa [finrank_diagSubmodule (K := K) (V := V)] using hV
  simpa [evenProdNegSpinorModule, finrank_diagSubmodule (K := K) (V := V)] using
    finrank_evenExterior (K := K) (diagSubmodule (K := K) (V := V)) hdiag
theorem finrank_oddProdNegSpinorModule (hV : 0 < Module.finrank K V) :
    Module.finrank K (oddProdNegSpinorModule (K := K) (V := V)) =
      2 ^ (Module.finrank K V - 1) := by
  have hdiag : 0 < Module.finrank K (diagSubmodule (K := K) (V := V)) := by
    simpa [finrank_diagSubmodule (K := K) (V := V)] using hV
  simpa [oddProdNegSpinorModule, finrank_diagSubmodule (K := K) (V := V)] using
    finrank_oddExterior (K := K) (diagSubmodule (K := K) (V := V)) hdiag
noncomputable def evenProdNegCliffordEquivProdMatrix [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hV : 0 < Module.finrank K V) :
    CliffordAlgebra.even (Q.prod <| -Q) ≃ₐ[K]
      Matrix (Fin (2 ^ (Module.finrank K V - 1)))
          (Fin (2 ^ (Module.finrank K V - 1))) K ×
        Matrix (Fin (2 ^ (Module.finrank K V - 1)))
          (Fin (2 ^ (Module.finrank K V - 1))) K := by
  let bDiag := Module.finBasis K (diagSubmodule (K := K) (V := V))
  letI : FiniteDimensional K (prodNegSpinorModule (K := K) (V := V)) :=
    bDiag.ExteriorAlgebra.finiteDimensional_of_finite
  let hEven := finrank_evenProdNegSpinorModule (K := K) (V := V) hV
  let hOdd := finrank_oddProdNegSpinorModule (K := K) (V := V) hV
  let bEven :
      Module.Basis (Fin (2 ^ (Module.finrank K V - 1))) K
        (evenProdNegSpinorModule (K := K) (V := V)) :=
    Module.finBasisOfFinrankEq K (evenProdNegSpinorModule (K := K) (V := V)) hEven
  let bOdd :
      Module.Basis (Fin (2 ^ (Module.finrank K V - 1))) K
        (oddProdNegSpinorModule (K := K) (V := V)) :=
    Module.finBasisOfFinrankEq K (oddProdNegSpinorModule (K := K) (V := V)) hOdd
  exact (evenProdNegCliffordEquivProdEnd (K := K) (V := V) Q hQ).trans
    (AlgEquiv.prodCongr (LinearMap.toMatrixAlgEquiv bEven) (LinearMap.toMatrixAlgEquiv bOdd))
end ProdNegTransport
end Spinor


