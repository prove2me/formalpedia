-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd.exists_finFree_away_of_finitePresentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:33:18.281489+00:00
-- url     : https://prove2.me/submissions/596f9b85-7900-4270-a1c7-365dd5a6e571

import Mathlib
import Definitions.hex_a9.hex_d1.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__RegularHypothesesAndConclusion_0659ccbe52365dd5
import Definitions.hex_0c.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HasAffineChartId
import Definitions.hex_70.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFreeHom
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_86.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFlatLocallyFreeAffine
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.FreeQuot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
open GlobalTheory.FiniteAmple
namespace GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hf : φ.Finite) (hfl : φ.Flat) (hfp : φ.FinitePresentation) (p : PrimeSpectrum A) :
    ∃ r ∉ p.asIdeal, ∀ {A' B' : Type} [CommRing A'] [CommRing B'] {α : A →+* A'} {β : B →+* B'}
      {φ' : A' →+* B'},
      IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom α) (CommRingCat.ofHom β)
        (CommRingCat.ofHom φ') →
      IsUnit (α r) → FinFree φ' := by
  letI : Algebra A B := φ.toAlgebra
  haveI : Module.Finite A B := hf
  haveI : Module.Flat A B := hfl
  haveI : Algebra.FinitePresentation A B := hfp
  haveI : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  haveI : Module.Finite (Localization.AtPrime p.asIdeal)
      (TensorProduct A (Localization.AtPrime p.asIdeal) B) :=
    Module.Finite.base_change A (Localization.AtPrime p.asIdeal) B
  haveI : Module.Free (Localization.AtPrime p.asIdeal)
      (TensorProduct A (Localization.AtPrime p.asIdeal) B) :=
    Module.free_of_flat_of_isLocalRing
  haveI : IsLocalizedModule p.asIdeal.primeCompl
      (TensorProduct.mk A (Localization.AtPrime p.asIdeal) B 1) :=
    (isLocalizedModule_iff_isBaseChange p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      _).mpr (TensorProduct.isBaseChange A B (Localization.AtPrime p.asIdeal))
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (TensorProduct.mk A (Localization.AtPrime p.asIdeal) B 1)
    (Localization.AtPrime p.asIdeal)
  refine ⟨r, hr, ?_⟩
  intro A' B' _ _ α β φ' h hu
  have hbc : IsBaseChange (Localization.Away r)
      (LocalizedModule.mkLinearMap (Submonoid.powers r) B) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers r) (Localization.Away r) _).mp
      inferInstance
  haveI : Module.Free (Localization.Away r) (TensorProduct A (Localization.Away r) B) :=
    Module.Free.of_equiv hbc.equiv.symm
  letI : Algebra A A' := α.toAlgebra
  letI : Algebra B B' := β.toAlgebra
  letI : Algebra A' B' := φ'.toAlgebra
  letI : Algebra A B' := (φ'.comp α).toAlgebra
  haveI : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq' rfl
  have hw : β.comp φ = φ'.comp α := by
    have := congrArg CommRingCat.Hom.hom h.w
    simpa using this
  haveI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq' hw.symm
  haveI hpo : Algebra.IsPushout A A' B B' := CommRingCat.isPushout_iff_isPushout.mp h.flip
  let e2 : TensorProduct A A' B ≃ₗ[A'] B' := hpo.out.equiv
  letI : Algebra (Localization.Away r) A' := (IsLocalization.Away.lift r hu).toAlgebra
  haveI : IsScalarTower A (Localization.Away r) A' :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.Away.lift_eq r hu a).symm)
  let e1 : TensorProduct (Localization.Away r) A' (TensorProduct A (Localization.Away r) B)
      ≃ₗ[A'] TensorProduct A A' B :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.Away r) A' A' B
  haveI : Module.Free A'
      (TensorProduct (Localization.Away r) A' (TensorProduct A (Localization.Away r) B)) :=
    Module.Free.of_basis (Algebra.TensorProduct.basis A'
      (Module.Free.chooseBasis (Localization.Away r) (TensorProduct A (Localization.Away r) B)))
  haveI : Module.Finite A' (TensorProduct A A' B) := Module.Finite.base_change A A' B
  refine (show φ'.Finite ∧ Module.Free A' B' from ⟨?_, ?_⟩)
  · exact Module.Finite.equiv e2
  · exact Module.Free.of_equiv (e1.trans e2)
end GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
