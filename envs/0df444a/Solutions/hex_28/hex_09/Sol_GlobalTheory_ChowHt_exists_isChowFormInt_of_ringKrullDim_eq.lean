-- Prove2me | solution 1 for GlobalTheory.ChowHt.exists_isChowFormInt_of_ringKrullDim_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:06.249726+00:00
-- url     : https://prove2.me/submissions/ba94c10e-b919-4496-b8f1-28ce24970304

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_7b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormOfHomogeneousPrimeKrullDim
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_7b.hex_da.Thm_GlobalTheory_Chow_elimIdeal_ne_bot
import Theorems.hex_d6.hex_e5.Thm_GlobalTheory_Chow_exists_eq_C_mul_of_span_eq
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_Chow_exists_isWeightedHomogeneous_of_dvd
import Theorems.hex_57.hex_b3.Thm_GlobalTheory_Chow_forall_aeval_eq_zero_iff
import Theorems.hex_c8.hex_be.Thm_GlobalTheory_Chow_isPrime_elimIdeal
import Theorems.hex_fe.hex_06.Thm_GlobalTheory_Chow_isPrincipal_elimIdeal
import Theorems.hex_f2.hex_9f.Thm_GlobalTheory_Chow_map_rename_elimIdeal
import Theorems.hex_9b.hex_d4.Thm_GlobalTheory_Chow_weightedHomogeneousComponent_mem_elimIdeal
import Theorems.hex_d8.hex_03.Thm_GlobalTheory_CompHt_IsImageDeg_unique
import Theorems.hex_41.hex_f5.Thm_GlobalTheory_CompHt_IsLimSlope_unique
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_e0.hex_b5.Thm_GlobalTheory_ringKrullDim_quotient_le_zero_of_forall_X_mem
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60



set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt Filter
open scoped ENNReal
open GlobalTheory GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ChowHt
theorem _root_.solution (K : Type) [Field K] (N D : ℕ)
    (P : Ideal (MvPolynomial (Fin N) K)) (hP : P.IsPrime)
    (hh : ∀ g ∈ P, ∀ n : ℕ, homogeneousComponent n g ∈ P)
    (hdim : ringKrullDim (MvPolynomial (Fin N) K ⧸ P) = (D + 1 : ℕ)) :
    ∃ (δ : ℕ) (f : MvPolynomial (Fin (D + 1) × Fin N) K), IsChowFormInt P D δ f := by
  classical
  have hI : P.IsHomogeneous (homogeneousSubmodule (Fin N) K) := by
    intro n g hg
    have h1 : (DirectSum.decompose (homogeneousSubmodule (Fin N) K) g n : MvPolynomial (Fin N) K) =
        homogeneousComponent n g := MvPolynomial.decomposition.decompose'_apply g n
    rw [h1]
    exact hh g hg n
  have hX : ∃ j, X j ∉ P := by
    by_contra hc
    push Not at hc
    have h0 := GlobalTheory.ringKrullDim_quotient_le_zero_of_forall_X_mem hc
    rw [hdim] at h0
    have h1 : ((D + 1 : ℕ) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := by simpa using h0
    have h2 : D + 1 ≤ 0 := by exact_mod_cast h1
    omega
  have hdim' : ringKrullDim (MvPolynomial (Fin N) K ⧸ P) = (Fintype.card (Fin (D + 1)) : ℕ) := by
    rw [Fintype.card_fin]; exact hdim
  have hprime : (GlobalTheory.Chow.elimIdeal (Fin (D + 1)) P).IsPrime := GlobalTheory.Chow.isPrime_elimIdeal hX
  have hne : GlobalTheory.Chow.elimIdeal (Fin (D + 1)) P ≠ ⊥ := GlobalTheory.Chow.elimIdeal_ne_bot hI hX hdim'.le
  obtain ⟨f, hf⟩ := (GlobalTheory.Chow.isPrincipal_elimIdeal hdim').principal
  have hf' : GlobalTheory.Chow.elimIdeal (Fin (D + 1)) P = Ideal.span {f} := hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hne (by rw [hf', Ideal.span_singleton_eq_bot])
  have hfmem : f ∈ GlobalTheory.Chow.elimIdeal (Fin (D + 1)) P := hf' ▸ Ideal.subset_span rfl
  have hfp : Prime f := (Ideal.span_singleton_prime hf0).1 (hf' ▸ hprime)
  obtain ⟨a, ha⟩ := GlobalTheory.Chow.exists_isWeightedHomogeneous_of_dvd
    (GlobalTheory.Chow.blockWeight : Fin (D + 1) × Fin N → Fin (D + 1) → ℕ) (f := f) (fun a => by
      rw [← Ideal.mem_span_singleton, ← hf']
      exact GlobalTheory.Chow.weightedHomogeneousComponent_mem_elimIdeal hfmem a)
  have ha' : GlobalTheory.Chow.IsBlockHomogeneous f a := ha
  have hconst : ∀ i, a i = a 0 := by
    intro i
    have h1 := GlobalTheory.Chow.map_rename_elimIdeal (Equiv.swap i 0) P
    rw [hf', Ideal.map_span, Set.image_singleton] at h1
    obtain ⟨c, hc, hcf⟩ := GlobalTheory.Chow.exists_eq_C_mul_of_span_eq h1
    have h2 : GlobalTheory.Chow.IsBlockHomogeneous f (a ∘ (Equiv.swap i 0).symm) := by
      rw [hcf]
      exact IsWeightedHomogeneous.C_mul (ha'.rename (Equiv.swap i 0)) c
    have h3 := congrFun (GlobalTheory.Chow.IsBlockHomogeneous.unique hf0 ha' h2) i
    simpa using h3
  refine ⟨a 0, f, ?_, hfp.irreducible, fun u => ?_⟩
  · rw [isMultiHomogeneous_iff_block, ← (funext hconst : a = fun _ => a 0)]
    exact ha'
  · rw [← GlobalTheory.Chow.forall_aeval_eq_zero_iff hI u, hf']
    refine ⟨fun hu p hp => ?_, fun hu => hu f (Ideal.subset_span rfl)⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, hu, mul_zero]
end GlobalTheory.ChowHt
