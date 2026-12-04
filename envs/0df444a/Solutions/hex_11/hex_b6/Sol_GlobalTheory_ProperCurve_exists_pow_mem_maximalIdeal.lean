-- Prove2me | solution 1 for GlobalTheory.ProperCurve.exists_pow_mem_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:32.132173+00:00
-- url     : https://prove2.me/submissions/3d2b2f37-c735-4a8d-b816-6c0cf5c2367a

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_47.hex_40.Thm_GlobalTheory_ProperCurve_exists_mul_pow_mem_adjoin
import Theorems.hex_00.hex_f4.Thm_GlobalTheory_ProperCurve_exists_dvd_pow
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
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
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
variable {k K : Type} [Field k] [Field K]
namespace GlobalTheory.ProperCurve
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R] [Algebra R K] [IsFractionRing R K] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) (ha0 : a ≠ 0) {t : K} (ht : t ≠ 0)
    (H : ∀ V : ValuationSubring K, (∀ r, algebraMap R K r ∈ V) → V.valuation (algebraMap R K a) < 1 →
      V.valuation t < 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ r ∈ IsLocalRing.maximalIdeal R, algebraMap R K r = t ^ n := by
  have H' : ∀ V : ValuationSubring K, (∀ r, algebraMap R K r ∈ V) → ∀ c : R, c ≠ 0 →
      V.valuation (algebraMap R K c) < 1 → V.valuation t < 1 := by
    intro V hV c hc h
    refine H V hV ?_
    obtain ⟨n, r, hr⟩ := exists_dvd_pow ha hc
    by_contra h'
    have h1 : V.valuation (algebraMap R K a) = 1 :=
      le_antisymm ((V.valuation_le_one_iff _).2 (hV a)) (not_lt.1 h')
    have h2 := congrArg (fun x => V.valuation (algebraMap R K x)) hr
    simp only [map_pow, map_mul, h1, one_pow] at h2
    exact absurd h2.symm (mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff _).2 (hV r))).ne
  have hint : IsIntegral R t := by
    by_contra hn
    have : IsIntegrallyClosedIn (integralClosure R K).toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure R K) K)
    obtain ⟨V, hV, htV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure R K).toSubring) (x := t) hn
    have hV' : ∀ r, algebraMap R K r ∈ V := fun r => hV (Subalgebra.algebraMap_mem _ r)
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) t
    have hq1 : V.valuation (algebraMap R K q) = 1 :=
      le_antisymm ((V.valuation_le_one_iff _).2 (hV' q)) (not_lt.1 fun h =>
        htV ((V.valuation_le_one_iff _).1 (H' V hV' q (nonZeroDivisors.ne_zero hq) h).le))
    refine htV ((V.valuation_le_one_iff _).1 ?_)
    rw [map_div₀, hq1, div_one]
    exact (V.valuation_le_one_iff _).2 (hV' p)
  obtain ⟨d, hd, hd'⟩ := FractionalIdeal.isFractional_adjoin_integral (S := nonZeroDivisors R) t hint
  let A := (Algebra.adjoin R {t⁻¹}).toSubring
  have hc : d * a ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hd) ha0
  let c : A := ⟨algebraMap R K (d * a), Subalgebra.algebraMap_mem _ _⟩
  have htop : Ideal.span {c} = ⊤ := by
    by_contra hne
    obtain ⟨V, hV, hI⟩ := Ideal.image_subset_nonunits_valuationSubring _ hne
    have h1 := H' V (fun r => hV (Subalgebra.algebraMap_mem _ r)) _ hc
      (V.mem_nonunits_iff.1 (hI ⟨c, Ideal.mem_span_singleton_self c, rfl⟩))
    have h2 : V.valuation t⁻¹ ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hV (Algebra.self_mem_adjoin_singleton R t⁻¹))
    have h3 := mul_lt_one_of_lt_of_le h1 h2
    rw [← map_mul, mul_inv_cancel₀ ht, map_one] at h3
    exact lt_irrefl _ h3
  obtain ⟨y, hy⟩ := (Ideal.span_singleton_eq_top.1 htop).exists_right_inv
  obtain ⟨N, hN⟩ := exists_mul_pow_mem_adjoin ht y.2
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨r, hr⟩ := hd' _ (hN n hn)
  refine ⟨a * r, Ideal.mul_mem_right _ _ ha, ?_⟩
  have hy' : algebraMap R K (d * a) * y = 1 := congrArg Subtype.val hy
  rw [map_mul, hr, Algebra.smul_def]
  rw [map_mul] at hy'
  linear_combination t ^ n * hy'
end GlobalTheory.ProperCurve
