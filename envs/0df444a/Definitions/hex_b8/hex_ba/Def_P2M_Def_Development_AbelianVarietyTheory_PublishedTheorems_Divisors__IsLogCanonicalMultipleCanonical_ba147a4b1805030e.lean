-- Prove2me | Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:16:01.311485+00:00
-- url     : https://prove2.me/theorems/b8ba7ec8-58e7-56ec-a4a0-22e4385f96b1
-- title:
--   Is Log Canonical Multiple Canonical
-- statement:
--   Definitions and structural lemmas for Is Log Canonical Multiple Canonical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsLogCanonicalMultipleCanonical.lean

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_64.hex_d7.Thm_GlobalTheory_Cartier_isFreeGen_formOf
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_HermLB_IsArithHeight_unique
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_HermLB_IsSelfInter_unique
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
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
import Theorems.hex_df.hex_46.Thm_GlobalTheory_Segre_IsWideProduct_affine
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_TopForm_IsFreeGen_formMap
import Theorems.hex_97.hex_31.Thm_GlobalTheory_TopForm_IsFreeGen_of_isBaseChange
import Theorems.hex_77.hex_f5.Thm_GlobalTheory_TopForm_IsFreeGen_smul_iff
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_TopForm_exists_isFreeGen
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_TopForm_formMap_formMap
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_TopForm_isBaseChange_exteriorPower
import Theorems.hex_c5.hex_88.Thm_GlobalTheory_TopForm_isFreeGen_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_2f.hex_f4.Thm_GlobalTheory_exists_basis_kaehler_uniformiser
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_72.hex_6d.Thm_GlobalTheory_le_ordTop_vw_iff
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_de.hex_bd.Thm_GlobalTheory_ordTop_vw_of_ne_zero
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_d8.hex_4b.Thm_GlobalTheory_topologicalKrullDim_preimage_genericPoint_eq
import Theorems.hex_e3.hex_99.Thm_GlobalTheory_trdeg_eq_of_basis_kaehler
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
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
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh
namespace GlobalTheory.Discrepancy
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
structure DivOver (p : X ⟶ Sp k) where

  ring : ValuationSubring X.functionField

  const_mem : ∀ a, Cartier.constFn p a ∈ ring

  dvr : IsDiscreteValuationRing ring

  essFiniteType : ((Cartier.constFn p).codRestrict ring const_mem).EssFiniteType
attribute [instance] DivOver.dvr
namespace DivOver
variable {p : X ⟶ Sp k} (E : DivOver p) {n : ℕ}
def const : k →+* E.ring := (Cartier.constFn p).codRestrict E.ring E.const_mem
def ord (f : X.functionFieldˣ) : ℤ := WithZero.log (Ring.ordFrac E.ring (f : X.functionField))
def Through (x : X) : Prop := ∀ f, RegAt x f → f ∈ E.ring
def IsAt (z : X) : Prop := ∀ f, f ∈ E.ring ↔ RegAt z f
def toRat (n : ℕ) : Forms E.const n →ₛₗ[E.ring.subtype] RatForms p n :=
  TopForm.formMap n E.ring.subtype rfl
def IsFormOrd (η : RatForms p n) (a : ℤ) : Prop :=
  ∃ ω : Forms E.const n, IsFreeGen E.ring ω ∧
    ∃ f : X.functionFieldˣ, η = (f : X.functionField) • E.toRat n ω ∧ E.ord f = a
open Classical in

def formOrd (η : RatForms p n) : ℤ := if h : ∃ a, E.IsFormOrd η a then h.choose else 0
theorem ord_mul (f g : X.functionFieldˣ) : E.ord (f * g) = E.ord f + E.ord g := by
  rw [ord, ord, ord, Units.val_mul, map_mul,
    WithZero.log_mul ((map_ne_zero _).2 f.ne_zero) ((map_ne_zero _).2 g.ne_zero)]
@[simp] theorem ord_one : E.ord 1 = 0 := by simp [ord]
theorem ord_nonneg_iff (f : X.functionFieldˣ) :
    0 ≤ E.ord f ↔ (f : X.functionField) ∈ E.ring := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible E.ring
  have h := le_ordTop_vw_iff (F := X.functionField) ht 0 f
  rw [ordTop_vw_of_ne_zero _ f.ne_zero, WithTop.coe_le_coe] at h
  refine h.trans ⟨?_, fun hf => ⟨⟨_, hf⟩, by simp⟩⟩
  rintro ⟨a, ha⟩
  rw [ha, zpow_zero, one_mul]
  exact a.2
theorem ord_eq_zero {f : X.functionFieldˣ} {u : E.ring} (hu : IsUnit u)
    (e : (u : X.functionField) = f) : E.ord f = 0 := by
  rw [ord, ← e]
  exact (congrArg WithZero.log (Ring.ordFrac_of_isUnit hu)).trans WithZero.log_one
variable {E}
theorem IsFormOrd.unique {η : RatForms p n} (hη : η ≠ 0) {a b : ℤ} (h : E.IsFormOrd η a)
    (h' : E.IsFormOrd η b) : a = b := by
  obtain ⟨ω, hω, f, rfl, rfl⟩ := h
  obtain ⟨ω', hω', g, e, rfl⟩ := h'
  obtain ⟨u, rfl⟩ := hω.2 ω'
  have hu := hω.smul_iff.1 hω'
  have h0 : E.toRat n ω ≠ 0 := fun h => hη (by rw [h, smul_zero])
  rw [map_smulₛₗ, smul_smul] at e
  have e' := smul_left_injective _ h0 e
  have hu0 : (u : X.functionField) ≠ 0 := (hu.map E.ring.subtype).ne_zero
  obtain rfl : f = g * Units.mk0 _ hu0 := Units.ext e'
  rw [ord_mul, E.ord_eq_zero (f := Units.mk0 _ hu0) hu rfl, add_zero]
theorem IsFormOrd.formOrd_eq {η : RatForms p n} (hη : η ≠ 0) {a : ℤ} (h : E.IsFormOrd η a) :
    E.formOrd η = a := by
  have h' : ∃ a, E.IsFormOrd η a := ⟨a, h⟩
  rw [formOrd, dif_pos h']
  exact h'.choose_spec.unique hη h
variable (E)
theorem isFreeGen_toRat {ω : Forms E.const n} (hω : IsFreeGen E.ring ω) :
    IsFreeGen X.functionField (E.toRat n ω) := by
  letI := E.const.toAlgebra
  letI := (Cartier.constFn p).toAlgebra
  haveI : IsScalarTower k E.ring X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.FormallyEtale E.ring X.functionField :=
    .of_isLocalization (nonZeroDivisors E.ring)
  exact hω.of_isBaseChange (isBaseChange_exteriorPower
    (KaehlerDifferential.isBaseChange_of_formallyEtale k E.ring X.functionField) n)
theorem exists_isFreeGen [PerfectField k] [LocallyOfFiniteType p]
    (hn : topologicalKrullDim X = n) : ∃ ω : Forms E.const n, IsFreeGen E.ring ω := by
  letI := E.const.toAlgebra
  letI := (Cartier.constFn p).toAlgebra
  haveI : IsScalarTower k E.ring X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.EssFiniteType k E.ring := E.essFiniteType
  haveI := formallySmooth_of_isRegularLocalRing_of_perfectField k E.ring
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible E.ring
  obtain ⟨m, z, b, -, hb⟩ := exists_basis_kaehler_uniformiser k ht
  have h1 := trdeg_eq_of_basis_kaehler k X.functionField b
  have e : (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p)).hom = Cartier.constFn p := by
    letI := algebraΓOfHom p
    have e₁ : strHom k X = p := strHom_eq fun _ => rfl
    have e₂ : X.fromSpecStalk (genericPoint X) ≫ p =
        Spec.map (CommRingCat.ofHom (Cartier.constFn p)) := by
      conv_lhs => rw [← e₁, strHom, ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
      congr 1
      ext a
      simp [Cartier.constFn, fnOf, algX, Scheme.Hom.appLE]
      rfl
    rw [e₂, Spec.preimage_map]
    rfl
  have h2 := topologicalKrullDim_preimage_genericPoint_eq p (d := m + 1) (by rw [e]; exact h1)
  have h3 : (p ⁻¹' {genericPoint (Spec (.of k))} : Set X) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim (α := PrimeSpectrum k) _ _
  rw [h3, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hn] at h2
  obtain rfl : n = m + 1 := by exact_mod_cast h2
  exact ⟨_, isFreeGen_dForm z b hb⟩
theorem isFormOrd_formOrd [PerfectField k] [LocallyOfFiniteType p]
    (hn : topologicalKrullDim X = n) {η : RatForms p n} (hη : η ≠ 0) :
    E.IsFormOrd η (E.formOrd η) := by
  obtain ⟨ω, hω⟩ := E.exists_isFreeGen hn
  obtain ⟨f, rfl⟩ := (E.isFreeGen_toRat hω).2 η
  have hf : f ≠ 0 := fun h => hη (by rw [h]; exact zero_smul _ _)
  have h : E.IsFormOrd (f • E.toRat n ω) _ := ⟨ω, hω, Units.mk0 f hf, rfl, rfl⟩
  exact (h.formOrd_eq hη).symm ▸ h
end DivOver
namespace DivOver
variable {p : X ⟶ Sp k} {E : DivOver p} {n : ℕ} {x z : X}
def IsAt.equiv (h : E.IsAt z) : X.presheaf.stalk z ≃+* E.ring :=
  RingEquiv.ofBijective
    ((algebraMap (X.presheaf.stalk z) X.functionField).codRestrict E.ring
      fun a => (h _).2 ⟨a, rfl⟩)
    ⟨fun _ _ e => IsFractionRing.injective _ X.functionField (congrArg Subtype.val e),
      fun f => have ⟨a, ha⟩ := (h f).1 f.2; ⟨a, Subtype.ext ha⟩⟩
end DivOver
section Pairs
omit [IsIntegral X] in

structure IsEffQDiv (Δ : X → ℚ) : Prop where

  finite : (Function.support Δ).Finite

  coheight : ∀ z, Δ z ≠ 0 → Order.coheight z = 1

  nonneg : ∀ z, 0 ≤ Δ z
def qWeil [IsLocallyNoetherian X] (D : CartierDiv X) (m : ℕ) : X → ℚ := fun z => D.mult z / m
variable (p : X ⟶ Sp k) {n : ℕ}
def IsLogEqn (Δ : X → ℚ) (η : RatForms p n) (x : X) (m : ℕ) (g : X.functionFieldˣ) : Prop :=
  ∀ z, z ⤳ x → ∀ E : DivOver p, E.IsAt z → (m : ℚ) * (E.formOrd η + Δ z) = E.ord g
variable {p} in

def discrep (E : DivOver p) (η : RatForms p n) (m : ℕ) (g : X.functionFieldˣ) : ℚ :=
  E.formOrd η - E.ord g / m
variable (n) in

def KltAt (Δ : X → ℚ) (x : X) : Prop :=
  ∃ (η : RatForms p n) (m : ℕ) (g : X.functionFieldˣ), η ≠ 0 ∧ 0 < m ∧ IsLogEqn p Δ η x m g ∧
    ∀ E : DivOver p, E.Through x → -1 < discrep E η m g
variable (n) in

def LcAt (Δ : X → ℚ) (x : X) : Prop :=
  ∃ (η : RatForms p n) (m : ℕ) (g : X.functionFieldˣ), η ≠ 0 ∧ 0 < m ∧ IsLogEqn p Δ η x m g ∧
    ∀ E : DivOver p, E.Through x → -1 ≤ discrep E η m g
variable (n) in

def IsLogCanonicalMultiple (Δ : X → ℚ) (m : ℕ) (G : CartierDiv X) : Prop :=
  ∃ η : RatForms p n, η ≠ 0 ∧ ∀ x g, G.IsEqn x g → IsLogEqn p Δ η x m g
variable {p} {Δ : X → ℚ} {η η' : RatForms p n} {x z : X} {m m' : ℕ} {g g' : X.functionFieldˣ}
  {E : DivOver p}
variable [PerfectField k] [LocallyOfFiniteType p]
theorem DivOver.formOrd_formOf_nonneg (hn : topologicalKrullDim X = n) {U : X.Opens} (hx : x ∈ U)
    (hE : E.Through x) (ω : FormsOn p n U) (h0 : formOf U (gen_mem hx) ω ≠ 0) :
    0 ≤ E.formOrd (formOf U (gen_mem hx) ω) := by
  obtain ⟨ω', hω', f, e, h⟩ := E.isFormOrd_formOrd hn h0
  let ρ : Γ(X, U) →+* E.ring :=
    (fnOf U (gen_mem hx)).codRestrict E.ring fun a => hE _ (regAt_fnOf hx _ a)
  have hρ : ρ.comp (algX p U) = E.const :=
    RingHom.ext fun a => Subtype.ext (RingHom.congr_fun (fnOf_comp_algX p U _) a)
  have e₁ : E.toRat n (TopForm.formMap n ρ hρ ω) = formOf U (gen_mem hx) ω :=
    formMap_formMap _ _ _ rfl _ _ _ ω
  obtain ⟨a, ha⟩ := hω'.2 (TopForm.formMap n ρ hρ ω)
  rw [← ha, map_smulₛₗ, e] at e₁
  rw [← h, E.ord_nonneg_iff, ← (E.isFreeGen_toRat hω').1 e₁]
  exact a.2
omit [PerfectField k] [LocallyOfFiniteType p] in

theorem DivOver.formOrd_formOf_eq_zero {U : X.Opens} (hz : z ∈ U) (hE : E.IsAt z)
    {ω : FormsOn p n U} (hω : IsFrame ω) : E.formOrd (formOf U (gen_mem hz) ω) = 0 := by
  have h0 : formOf U (gen_mem hz) ω ≠ 0 := fun h =>
    one_ne_zero ((isFreeGen_formOf (gen_mem hz) hω).1 (a₁ := 1) (a₂ := 0) (by simp [h]))
  let ρ : Γ(X, U) →+* E.ring := hE.equiv.toRingHom.comp (X.presheaf.germ U z hz).hom
  have hρ' : E.ring.subtype.comp ρ = fnOf U (gen_mem hz) :=
    RingHom.ext fun a => algebraMap_germ hz a
  have hρ : ρ.comp (algX p U) = E.const := RingHom.ext fun a => Subtype.ext
    ((RingHom.congr_fun hρ' _).trans (RingHom.congr_fun (fnOf_comp_algX p U _) a))
  have e₁ : E.toRat n (TopForm.formMap n ρ hρ ω) = formOf U (gen_mem hz) ω :=
    formMap_formMap _ _ _ hρ' _ _ _ ω
  refine DivOver.IsFormOrd.formOrd_eq h0 ⟨TopForm.formMap n ρ hρ ω, ?_, 1, by simp [e₁], E.ord_one⟩
  letI := (algX p U).toAlgebra
  letI := E.const.toAlgebra
  letI := ρ.toAlgebra
  letI := X.presheaf.algebra_section_stalk (⟨z, hz⟩ : U)
  haveI : IsScalarTower k Γ(X, U) E.ring := IsScalarTower.of_algebraMap_eq' hρ.symm
  haveI := hω.affine.isLocalization_stalk ⟨z, hz⟩
  haveI : IsLocalization (hω.affine.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl E.ring :=
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofRingEquiv (f := hE.equiv) fun _ => rfl :
        X.presheaf.stalk z ≃ₐ[Γ(X, U)] E.ring)
  haveI : Algebra.FormallyEtale Γ(X, U) E.ring :=
    .of_isLocalization (hω.affine.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
  exact hω.gen.of_isBaseChange (isBaseChange_exteriorPower
    (KaehlerDifferential.isBaseChange_of_formallyEtale k Γ(X, U) E.ring) n)
omit [LocallyOfFiniteType p] in

theorem kltAt_zero_of_smooth [SmoothOfRelativeDimension n p] (hn : topologicalKrullDim X = n)
    (x : X) : KltAt p n 0 x := by
  haveI := SmoothOfRelativeDimension.smooth n p
  obtain ⟨U, ω, hx, hω⟩ := exists_isFrame p n x
  have h0 : formOf U (gen_mem hx) ω ≠ 0 := fun h =>
    one_ne_zero ((isFreeGen_formOf (gen_mem hx) hω).1 (a₁ := 1) (a₂ := 0) (by simp [h]))
  refine ⟨_, 1, 1, h0, one_pos, fun z hz E hE => ?_, fun E hE => ?_⟩
  · simp [DivOver.formOrd_formOf_eq_zero (hz.mem_open U.isOpen hx) hE hω]
  · have := DivOver.formOrd_formOf_nonneg hn hx hE ω h0
    have : (0 : ℚ) ≤ E.formOrd (formOf U (gen_mem hx) ω) := by exact_mod_cast this
    simp only [discrep, E.ord_one]
    norm_num
    linarith
end Pairs
section Checks
variable {p : X ⟶ Sp k} {n : ℕ} [IsLocallyNoetherian X]
example (d : ℕ) (x : (ProjVar.proj ℂ d).X) :
    KltAt (ProjVar.proj ℂ d).str (ProjVar.proj ℂ d).dim 0 x :=
  kltAt_zero_of_smooth (ProjVar.Var.topologicalKrullDim_eq _) x
end Checks
end GlobalTheory.Discrepancy
namespace GlobalTheory.Published
open GlobalTheory.Discrepancy
def NadelVanishingPair : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X]
    (p : X ⟶ Sp ℂ) (n : ℕ), IsProjOver p → topologicalKrullDim X = n →
    letI := algebraΓOfHom p
    ∀ (N : LB X) (Δ : X → ℚ) (m : ℕ) (G : CartierDiv X) (r : ℕ) (M₀ : LB X),
      N.IsLB → IsEffQDiv Δ → 0 < m → IsLogCanonicalMultiple p n Δ m G →
      0 < r → IsNef ℂ M₀ → IsBig ℂ M₀ →
      (∀ C : Closeds X, IsCompleteCurve ℂ C → (interNumRed ℂ C ![N] : ℚ) =
        interNumRed ℂ C ![toLB G] / m + interNumRed ℂ C ![M₀] / r) →
      ∃ J : X.IdealSheafData, (∀ x : X, x ∈ J.support ↔ ¬ KltAt p n Δ x) ∧
        ∀ i, 0 < i → Subsingleton (coh (twist (idealModule J) N) i)
def IsolatedNonKltDivisor : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X]
    (p : X ⟶ Sp ℂ) (n : ℕ), IsProjOver p → topologicalKrullDim X = n → 1 ≤ n →
    letI := algebraΓOfHom p
    ∀ (Δ : X → ℚ) (r : ℕ) (N₀ : LB X) (x : X) (c : ℕ → ℝ),
      IsEffQDiv Δ → (∀ y, KltAt p n Δ y) → 0 < r → IsNef ℂ N₀ → IsBig ℂ N₀ →
      IsClosed ({x} : Set X) → (∀ e ∈ Finset.Icc 1 n, 0 < c e) →
      (∀ (Z : Closeds X) (e : ℕ), IsIrreducible (Z : Set X) → x ∈ Z → 1 ≤ e →
        topologicalKrullDim (Z : Set X) = e →
        c e ^ e < (interNumRed ℂ Z fun _ : Fin e => N₀ : ℝ) / (r : ℝ) ^ e) →
      ∑ e ∈ Finset.Icc 1 n, (e : ℝ) / c e ≤ 1 →
      ∃ (m : ℕ) (D₀ : CartierDiv X) (U : X.Opens), 0 < m ∧ D₀.Eff ∧
        (∀ C : Closeds X, IsCompleteCurve ℂ C →
          (interNumRed ℂ C ![toLB D₀] : ℚ) / m = interNumRed ℂ C ![N₀] / r) ∧
        x ∈ U ∧ (∀ y ∈ U, LcAt p n (Δ + qWeil D₀ m) y) ∧
        (∀ y ∈ U, y ≠ x → KltAt p n (Δ + qWeil D₀ m) y) ∧ ¬ KltAt p n (Δ + qWeil D₀ m) x
def NadelVanishingAndNonKltDivisor : Prop := NadelVanishingPair ∧ IsolatedNonKltDivisor
end GlobalTheory.Published


