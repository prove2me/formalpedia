-- Prove2me | Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:06:04.697174+00:00
-- url     : https://prove2.me/theorems/a0e43fbc-9b52-5679-b825-ed0c2c5cf6a0
-- title:
--   Linear Independent Pull Chart
-- statement:
--   Definitions and structural lemmas for Linear Independent Pull Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LinearIndependentPullChart.lean

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
import Definitions.hex_a6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepBaseChange
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_CxPts_ev_add
import Theorems.hex_c3.hex_a7.Thm_GlobalTheory_CxPts_ev_algX
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CxPts_ev_mul
import Theorems.hex_8a.hex_ac.Thm_GlobalTheory_CxPts_ev_ofHom
import Theorems.hex_77.hex_ea.Thm_GlobalTheory_CxPts_ev_of_notMem
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_37.hex_77.Thm_GlobalTheory_CxPts_ofHom_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR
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
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_d4.hex_ae.Thm_GlobalTheory_Vanishing_H0_bijective_ofSec_top
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_e8.hex_cb.Thm_GlobalTheory_Vanishing_exists_affine
import Theorems.hex_c3.hex_15.Thm_GlobalTheory_Vanishing_isUnit_ger_iff
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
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
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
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
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply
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
attribute [local simp] GlobalTheory.Vanishing.ProdChart.mulEquiv_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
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
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HermTools
open NumberField
variable {K E : Type*} [Field K] [Field E] {X X' : Type*} [AddCommGroup X] [Module K X] [AddCommGroup X']
  [Module E X'] {j : K →+* E} (ι : X →ₛₗ[j] X')
def extSpace (V : Submodule K X) : Submodule E X' := Submodule.span E (ι '' V)
def extMap (V : Submodule K X) : V →ₛₗ[j] extSpace ι V :=
  (ι.domRestrict V).codRestrict _ fun x => Submodule.subset_span ⟨x, x.2, rfl⟩
@[simp] theorem coe_extMap (V : Submodule K X) (x : V) : (extMap ι V x : X') = ι x := rfl
variable [Module (𝓞 K) X] [IsScalarTower (𝓞 K) K X] [Module (𝓞 E) X'] [IsScalarTower (𝓞 E) E X']
def extLat (M : Submodule (𝓞 K) X) : Submodule (𝓞 E) X' := Submodule.span (𝓞 E) (ι '' M)
structure IsFull (M : Submodule (𝓞 K) X) : Prop where

  fg : M.FG

  span : Submodule.span K (M : Set X) = ⊤
variable {ι} {M : Submodule (𝓞 K) X}
end GlobalTheory.HermTools
namespace GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Points
open H0
open scoped ComplexOrder
variable {Y T : Scheme.{0}}
section Field
variable {k E : Type} [Field k] [Field E] {p : Y ⟶ Sp k} {B : LB Y} {O O' : Y.Opens}
instance H0.moduleInt : Module (𝓞 k) (H0 p B O) := Module.compHom _ (algebraMap (𝓞 k) k)
instance H0.isScalarTowerInt : IsScalarTower (𝓞 k) k (H0 p B O) := IsScalarTower.of_compHom _ _ _
variable [Algebra k E] {q : T ⟶ Sp E} {r : T ⟶ Y} (H : IsPullback r q p (spMap (algebraMap k E)))
  {B' : LB T} (hB : B.IsLB) (hB' : B'.IsLB) (a : ChartPull B' B r) {W : T.Opens}
end Field
section General
variable {k k' : Type} [CommRing k] [CommRing k'] {p : Y ⟶ Sp k} {q : T ⟶ Sp k'} {φ : k →+* k'} {r : T ⟶ Y}
  {P B N : LB Y} {B' : LB T} {O O' : Y.Opens} {W W' : T.Opens}
def polarMap (C : ProdChart P B N) (t : P.Sec) (ht : O ≤ nonzeroLocus t) : H0 p N ⊤ →ₗ[k] H0 p B O :=
  (C.mulEquiv (σ := H0.ofSec p O t) fun y hy i hi => by
    rw [germ_ofSec, isUnit_ger_iff]; exact ht hy).symm.toLinearMap ∘ₗ restr le_top
variable (p B) in

def polar (hP : P.IsLB) (hB : B.IsLB) (t : P.Sec) (ht : O ≤ nonzeroLocus t) : Submodule k (H0 p B O) :=
  LinearMap.range (polarMap (tensChart hP hB) t ht)
variable (σ : k →+* ℂ)
def cval : H0 p B O →ₛₗ[σ] (B.ι → CxPts p σ → ℂ) where
  toFun f i := ev p σ (O ⊓ B.U i) (f.loc i)
  map_add' f g := funext₂ fun i y => ev_add _ _ y
  map_smul' c f := funext₂ fun i y => by
    refine (ev_mul _ _ y).trans ?_
    by_cases h : y ∈ ptsIn p σ (O ⊓ B.U i)
    · exact congrArg (· * _) ((ev_res inf_le_left h _).trans (ev_algX (ptsIn_mono inf_le_left h) c))
    · simp only [Pi.smul_apply, ev_of_notMem h, mul_zero, smul_zero]
theorem cval_ofSec (s : B.Sec) : cval σ (H0.ofSec p ⊤ s) = secVal p σ s := funext₂ fun i y => by
  by_cases h : y ∈ ptsIn p σ (B.U i)
  · exact ev_res inf_le_right (mem_ptsIn_inf.2 ⟨mem_ptsIn_top, h⟩) _
  · exact (ev_of_notMem (fun e => h (mem_ptsIn_inf.1 e).2) _).trans (ev_of_notMem h _).symm
theorem cval_mem (f : H0 p B ⊤) : cval σ f ∈ fibSec p σ B := by
  obtain ⟨s, rfl⟩ := bijective_ofSec_top.2 f
  exact cval_ofSec σ s ▸ secVal_mem s
variable {σ}
def assocVal : ((tens (tens P B) N).ι → CxPts p σ → ℂ) →ₗ[ℂ] ((tens P (tens B N)).ι → CxPts p σ → ℂ) :=
  LinearMap.funLeft ℂ _ fun c => ((c.1, c.2.1), c.2.2)
end General
theorem sum_tmul_eq_zero {E Ω A ι : Type*} [Field E] [Field Ω] [IsAlgClosed Ω] [CommRing A] [Algebra E Ω]
    [Algebra E A] [Algebra.FormallyUnramified E A] [Algebra.FiniteType E A] [Fintype ι] (c : ι → Ω) (a : ι → A)
    (h : ∀ φ : A →ₐ[E] Ω, ∑ i, c i * φ (a i) = 0) : ∑ i, c i ⊗ₜ[E] a i = 0 := by
  have := Algebra.FormallyUnramified.isReduced_of_field Ω (Ω ⊗[E] A)
  have : IsJacobsonRing (Ω ⊗[E] A) := isJacobsonRing_of_finiteType (A := Ω)
  refine (IsJacobsonRing.out this (Ideal.isRadical_bot (R := Ω ⊗[E] A))).le (Ideal.mem_sInf.2 fun m hm => ?_)
  have := hm.2
  letI := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing Ω ((Ω ⊗[E] A) ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId Ω ((Ω ⊗[E] A) ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ψ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω m)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (e.symm.injective ((map_sum ψ _ _).trans ?_))
  rw [map_zero, ← h ((ψ.restrictScalars E).comp Algebra.TensorProduct.includeRight)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul]
  exact (congrArg ψ (by simp [smul_tmul'])).trans (ψ.toLinearMap.map_smul (c i) (1 ⊗ₜ a i))
section Points
variable {E : Type} [Field E] {S : Scheme.{0}} {q : S ⟶ Sp E} {B : LB S}
theorem finite_cxPts (hq : IsFinite q) (τ : E →+* ℂ) : Finite (CxPts q τ) := by
  have : IsAffine S := isAffine_of_isAffineHom q
  letI := (algX q ⊤).toAlgebra
  letI := τ.toAlgebra
  have : Module.Finite E Γ(S, ⊤) := by
    have := q.finite_appTop.comp (RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso (.of E)).symm.commRingCatIsoToRingEquiv.surjective)
    rwa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at this
  let e : CxPts q τ → (Γ(S, ⊤) →ₐ[E] ℂ) := fun z =>
    { evHom (mem_ptsIn_top (y := z)) with
      commutes' := fun a => (ev_eq _ _).symm.trans (ev_algX mem_ptsIn_top a) }
  exact Finite.of_injective e fun z z' hz => Subtype.ext
    (ext_of_valR (isAffineOpen_top _) mem_ptsIn_top mem_ptsIn_top fun f =>
      (ev_eq _ f).trans ((congrArg (fun q : _ →ₐ[E] ℂ => q f) hz).trans (ev_eq _ f).symm))
theorem linearIndependent_cval (hq : Etale q) (hB : B.IsLB) (τ : E →+* ℂ) {ι : Type*} [Fintype ι]
    {g : ι → H0 q B ⊤} (hg : LinearIndependent E g) :
    LinearIndependent ℂ fun i y => cval τ (g i) (pick hB y) y := by
  letI := τ.toAlgebra
  refine Fintype.linearIndependent_iff.2 fun u hu j => (Module.forall_dual_apply_eq_zero_iff E (u j)).1 fun l =>
    Fintype.linearIndependent_iff.1 hg (fun i => l (u i)) (ext_germ fun y hy => ?_) j
  obtain ⟨c, hc⟩ := exists_chart hB y
  obtain ⟨⟨V, hV⟩, hyV, hle⟩ := exists_affine (memInf hy hc)
  letI := (algX q V).toAlgebra
  have : Algebra.Etale E Γ(S, V) := RingHom.Etale.respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of E)).symm.commRingCatIsoToRingEquiv
    (HasRingHomProperty.appLE @Etale q hq ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top)
  have e := sum_tmul_eq_zero (E := E) u (fun i => resG S hle ((g i).loc c)) fun φ => by
    let z := ofHom hV φ.toRingHom φ.commutes
    have hz : z ∈ ptsIn q τ V := ofHom_mem _ _ _
    have e := congrArg (gv q τ B c (pick hB z) z * ·) (congrFun hu z)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.mul_sum] at e
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
    rw [mul_left_comm, ← (cval_mem τ (g i)).1 c _ z (ptsIn_mono (hle.trans inf_le_right) hz) (mem_pick hB z)]
    exact congrArg _ ((ev_ofHom hV φ.toRingHom φ.commutes _).symm.trans (ev_res hle hz _))
  have e₂ := congrArg (fun x => ger y hyV (TensorProduct.lid E _ (l.rTensor _ x))) e
  refine ⟨c, hc, ?_⟩
  simp only [map_sum, LinearMap.rTensor_tmul, lid_tmul, Algebra.smul_def, map_mul, map_zero, ger_resG] at e₂
  simp only [map_sum, germ_smul, map_zero]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e₂
  exact congrArg (· * _) (ger_algX y hyV _).symm
variable (hf : IsFinite q) (he : Etale q) (φ : ∀ τ, Weight q τ B)
open Classical in

def pointHerm : HermFam E (H0 q B ⊤) :=
  letI : ∀ τ, Fintype (CxPts q τ) := fun τ => @Fintype.ofFinite _ (finite_cxPts hf τ)
  ofCoords (P := CxPts q)
    (fun τ => (LinearMap.pi fun y => LinearMap.proj y ∘ₗ LinearMap.proj (pick (φ τ).isLB y)).comp (cval τ))
    (fun τ => Matrix.diagonal fun y => (Real.exp (-(φ τ).φ (pick (φ τ).isLB y) y) : ℝ))
    (fun _ => Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.2 (Real.exp_pos _))
    fun τ _ _ => linearIndependent_cval he (φ τ).isLB τ
end Points
end GlobalTheory.Vanishing


