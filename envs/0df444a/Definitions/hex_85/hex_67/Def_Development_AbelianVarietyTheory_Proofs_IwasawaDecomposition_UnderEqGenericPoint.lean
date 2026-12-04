-- Prove2me | Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T08:51:47.254476+00:00
-- url     : https://prove2.me/theorems/8567cd8e-891b-5fc8-a847-80c5cd807b38
-- title:
--   Under Eq Generic Point
-- statement:
--   Definitions and structural lemmas for Under Eq Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderEqGenericPoint.lean

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Theorems.hex_94.hex_99.Thm_GlobalTheory_AlgChart_chernDens_eq
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_be.hex_00.Thm_GlobalTheory_Cartier_CartierDiv_ext_of_isEqn
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_9b.hex_7e.Thm_GlobalTheory_Cartier_presents_divOfRatSec
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_b3.hex_8d.Thm_GlobalTheory_CxPts_mem_pow_iff
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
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
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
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
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_35.hex_3d.Thm_P2M_GlobalTheory_Weight_zpow___49dc4175e59e
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_01.hex_49.Thm_ReciprocityTheory_L2DbarEstimates_Y_cmpb_cHess_add_const
import Theorems.hex_6c.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_Y_cmpb_cHess_congr
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ChartGlue GlobalTheory.ArInt
namespace GlobalTheory.TwistTop
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k}
structure Refines (N L : HermLB p) (π : N.B.ι → L.B.ι) (s : (k →+* ℂ) → ℝ) : Prop where
  le : ∀ c, N.B.U c ≤ L.B.U (π c)
  g : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) c c', r z ∈ N.B.U c → r z ∈ N.B.U c' →
    gm r z (N.B.U c ⊓ N.B.U c') (N.B.g c c') = gm r z (L.B.U (π c) ⊓ L.B.U (π c')) (L.B.g (π c) (π c'))
  φ : ∀ σ c, ∀ y ∈ ptsIn p σ (N.B.U c), (N.φ σ).φ c y = (L.φ σ).φ (π c) y + s σ
structure Const (T : HermLB p) (s : (k →+* ℂ) → ℝ) : Prop where
  g : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) c c', r z ∈ T.B.U c → r z ∈ T.B.U c' →
    gm r z (T.B.U c ⊓ T.B.U c') (T.B.g c c') = 1
  φ : ∀ σ c, ∀ y ∈ ptsIn p σ (T.B.U c), (T.φ σ).φ c y = s σ
variable {N L T T' : HermLB p} {π : N.B.ι → L.B.ι} {s s' : (k →+* ℂ) → ℝ}
theorem gm_pow (L : HermLB p) (m : ℕ) {Z : Scheme.{0}} (r : Z ⟶ X) (z : Z) (c c' : (L.pow m).B.ι)
    (hc : r z ∈ (L.pow m).B.U c) (hc' : r z ∈ (L.pow m).B.U c') :
    gm r z ((L.pow m).B.U c ⊓ (L.pow m).B.U c') ((L.pow m).B.g c c') =
      gm r z _ (L.B.g (c PUnit.unit) (c' PUnit.unit)) ^ m :=
  (gm_linComb L.B (K := PUnit) (fun _ => 𝟙 X) (fun _ => (m : ℤ)) r z c c' hc hc').trans (by
    rw [Fintype.prod_unique, zpow_natCast, Category.comp_id])
theorem Refines.pow (h : Refines N L π 0) (m : ℕ) :
    Refines (N.pow m) (L.pow m) (fun c a => π (c a)) 0 where
  le c y hy := mem_iInter.2 fun a => h.le _ (mem_iInter.1 hy a)
  g Z r z c c' hc hc' := (gm_pow N m r z c c' hc hc').trans
    ((congrArg (· ^ m) (h.g Z r z _ _ (mem_iInter.1 hc PUnit.unit) (mem_iInter.1 hc' PUnit.unit))).trans
      (gm_pow L m r z (fun a => π (c a)) (fun a => π (c' a))
        (mem_iInter.2 fun a => h.le _ (mem_iInter.1 hc a))
        (mem_iInter.2 fun a => h.le _ (mem_iInter.1 hc' a))).symm)
  φ σ c y hy := ((N.φ σ).zpow_φ m c y).trans ((congrArg _ ((h.φ σ _ _ (mem_pow_iff.1 hy)).trans (add_zero _))).trans
      (((L.φ σ).zpow_φ m (fun a => π (c a)) y).symm.trans (add_zero _).symm))
theorem Refines.shift (h : Refines N L π fun σ => 2 * s σ) (hs : ∀ σ, s ((starRingEnd ℂ).comp σ) = s σ) :
    Refines N (L.shift s hs) π 0 :=
  ⟨h.le, h.g, fun σ c y hy => (h.φ σ c y hy).trans (add_zero _).symm⟩
theorem Refines.chernPart (h : Refines N L π s) (σ : k →+* ℂ) (D : ℕ) (ε : ℤˣ) :
    (N.φ σ).chernPart D ε = (L.φ σ).chernPart D ε := by
  refine iSup_congr fun c => congrArg (Measure.map _) (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem c.e.open_target.measurableSet] with v hv
  have hy := c.e.map_target hv
  have hi := mem_pick N.isLB (c.e.symm v)
  simp only [Function.comp_apply]
  rw [c.chernDens_eq (N.cInf σ) hy hi, c.chernDens_eq (L.cInf σ) hy (ptsIn_mono (h.le _) hi), AlgChart.hess,
    AlgChart.hess, ← ReciprocityTheory.L2DbarEstimates.Y.cmpb_cHess_add_const
      (fun w => ((L.φ σ).φ (π (pick N.isLB (c.e.symm v))) (c.e.symm w) : ℂ)) (s σ)]
  congr 5
  refine ReciprocityTheory.L2DbarEstimates.Y.cmpb_cHess_congr ?_
  filter_upwards [(isOpen_over c.e (isOpen_ptsIn _)).mem_nhds (mem_over c.e hy hi)] with w hw
  rw [h.φ σ _ _ hw.2, Complex.ofReal_add]
theorem Refines.chernInt (h : Refines N L π s) (σ : k →+* ℂ) (D : ℕ) (S : Set (CxPts p σ)) (f : CxPts p σ → ℝ) :
    (N.φ σ).chernInt D S f = (L.φ σ).chernInt D S f := by
  simp only [Weight.chernInt, h.chernPart]
section Rat
variable [IsIntegral X] {r : L.B.ι → X.functionFieldˣ}
theorem Refines.isRatSec (h : Refines N L π s) (hr : IsRatSec L.B r) : IsRatSec N.B fun c => r (π c) :=
  fun c c' hc => by
  have h' : genericPoint X ∈ L.B.U (π c) ⊓ L.B.U (π c') := ⟨h.le _ hc.1, h.le _ hc.2⟩
  have e := congrArg Units.val (h.g X (𝟙 X) _ c c' hc.1 hc.2)
  rw [gm_val _ _ _ hc, gm_val _ _ _ h'] at e
  exact (hr _ _ h').trans (congrArg (· * _) e.symm)
theorem Refines.div (h : Refines N L π s) (hr : IsRatSec L.B r) : N.div (h.isRatSec hr) = L.div hr :=
  CartierDiv.ext_of_isEqn fun z =>
    have ⟨i, hi⟩ := exists_chart N.isLB z
    ⟨r (π i), (presents_divOfRatSec _ (h.isRatSec hr)).isEqn i z hi,
      (presents_divOfRatSec _ hr).isEqn _ z (h.le _ hi)⟩
end Rat
theorem Refines.congr (h : Refines N L π s) (e : ∀ σ, s σ = s' σ) : Refines N L π s' := funext e ▸ h
theorem Const.congr (h : Const T s) (e : ∀ σ, s σ = s' σ) : Const T s' := funext e ▸ h
theorem Const.pow (h : Const T s) (m : ℕ) : Const (T.pow m) fun σ => m * s σ where
  g Z r z c c' hc hc' := (gm_pow T m r z c c' hc hc').trans (by
    rw [h.g Z r z _ _ (mem_iInter.1 hc PUnit.unit) (mem_iInter.1 hc' PUnit.unit), one_pow])
  φ σ c y hy := ((T.φ σ).zpow_φ m c y).trans (by rw [h.φ σ _ _ (mem_pow_iff.1 hy), Int.cast_natCast])
theorem Const.dual (h : Const T s) : Const T.dual (-s) where
  g Z r z c c' hc hc' := (map_inv _ _).trans (inv_eq_one.2 (h.g Z r z c c' hc hc'))
  φ σ c y hy := congrArg (- ·) (h.φ σ c y hy)
theorem Const.tens (h : Const T s) (h' : Const T' s') : Const (T.tens T') (s + s') where
  g Z r z c c' hc hc' := (gm_tens _ _ r z c c' hc hc').trans (by
    rw [h.g Z r z _ _ hc.1 hc'.1, h'.g Z r z _ _ hc.2 hc'.2, one_mul])
  φ σ c y hy := congrArg₂ (· + ·) (h.φ σ _ y (mem_ptsIn_inf.1 hy).1) (h'.φ σ _ y (mem_ptsIn_inf.1 hy).2)
theorem Const.zp (h : Const T s) (n : ℤ) : Const (zp T n) fun σ => n * s σ := by
  refine ((h.pow n.toNat).tens (h.pow (-n).toNat).dual).congr fun σ => ?_
  have e : ((n.toNat : ℤ) : ℝ) - (((-n).toNat : ℤ) : ℝ) = n := by exact_mod_cast n.toNat_sub_toNat_neg
  simp only [Int.cast_natCast] at e
  simp only [Pi.add_apply, Pi.neg_apply]
  linear_combination (s σ) * e
end GlobalTheory.TwistTop


