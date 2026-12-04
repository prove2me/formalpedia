-- Prove2me | Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:20:36.852574+00:00
-- url     : https://prove2.me/theorems/481983af-d41b-567f-a0ce-4cdc03abfaff
-- title:
--   Vanishes To Pull Chart Iff Of Flat
-- statement:
--   Definitions and structural lemmas for Vanishes To Pull Chart Iff Of Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToPullChartIffOfFlat.lean

import Mathlib
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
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
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_da.hex_53.Thm_GlobalTheory_Vanishing_VanishesTo_pullChart
import Theorems.hex_e8.hex_cb.Thm_GlobalTheory_Vanishing_exists_affine
import Theorems.hex_b8.hex_e3.Thm_GlobalTheory_Vanishing_germ_pullChart
import Theorems.hex_90.hex_70.Thm_GlobalTheory_Vanishing_mem_ideal_iff_ger
import Theorems.hex_4f.hex_b0.Thm_GlobalTheory_Vanishing_stalkId_cutIdeal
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
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_map_monoVal
import Theorems.hex_97.hex_24.Thm_GlobalTheory_nonzeroLocus_chartSec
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
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_00.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pull
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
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
namespace GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.Adelic (cutIdeal)
open H0
variable {k k' : Type} [CommRing k] [CommRing k'] {Y Y' T : Scheme.{0}} {φ : Y' ⟶ Y}
section Ideal
variable {L : LB Y} {L' : LB Y'} {ι : Type}
theorem secGer_chartSec (l : ChartPull L' L φ) (s : ι → L.Sec) (j : L'.ι) (z : Y') (hj : z ∈ L'.U j)
    (i : ι) : secGer (fun i => chartSec l (s i)) j z hj i =
      (φ.stalkMap z).hom (secGer s (l.idx j) (φ z) (l.le j hj) i) :=
  ger_appLE φ (l.le j) z hj _
theorem stalkId_cutIdeal_chartSec (hL : L.IsLB) (hL' : L'.IsLB) (l : ChartPull L' L φ)
    (s : ι → L.Sec) (z : Y') : stalkId (cutIdeal hL' fun i => chartSec l (s i)) z =
      (stalkId (cutIdeal hL s) (φ z)).map (φ.stalkMap z).hom := by
  obtain ⟨j, hj⟩ := exists_chart hL' z
  rw [stalkId_cutIdeal hL' _ j z hj, stalkId_cutIdeal hL s _ _ (l.le j hj), Ideal.map_span,
    ← Set.range_comp]
  exact congrArg (fun f => Ideal.span (Set.range f)) (funext (secGer_chartSec l s j z hj))
theorem stalkId_cutIdeal_secPull (hL : L.IsLB) (s : ι → L.Sec) (z : Y') :
    stalkId (cutIdeal (LB.isLB_pull hL φ) fun i => secPull (s i) φ) z =
      (stalkId (cutIdeal hL s) (φ z)).map (φ.stalkMap z).hom :=
  stalkId_cutIdeal_chartSec hL _ (GlobalTheory.chartPullPull L φ) s z
variable {I : Y.IdealSheafData} {I' : Y'.IdealSheafData}
theorem le_ker_iff_stalk (t : T ⟶ Y) :
    I ≤ t.ker ↔ ∀ z, stalkId I (t z) ≤ RingHom.ker (t.stalkMap z).hom := by
  refine ⟨fun h z => ?_, fun h => Scheme.IdealSheafData.le_ofIdeals_iff.2 fun U a ha => ?_⟩
  · obtain ⟨W, hW, -⟩ := exists_affine (U := ⊤) (y := t z) trivial
    rw [ds_stalkId_eq_map I W _ hW, Ideal.map_le_iff_le_comap]
    intro a ha
    have h₀ : (t.app W.1).hom a = 0 := t.ideal_ker_le W (h W ha)
    exact (Scheme.Hom.germ_stalkMap_apply t _ z hW a).trans ((congrArg _ h₀).trans (map_zero _))
  · refine fun_ext_ger (U := t ⁻¹ᵁ U.1) fun z hz => ?_
    have := h z ((mem_ideal_iff_ger I U a).1 ha _ hz)
    exact (Scheme.Hom.germ_stalkMap_apply t _ z hz a).symm.trans (this.trans (map_zero _).symm)
variable (hI : ∀ z, stalkId I' z = (stalkId I (φ z)).map (φ.stalkMap z).hom)
include hI
theorem le_ker_iff_comp (t : T ⟶ Y') : I' ≤ t.ker ↔ I ≤ (t ≫ φ).ker := by
  rw [le_ker_iff_stalk, le_ker_iff_stalk]
  refine forall_congr' fun z => ?_
  rw [hI, Ideal.map_le_iff_le_comap, RingHom.comap_ker, Scheme.Hom.stalkMap_comp]
  rfl
theorem le_map_of_stalk : I ≤ I'.map φ := (le_ker_iff_comp hI _).1 I'.ker_subschemeι.ge
theorem eq_comap_of_stalk : I' = I.comap φ :=
  le_antisymm ((le_ker_iff_comp hI _).2 (by
      rw [Limits.pullback.condition]
      exact I.ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp _ _)))
    (Scheme.IdealSheafData.le_map_iff_comap_le.1 (le_map_of_stalk hI))
theorem isPullback_subscheme {ψ : I'.subscheme ⟶ I.subscheme}
    (hψ : ψ ≫ I.subschemeι = I'.subschemeι ≫ φ) : IsPullback I'.subschemeι ψ φ I.subschemeι :=
  isPullback_of_isClosedImmersion _ _ _ _ hψ.symm (by
    rw [I.ker_subschemeι, I'.ker_subschemeι, eq_comap_of_stalk hI])
theorem mem_support_iff_of_stalk (z : Y') : z ∈ I'.support ↔ φ z ∈ I.support := by
  rw [eq_comap_of_stalk hI, Scheme.IdealSheafData.support_comap]
  rfl
theorem SuppIn.preimage {O : Y.Opens} (hO : SuppIn O I) : SuppIn (φ ⁻¹ᵁ O) I' :=
  fun z hz => hO _ ((mem_support_iff_of_stalk hI z).1 hz)
end Ideal
section Order
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} {B : LB Y} {B' : LB Y'} {O : Y.Opens}
  {I : Y.IdealSheafData} {I' : Y'.IdealSheafData} {n : ℕ}
  (hI : ∀ z, stalkId I' z = (stalkId I (φ z)).map (φ.stalkMap z).hom)
end Order
section On
variable {S S' : Scheme.{0}} {u : S ⟶ Y} {u' : S' ⟶ Y'} {ψ : S' ⟶ S}
theorem stalkMap_square (hψ : ψ ≫ u = u' ≫ φ) (z : S') {U : Y.Opens} (h : u (ψ z) ∈ U)
    (h' : φ (u' z) ∈ U) (x : Γ(Y, U)) :
    (ψ.stalkMap z).hom ((u.stalkMap (ψ z)).hom (ger _ h x)) =
      (u'.stalkMap z).hom ((φ.stalkMap (u' z)).hom (ger _ h' x)) := by
  have key {r r' : S' ⟶ Y} (e : r = r') (h : r z ∈ U) (h' : r' z ∈ U) :
      (r.stalkMap z).hom (ger _ h x) = (r'.stalkMap z).hom (ger _ h' x) := by
    subst e
    rfl
  have := key hψ h h'
  rwa [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at this
theorem pt_square (hψ : ψ ≫ u = u' ≫ φ) (z : S') : u (ψ z) = φ (u' z) :=
  congrArg (fun r : S' ⟶ Y => r z) hψ
theorem exists_stalkHom (hψ : ψ ≫ u = u' ≫ φ) (z : S') :
    ∃ θ : Y.presheaf.stalk (u (ψ z)) →+* Y'.presheaf.stalk (u' z),
      (∀ (U : Y.Opens) h h' (x : Γ(Y, U)),
        θ (ger _ h x) = (φ.stalkMap (u' z)).hom (ger _ h' x)) ∧
      ∀ x, (u'.stalkMap z).hom (θ x) = (ψ.stalkMap z).hom ((u.stalkMap (ψ z)).hom x) := by
  have key (y : Y) (e : y = φ (u' z)) : ∃ θ : Y.presheaf.stalk y →+* Y'.presheaf.stalk (u' z),
      ∀ (U : Y.Opens) h h' (x : Γ(Y, U)),
        θ (ger _ h x) = (φ.stalkMap (u' z)).hom (ger _ h' x) := by
    subst e
    exact ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ := key _ (pt_square hψ z)
  refine ⟨θ, hθ, fun x => ?_⟩
  obtain ⟨U, hU, x, rfl⟩ := Y.presheaf.germ_exist x
  exact (congrArg _ (hθ U hU (pt_square hψ z ▸ hU) x)).trans (stalkMap_square hψ z hU _ x).symm
variable {B : LB Y} {B' : LB Y'}
def chartPullOn (a : ChartPull B' B φ) (hψ : ψ ≫ u = u' ≫ φ) :
    ChartPull (B'.pull u') (B.pull u) ψ where
  idx J _ := a.idx (J PUnit.unit)
  le J z hz := mem_pull.2 ((pt_square hψ z).symm ▸ a.le _ (mem_pull.1 hz))
  g z J J' hJ hJ' := by
    have h := memInf (a.le _ (mem_pull.1 hJ)) (a.le _ (mem_pull.1 hJ'))
    have h' : u (ψ z) ∈ B.U (a.idx (J PUnit.unit)) ⊓ B.U (a.idx (J' PUnit.unit)) :=
      (pt_square hψ z).symm ▸ h
    refine ((tr_pull B' u' z hJ hJ').trans ?_).trans (gm_pull_g B u ψ z (fun _ => _) (fun _ => _)
      (mem_pull.2 h'.1) (mem_pull.2 h'.2)).symm
    rw [tr_chartPull a _ (mem_pull.1 hJ) (mem_pull.1 hJ'), hψ]
    refine Units.ext (Eq.trans ?_ (gm_val (u' ≫ φ) z _ h _).symm)
    refine (congrArg (fun x => (u'.stalkMap z).hom ((φ.stalkMap (u' z)).hom x))
      (val_tr B _ h)).trans ?_
    refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply (u' ≫ φ) _ z h _)
    rw [Scheme.Hom.stalkMap_comp]
    rfl
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} {O : Y.Opens} {W : Y'.Opens}
  {I : Y.IdealSheafData} {I' : Y'.IdealSheafData} {ψ : I'.subscheme ⟶ I.subscheme}
def pullOn (a : ChartPull B' B φ) (w : φ ≫ p = p' ≫ spMap σ)
    (hψ : ψ ≫ I.subschemeι = I'.subschemeι ≫ φ) : sectionsOnClosedSubscheme p B I →ₛₗ[σ] sectionsOnClosedSubscheme p' B' I' :=
  pullChart (chartPullOn a hψ) (by rw [← Category.assoc, hψ, Category.assoc, w, Category.assoc])
    le_top
theorem germ_pullOn (a : ChartPull B' B φ) (w : φ ≫ p = p' ≫ spMap σ)
    (hψ : ψ ≫ I.subschemeι = I'.subschemeι ≫ φ) (g : sectionsOnClosedSubscheme p B I) (j : (B'.pull I'.subschemeι).ι)
    (z : I'.subscheme) (hj : z ∈ (B'.pull I'.subschemeι).U j) :
    germ j z (Opens.mem_top z) hj (pullOn a w hψ g) = (ψ.stalkMap z).hom
      (germ (fun _ => a.idx (j PUnit.unit)) (ψ z) (Opens.mem_top _)
        ((chartPullOn a hψ).le j hj) g) :=
  germ_pullChart _ _ _ g j z _ hj
end On
theorem LeadAt.map {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    {ι : Type} [Finite ι] {π : R →+* S} {π' : R' →+* S'} {x : ι → R} {a : ℕ} {f : R}
    {γ : MonoDeg ι a → S} (h : LeadAt π x f γ) (θ : R →+* R') (η : S →+* S')
    (e : ∀ r, π' (θ r) = η (π r)) : LeadAt π' (fun i => θ (x i)) (θ f) fun α => η (γ α) := by
  obtain ⟨m, hm, hf⟩ := h
  refine ⟨fun α => θ (m α), fun α => by rw [e, hm], ?_⟩
  have := Ideal.mem_map_of_mem θ hf
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at this
  simp only [map_sub, map_sum, map_mul, map_monoVal] at this
  exact this
section Lead
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} {L M : LB Y} {L' M' : LB Y'}
  {hL : L.IsLB} {hL' : L'.IsLB} {ι : Type} [Finite ι] {s : ι → L.Sec} {O : Y.Opens} {W : Y'.Opens}
theorem HasLead.pullChart (m : ChartPull M' M φ) (l : ChartPull L' L φ) (w : φ ≫ p = p' ≫ spMap σ)
    {ψ : (cutIdeal hL' fun i => chartSec l (s i)).subscheme ⟶ (cutIdeal hL s).subscheme}
    (hψ : ψ ≫ (cutIdeal hL s).subschemeι = (cutIdeal hL' fun i => chartSec l (s i)).subschemeι ≫ φ)
    (hW : W ≤ φ ⁻¹ᵁ O) {hO : SuppIn O (cutIdeal hL s)}
    (hO' : SuppIn W (cutIdeal hL' fun i => chartSec l (s i))) {n d : ℤ} {a : ℕ} {h : n + a = d}
    {f : H0 p (tw M L d) O} {c : MonoDeg ι a → sectionsOnClosedSubscheme p (tw M L n) (cutIdeal hL s)}
    (e : HasLead hL s hO h f c) :
    HasLead hL' _ hO' h (pullChart (chartPullTwist m l d) w hW f)
      fun α => pullOn (chartPullTwist m l n) w hψ (c α) := fun z i j hi hj => by
  obtain ⟨θ, hθ, hθ'⟩ := exists_stalkHom hψ z
  have := (e (ψ z) (m.idx i) (l.idx j) ((pt_square hψ z).symm ▸ m.le i hi)
    ((pt_square hψ z).symm ▸ l.le j hj)).map θ (ψ.stalkMap z).hom hθ'
  convert this using 1
  · exact funext fun t => (secGer_chartSec l s j _ hj t).trans (hθ _ _ _ _).symm
  · exact (germ_pullChart _ _ _ _ _ _ _ _).trans (hθ _ _ _ _).symm
  · exact funext fun α => germ_pullOn _ _ _ _ _ _ _
end Lead
section Symbol
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} (H : IsPullback φ p' p (spMap σ))
include H in

theorem isPullback_subscheme_base {I : Y.IdealSheafData} {I' : Y'.IdealSheafData}
    (hI : ∀ z, stalkId I' z = (stalkId I (φ z)).map (φ.stalkMap z).hom)
    {ψ : I'.subscheme ⟶ I.subscheme} (hψ : ψ ≫ I.subschemeι = I'.subschemeι ≫ φ) :
    IsPullback ψ (I'.subschemeι ≫ p') (I.subschemeι ≫ p) (spMap σ) :=
  (isPullback_subscheme hI hψ).flip.paste_vert H
include H in

theorem etale_baseChange {I : Y.IdealSheafData} {I' : Y'.IdealSheafData}
    (hI : ∀ z, stalkId I' z = (stalkId I (φ z)).map (φ.stalkMap z).hom)
    (hS : Etale (I.subschemeι ≫ p)) : Etale (I'.subschemeι ≫ p') :=
  MorphismProperty.of_isPullback (P := @Etale)
    (isPullback_subscheme_base H hI (I'.subschemeMap_subschemeι I φ (le_map_of_stalk hI))) hS
include H in

theorem smooth_baseChange (D : ℕ) [h : SmoothOfRelativeDimension D p] :
    SmoothOfRelativeDimension D p' :=
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} D
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension D) H h
variable {D : ℕ} [SmoothOfRelativeDimension D p] [SmoothOfRelativeDimension D p'] (K : CanonLB p D)
  {L A B : LB Y} {L' A' B' : LB Y'} (l : ChartPull L' L φ) (a : ChartPull A' A φ)
  (b : ChartPull B' B φ) (s : Fin D → L.Sec)
abbrev chartPullCanon : ChartPull (K.baseChange H).bundle K.bundle φ :=
  GlobalTheory.chartPullPull K.bundle φ
abbrev pullQuotSec (e : (LB.div A (tw B L D)).Sec) : (LB.div A' (tw B' L' D)).Sec :=
  chartSec (chartPullQuot a (chartPullTwist b l D)) e
variable (hL : L.IsLB) (hA : A.IsLB) (hB : B.IsLB) (hL' : L'.IsLB) (hA' : A'.IsLB) (hB' : B'.IsLB)
  (e : (LB.div A (tw B L D)).Sec)
include hA' hB' in

theorem suppIn_pullQuotSec (he : SuppIn (nonzeroLocus e) (cutIdeal hL s)) :
    SuppIn (nonzeroLocus (pullQuotSec l a b e)) (cutIdeal hL' fun t => chartSec l (s t)) := by
  rw [nonzeroLocus_chartSec _ e fun y _ _ =>
    exists_chart (LB.isLB_div hA' (isLB_tw hB' hL' D)) y]
  exact he.preimage (stalkId_cutIdeal_chartSec hL hL' l s)
variable (hS : Etale ((cutIdeal hL s).subschemeι ≫ p))
  (hS' : Etale ((cutIdeal hL' fun t => chartSec l (s t)).subschemeι ≫ p'))
  (he : SuppIn (nonzeroLocus e) (cutIdeal hL s))
  (he' : SuppIn (nonzeroLocus (pullQuotSec l a b e)) (cutIdeal hL' fun t => chartSec l (s t)))
  {ψ : (cutIdeal hL' fun t => chartSec l (s t)).subscheme ⟶ (cutIdeal hL s).subscheme}
  (hψ : ψ ≫ (cutIdeal hL s).subschemeι = (cutIdeal hL' fun t => chartSec l (s t)).subschemeι ≫ φ)
variable {O : Y.Opens} {W : Y'.Opens} (hW : W ≤ φ ⁻¹ᵁ O) (hO : SuppIn O (cutIdeal hL s))
  (hO' : SuppIn W (cutIdeal hL' fun t => chartSec l (s t)))
end Symbol
section Field
variable {E E' : Type} [Field E] [Field E'] {σ : E →+* E'} {p : Y ⟶ Sp E} {p' : Y' ⟶ Sp E'}
  (H : IsPullback φ p' p (spMap σ)) {L : LB Y} (hL : L.IsLB)
variable (φ) in

abbrev cutIdealPull {ι : Type} (s : ι → L.Sec) : Y'.IdealSheafData :=
  cutIdeal (LB.isLB_pull hL φ) fun i => secPull (s i) φ
variable (φ) in

def cutMap {ι : Type} (s : ι → L.Sec) :
    (cutIdealPull φ hL s).subscheme ⟶ (cutIdeal hL s).subscheme :=
  Scheme.IdealSheafData.subschemeMap _ _ φ (le_map_of_stalk (stalkId_cutIdeal_secPull hL s))
variable (φ) in

theorem cutMap_ι {ι : Type} (s : ι → L.Sec) :
    cutMap φ hL s ≫ (cutIdeal hL s).subschemeι = (cutIdealPull φ hL s).subschemeι ≫ φ :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
section Order
variable {ι : Type} (s : ι → L.Sec) {B : LB Y} {B' : LB Y'} {O : Y.Opens} {n : ℕ}
theorem pullChart_mem_Fil (a : ChartPull B' B φ) {V : Submodule E (H0 p B O)}
    (f : Fil (cutIdeal hL s) n V) : pullChart a H.w le_rfl f.1 ∈
      Fil (cutIdealPull φ hL s) n (Submodule.span E' (pullChart (O := O) a H.w le_rfl '' V)) :=
  ⟨Submodule.subset_span ⟨f.1, f.2.1, rfl⟩,
    VanishesTo.pullChart f.2.2 a H.w le_rfl fun z => (stalkId_cutIdeal_secPull hL s z).ge⟩
end Order
variable {D : ℕ} [SmoothOfRelativeDimension D p] [SmoothOfRelativeDimension D p'] (K : CanonLB p D)
  {A B : LB Y} {A' B' : LB Y'} (hA : A.IsLB) (hB : B.IsLB) (hA' : A'.IsLB) (hB' : B'.IsLB)
  (a : ChartPull A' A φ) (b : ChartPull B' B φ) (s : Fin D → L.Sec)
  (hS : Etale ((cutIdeal hL s).subschemeι ≫ p)) (e : (LB.div A (tw B L D)).Sec)
  (he : SuppIn (nonzeroLocus e) (cutIdeal hL s)) {O : Y.Opens} (hO : SuppIn O (cutIdeal hL s))
abbrev pullAdj (n : ℤ) : H0 p (tw (tens K.bundle A) L n) O →ₛₗ[σ]
    H0 p' (tw (tens (K.baseChange H).bundle A') (L.pull φ) n) (φ ⁻¹ᵁ O) :=
  pullChart (chartPullTwist (chartPullTens (chartPullCanon H K) a) (GlobalTheory.chartPullPull L φ) n) H.w
    le_rfl
abbrev pullCut {ι : Type} (s : ι → L.Sec) (n : ℤ) : sectionsOnClosedSubscheme p (tw B L n) (cutIdeal hL s) →ₛₗ[σ]
    sectionsOnClosedSubscheme p' (tw B' (L.pull φ) n) (cutIdealPull φ hL s) :=
  pullOn (chartPullTwist b (GlobalTheory.chartPullPull L φ) n) H.w (cutMap_ι φ hL s)
end Field
end GlobalTheory.Vanishing


