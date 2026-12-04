-- Prove2me | Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T08:49:27.530484+00:00
-- url     : https://prove2.me/theorems/aba15d36-78bf-59e9-9405-6f4a568c22a9
-- title:
--   Nontrivial Isom Class Int
-- statement:
--   Definitions and structural lemmas for Nontrivial Isom Class Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CxPts_ev_mul
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero
import Theorems.hex_e1.hex_77.Thm_GlobalTheory_CxPts_ev_one
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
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
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_7f.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_isGen
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
namespace GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
namespace CxPts
variable {y : CxPts p σ} {U W : X.Opens}
def logSq (y : CxPts p σ) (U : X.Opens) (u : Γ(X, U)ˣ) : ℝ := Real.log (‖ev p σ U u.val y‖ ^ 2)
theorem logSq_mul (h : y ∈ ptsIn p σ U) (u v : Γ(X, U)ˣ) :
    logSq y U (u * v) = logSq y U u + logSq y U v := by
  rw [logSq, Units.val_mul, ev_mul, log_normSq_mul (ev_ne_zero h u.isUnit) (ev_ne_zero h v.isUnit)]
  rfl
theorem logSq_one (h : y ∈ ptsIn p σ U) : logSq y U 1 = 0 := by
  rw [logSq, Units.val_one, ev_one h, norm_one, one_pow, Real.log_one]
theorem logSq_inv (h : y ∈ ptsIn p σ U) (u : Γ(X, U)ˣ) : logSq y U u⁻¹ = -logSq y U u := by
  rw [logSq, ev_inv h, norm_inv, inv_pow, Real.log_inv, logSq]
theorem logSq_res (e : W ≤ U) (h : y ∈ ptsIn p σ W) (u : Γ(X, U)ˣ) :
    logSq y W (res e u) = logSq y U u := congrArg (fun z => Real.log (‖z‖ ^ 2)) (ev_res e h u.val)
end CxPts
namespace HermLB
variable {L M N L' M' : HermLB p}
theorem isometric_of_local {J : Type} (W : J → X.Opens) (hW : ∀ x, ∃ j, x ∈ W j) (a : J → M.B.ι)
    (b : J → L.B.ι) (ha : ∀ j, W j ≤ M.B.U (a j)) (hb : ∀ j, W j ≤ L.B.U (b j)) (u : ∀ j, Γ(X, W j)ˣ)
    (hu : ∀ (x : X) j j', x ∈ W j → x ∈ W j' → gm (𝟙 X) x (W j) (u j) =
      gm (𝟙 X) x _ (M.B.g (a j) (a j')) * (gm (𝟙 X) x _ (L.B.g (b j) (b j')))⁻¹ * gm (𝟙 X) x (W j') (u j'))
    (hφ : ∀ (σ : k →+* ℂ) j (y : CxPts p σ), y ∈ ptsIn p σ (W j) →
      (M.φ σ).φ (a j) y = (L.φ σ).φ (b j) y + logSq y (W j) (u j)) : L.Isometric M := by
  let v (c : M.B.ι × L.B.ι) (j : J) : Γ(X, M.B.U c.1 ⊓ L.B.U c.2 ⊓ W j)ˣ :=
    res (inf_le_inf inf_le_left (ha j)) (M.B.g c.1 (a j)) *
      (res (inf_le_inf inf_le_right (hb j)) (L.B.g c.2 (b j)))⁻¹ * res inf_le_right (u j)
  have hv (c j) (x : X) (hx : x ∈ M.B.U c.1 ⊓ L.B.U c.2 ⊓ W j) : gm (𝟙 X) x _ (v c j) =
      gm (𝟙 X) x _ (M.B.g c.1 (a j)) * (gm (𝟙 X) x _ (L.B.g c.2 (b j)))⁻¹ * gm (𝟙 X) x _ (u j) := by
    simp only [v, map_mul, map_inv, gm_res (𝟙 X) x _ hx]
  have key : ∀ {G : Type} [CommGroup G] (a b c d e : G), a * b * (c * d)⁻¹ * e = a * c⁻¹ * (b * d⁻¹ * e) := by
    intro G _ a b c d e
    simp only [mul_inv]
    ac_rfl
  have hg (c : M.B.ι × L.B.ι) : ∃ s : Γ(X, M.B.U c.1 ⊓ L.B.U c.2)ˣ, ∀ j, res inf_le_left s = v c j := by
    refine glue_unit _ _ _ (fun x hx => ?_) (v c) fun j j' x hx => ?_
    · obtain ⟨j, hj⟩ := hW x
      exact Opens.mem_iSup.2 ⟨j, hx, hj⟩
    · rw [hv c j x hx.1, hv c j' x hx.2, hu x j j' hx.1.2 hx.2.2,
        ← gm_cocycle M.isLB (𝟙 X) x hx.1.1.1 (ha j hx.1.2) (ha j' hx.2.2),
        ← gm_cocycle L.isLB (𝟙 X) x hx.1.1.2 (hb j hx.1.2) (hb j' hx.2.2), key]
  choose s hs using hg
  have hs' (c j) (x : X) (hx : x ∈ M.B.U c.1 ⊓ L.B.U c.2 ⊓ W j) : gm (𝟙 X) x _ (s c) =
      gm (𝟙 X) x _ (M.B.g c.1 (a j)) * (gm (𝟙 X) x _ (L.B.g c.2 (b j)))⁻¹ * gm (𝟙 X) x _ (u j) := by
    rw [← hv c j x hx, ← hs, gm_res (𝟙 X) x _ hx]
  refine ⟨⟨s⟩, (isGen_iff_germ _).2 fun x c c' hc hc' => ?_, fun σ a₀ b₀ y h₁ h₂ => ?_⟩
  · obtain ⟨j, hj⟩ := hW x
    refine (hs' c j x ⟨hc, hj⟩).trans (Eq.trans ?_ (congrArg₂ (· * ·)
      (gm_div' M.B L.B (𝟙 X) x c c' hc hc') (hs' c' j x ⟨hc', hj⟩)).symm)
    rw [← gm_cocycle M.isLB (𝟙 X) x hc.1 hc'.1 (ha j hj),
      ← gm_cocycle L.isLB (𝟙 X) x hc.2 hc'.2 (hb j hj), key]
  · obtain ⟨j, hj⟩ := hW (under y)
    have hj' : y ∈ ptsIn p σ (W j) := mem_ptsIn.2 hj
    have hy : y ∈ ptsIn p σ (M.B.U a₀ ⊓ L.B.U b₀ ⊓ W j) := by simp [*]
    have e : logSq y _ (s (a₀, b₀)) = logSq y _ (M.B.g a₀ (a j)) + -logSq y _ (L.B.g b₀ (b j)) +
        logSq y _ (u j) := by
      rw [← logSq_res inf_le_left hy, hs (a₀, b₀) j]
      simp only [v, logSq_mul hy, logSq_inv hy, logSq_res _ hy]
    have e₁ : _ = _ - logSq y _ (M.B.g a₀ (a j)) := (M.φ σ).trans a₀ (a j) y h₁ (ptsIn_mono (ha j) hj')
    have e₂ : _ = _ - logSq y _ (L.B.g b₀ (b j)) := (L.φ σ).trans b₀ (b j) y h₂ (ptsIn_mono (hb j) hj')
    have e₃ := hφ σ j y hj'
    change _ = _ + logSq y _ (s (a₀, b₀))
    linarith
theorem isometric_of_chart (a : L.B.ι → M.B.ι) (ha : ∀ j, L.B.U j ≤ M.B.U (a j))
    (hg : ∀ (x : X) j j', x ∈ L.B.U j → x ∈ L.B.U j' →
      gm (𝟙 X) x _ (L.B.g j j') = gm (𝟙 X) x _ (M.B.g (a j) (a j')))
    (hφ : ∀ (σ : k →+* ℂ) j (y : CxPts p σ), y ∈ ptsIn p σ (L.B.U j) →
      (M.φ σ).φ (a j) y = (L.φ σ).φ j y) : L.Isometric M :=
  isometric_of_local L.B.U (exists_chart L.isLB) a id ha (fun _ => le_rfl) (fun _ => 1)
    (fun x j j' h h' => by rw [map_one, map_one, ← hg x j j' h h', mul_one]; exact (mul_inv_cancel _).symm)
    fun σ j y h => by rw [logSq_one h, add_zero]; exact hφ σ j y h
theorem Isometric.exists_units (h : L.Isometric M) :
    ∃ w : ∀ a b, Γ(X, M.B.U a ⊓ L.B.U b)ˣ,
      (∀ (Z : Scheme.{0}) (f : Z ⟶ X) (z : Z) a a' b b', f z ∈ M.B.U a → f z ∈ M.B.U a' → f z ∈ L.B.U b →
        f z ∈ L.B.U b' → gm f z _ (w a b) =
          gm f z _ (M.B.g a a') * (gm f z _ (L.B.g b b'))⁻¹ * gm f z _ (w a' b')) ∧
      ∀ (σ : k →+* ℂ) a b (y : CxPts p σ), y ∈ ptsIn p σ (M.B.U a) → y ∈ ptsIn p σ (L.B.U b) →
        (M.φ σ).φ a y = (L.φ σ).φ b y + logSq y _ (w a b) :=
  have ⟨w, hw, h⟩ := h
  ⟨fun a b => w.s (a, b), fun _ f z a a' b b' => gm_isGen hw f z a a' b b', h⟩
theorem Isometric.symm (h : L.Isometric M) : M.Isometric L := by
  obtain ⟨w, hw, h⟩ := h.exists_units
  refine isometric_of_local (fun c : M.B.ι × L.B.ι => M.B.U c.1 ⊓ L.B.U c.2) (fun x => ?_) Prod.snd Prod.fst
    (fun _ => inf_le_right) (fun _ => inf_le_left) (fun c => (w c.1 c.2)⁻¹) (fun x c c' hc hc' => ?_)
    fun σ c y hy => ?_
  · obtain ⟨a, ha⟩ := exists_chart M.isLB x
    obtain ⟨b, hb⟩ := exists_chart L.isLB x
    exact ⟨(a, b), ha, hb⟩
  · rw [map_inv, map_inv, hw _ (𝟙 X) x _ c'.1 _ c'.2 hc.1 hc'.1 hc.2 hc'.2,
      mul_inv, mul_inv, inv_inv]
    exact congrArg (· * _) (mul_comm _ _)
  · rw [logSq_inv hy, h σ c.1 c.2 y (mem_ptsIn_inf.1 hy).1 (mem_ptsIn_inf.1 hy).2]
    ring
theorem Isometric.trans (h : L.Isometric M) (h' : M.Isometric N) : L.Isometric N := by
  obtain ⟨w, hw, h⟩ := h.exists_units
  obtain ⟨w', hw', h'⟩ := h'.exists_units
  refine isometric_of_local
    (fun c : N.B.ι × M.B.ι × L.B.ι => N.B.U c.1 ⊓ M.B.U c.2.1 ⊓ (M.B.U c.2.1 ⊓ L.B.U c.2.2))
    (fun x => ?_) (·.1) (·.2.2) (fun _ => inf_le_left.trans inf_le_left)
    (fun _ => inf_le_right.trans inf_le_right)
    (fun c => res inf_le_left (w' c.1 c.2.1) * res inf_le_right (w c.2.1 c.2.2))
    (fun x c c' hc hc' => ?_) fun σ c y hy => ?_
  · obtain ⟨a, ha⟩ := exists_chart N.isLB x
    obtain ⟨b, hb⟩ := exists_chart M.isLB x
    obtain ⟨c, hc⟩ := exists_chart L.isLB x
    exact ⟨(a, b, c), ⟨ha, hb⟩, hb, hc⟩
  · rw [map_mul, map_mul, gm_res (𝟙 X) x _ hc, gm_res (𝟙 X) x _ hc, gm_res (𝟙 X) x _ hc',
      gm_res (𝟙 X) x _ hc', hw _ (𝟙 X) x _ c'.2.1 _ c'.2.2 hc.2.1 hc'.2.1 hc.2.2 hc'.2.2,
      hw' _ (𝟙 X) x _ c'.1 _ c'.2.1 hc.1.1 hc'.1.1 hc.1.2 hc'.1.2]
    have key : ∀ {G : Type} [CommGroup G] (a b c d e : G),
        a * b⁻¹ * c * (b * d * e) = a * d * (c * e) := by
      intro G _ a b c d e
      rw [← mul_right_inj b, mul_right_comm a, ← mul_assoc b, mul_comm b, inv_mul_cancel_right]
      ac_rfl
    exact key _ _ _ _ _
  · have hy' := hy
    simp only [mem_ptsIn_inf] at hy'
    rw [logSq_mul hy, logSq_res _ hy, logSq_res _ hy, h' σ _ _ y hy'.1.1 hy'.1.2, h σ _ _ y hy'.2.1 hy'.2.2]
    ring
theorem Isometric.tens_right (h : L.Isometric M) (N : HermLB p) : (L.tens N).Isometric (M.tens N) := by
  obtain ⟨w, hw, h⟩ := h.exists_units
  refine isometric_of_local
    (fun c : M.B.ι × L.B.ι × N.B.ι => M.B.U c.1 ⊓ L.B.U c.2.1 ⊓ N.B.U c.2.2)
    (fun x => ?_) (fun c => (c.1, c.2.2)) (·.2) (fun _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ h => ⟨h.1.2, h.2⟩)
    (fun c => res inf_le_left (w c.1 c.2.1)) (fun x c c' hc hc' => ?_) fun σ c y hy => ?_
  · obtain ⟨a, ha⟩ := exists_chart M.isLB x
    obtain ⟨b, hb⟩ := exists_chart L.isLB x
    obtain ⟨c, hc⟩ := exists_chart N.isLB x
    exact ⟨(a, b, c), ⟨ha, hb⟩, hc⟩
  · refine Eq.trans ?_ (congrArg (· * _) (congrArg₂ (fun a b => a * b⁻¹)
      (gm_tens M.B N.B (𝟙 X) x (c.1, c.2.2) (c'.1, c'.2.2) ⟨hc.1.1, hc.2⟩ ⟨hc'.1.1, hc'.2⟩)
      (gm_tens L.B N.B (𝟙 X) x c.2 c'.2 ⟨hc.1.2, hc.2⟩ ⟨hc'.1.2, hc'.2⟩))).symm
    rw [gm_res (𝟙 X) x _ hc, gm_res (𝟙 X) x _ hc', hw _ (𝟙 X) x _ c'.1 _ c'.2.1 hc.1.1 hc'.1.1 hc.1.2 hc'.1.2,
      ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_right_eq_div]
  · have hy' := hy
    simp only [mem_ptsIn_inf] at hy'
    rw [logSq_res _ hy]
    change (M.φ σ).φ _ y + (N.φ σ).φ _ y = (L.φ σ).φ _ y + (N.φ σ).φ _ y + _
    rw [h σ _ _ y hy'.1.1 hy'.1.2]
    ring
theorem Isometric.pull (h : L.Isometric M) (π : Y ⟶ X) (hπ : π ≫ p = q) :
    (L.pull π hπ).Isometric (M.pull π hπ) := by
  obtain ⟨w, hw, h⟩ := h.exists_units
  refine isometric_of_local (fun c : M.B.ι × L.B.ι => π ⁻¹ᵁ (M.B.U c.1 ⊓ L.B.U c.2))
    (fun x => ?_) (fun c _ => c.1) (fun c _ => c.2) (fun _ _ h => mem_pull.2 h.1)
    (fun _ _ h => mem_pull.2 h.2) (fun c => pullU π _ (w c.1 c.2)) (fun x c c' hc hc' => ?_)
    fun σ c y hy => ?_
  · obtain ⟨a, ha⟩ := exists_chart M.isLB (π x)
    obtain ⟨b, hb⟩ := exists_chart L.isLB (π x)
    exact ⟨(a, b), ha, hb⟩
  · refine Eq.trans ?_ (congrArg (· * _) (congrArg₂ (fun a b => a * b⁻¹)
      (gm_pull_g M.B π (𝟙 Y) x (fun _ => c.1) (fun _ => c'.1) (mem_pull.2 hc.1) (mem_pull.2 hc'.1))
      (gm_pull_g L.B π (𝟙 Y) x (fun _ => c.2) (fun _ => c'.2) (mem_pull.2 hc.2) (mem_pull.2 hc'.2)))).symm
    rw [gm_pull (𝟙 Y) π x _ hc, gm_pull (𝟙 Y) π x _ hc']
    exact hw _ _ x _ _ _ _ hc.1 hc'.1 hc.2 hc'.2
  · have hy' : PtsOver.map π hπ _ y ∈ ptsIn p σ (M.B.U c.1 ⊓ L.B.U c.2) := hy
    refine ((M.φ σ).pull_φ π hπ _ y).trans ((h σ _ _ _ (mem_ptsIn_inf.1 hy').1 (mem_ptsIn_inf.1 hy').2).trans
      (congrArg₂ (· + ·) ((L.φ σ).pull_φ π hπ (fun _ => c.2) y).symm ?_))
    exact congrArg (fun z => Real.log (‖z‖ ^ 2)) (ev_app π hπ _ _ y).symm
variable (L M N)
theorem isometric_tens_comm : (L.tens M).Isometric (M.tens L) :=
  isometric_of_chart (fun c => (c.2, c.1)) (fun _ _ h => ⟨h.2, h.1⟩)
    (fun x c c' h h' => (gm_tens L.B M.B (𝟙 X) x c c' h h').trans ((mul_comm _ _).trans
      (gm_tens M.B L.B (𝟙 X) x (c.2, c.1) (c'.2, c'.1) ⟨h.2, h.1⟩ ⟨h'.2, h'.1⟩).symm))
    fun _ _ _ _ => add_comm _ _
theorem isometric_tens_assoc : ((L.tens M).tens N).Isometric (L.tens (M.tens N)) :=
  isometric_of_chart (fun c => (c.1.1, c.1.2, c.2)) (fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
    (fun x c c' h h' => ((gm_tens (CechPic.tens L.B M.B) N.B (𝟙 X) x c c' h h').trans
      (congrArg (· * _) (gm_tens L.B M.B (𝟙 X) x c.1 c'.1 h.1 h'.1))).trans ((mul_assoc _ _ _).trans
      ((gm_tens L.B (CechPic.tens M.B N.B) (𝟙 X) x (c.1.1, c.1.2, c.2) (c'.1.1, c'.1.2, c'.2)
        ⟨h.1.1, h.1.2, h.2⟩ ⟨h'.1.1, h'.1.2, h'.2⟩).trans (congrArg (_ * ·)
        (gm_tens M.B N.B (𝟙 X) x (c.1.2, c.2) (c'.1.2, c'.2) ⟨h.1.2, h.2⟩ ⟨h'.1.2, h'.2⟩))).symm))
    fun _ _ _ _ => (add_assoc _ _ _).symm
theorem isometric_tens_triv : (L.tens (triv p)).Isometric L :=
  isometric_of_chart (fun c => c.1) (fun _ _ h => h.1)
    (fun x c c' h h' => (gm_tens L.B (LB.triv X) (𝟙 X) x c c' h h').trans
      ((congrArg (_ * ·) (map_one _)).trans (mul_one _)))
    fun _ _ _ _ => (add_zero _).symm
theorem isometric_triv_tens : ((triv p).tens L).Isometric L :=
  (isometric_tens_comm _ _).trans L.isometric_tens_triv
theorem isometric_dual_tens : (L.dual.tens L).Isometric (triv p) :=
  isometric_of_local L.B.U (exists_chart L.isLB) (fun _ => PUnit.unit) (fun j => (j, j)) (fun _ => le_top)
    (fun _ _ h => ⟨h, h⟩) (fun _ => 1) (fun x j j' h h' => by
      have e := (gm_tens (CechPic.dual L.B) L.B (𝟙 X) x (j, j) (j', j') ⟨h, h⟩ ⟨h', h'⟩).trans
        ((congrArg (· * _) (map_inv _ _)).trans (inv_mul_cancel _))
      refine Eq.trans ?_ (congrArg (· * _) (congrArg₂ (fun a b => a * b⁻¹) (map_one _) e)).symm
      rw [map_one, map_one, inv_one, mul_one, mul_one])
    fun σ j y h => by rw [logSq_one h, add_zero]; exact (neg_add_cancel _).symm
theorem isometric_pull_tens (π : Y ⟶ X) (hπ : π ≫ p = q) :
    ((L.tens M).pull π hπ).Isometric ((L.pull π hπ).tens (M.pull π hπ)) :=
  isometric_of_chart (fun j => (fun _ => (j PUnit.unit).1, fun _ => (j PUnit.unit).2))
    (fun _ _ h => ⟨mem_pull.2 (mem_pull.1 h).1, mem_pull.2 (mem_pull.1 h).2⟩)
    (fun x j j' h h' => by
      have e := mem_pull.1 h
      have e' := mem_pull.1 h'
      refine ((gm_pull_g (CechPic.tens L.B M.B) π (𝟙 Y) x j j' h h').trans
        (gm_tens L.B M.B (𝟙 Y ≫ π) x _ _ e e')).trans (Eq.symm ?_)
      exact (gm_tens (L.B.pull π) (M.B.pull π) (𝟙 Y) x (fun _ => (j PUnit.unit).1, fun _ => (j PUnit.unit).2)
        (fun _ => (j' PUnit.unit).1, fun _ => (j' PUnit.unit).2) ⟨mem_pull.2 e.1, mem_pull.2 e.2⟩
        ⟨mem_pull.2 e'.1, mem_pull.2 e'.2⟩).trans (congrArg₂ (· * ·)
          (gm_pull_g L.B π (𝟙 Y) x _ _ (mem_pull.2 e.1) (mem_pull.2 e'.1))
          (gm_pull_g M.B π (𝟙 Y) x _ _ (mem_pull.2 e.2) (mem_pull.2 e'.2))))
    fun σ j y _ => (congrArg₂ (· + ·) ((L.φ σ).pull_φ π hπ _ y) ((M.φ σ).pull_φ π hπ _ y)).trans
      (((L.tens M).φ σ).pull_φ π hπ j y).symm
variable {L M N}
theorem Isometric.tens (h : L.Isometric M) (h' : L'.Isometric M') : (L.tens L').Isometric (M.tens M') :=
  (h.tens_right L').trans ((isometric_tens_comm _ _).trans ((h'.tens_right M).trans (isometric_tens_comm _ _)))
theorem Isometric.dual (h : L.Isometric M) : L.dual.Isometric M.dual :=
  (isometric_triv_tens _).symm.trans <| (M.isometric_dual_tens.symm.tens_right _).trans <|
    (isometric_tens_assoc _ _ _).trans <| ((Isometric.refl _).tens ((h.symm.tens_right _).trans
      ((isometric_tens_comm _ _).trans L.isometric_dual_tens))).trans (isometric_tens_triv _)
variable (p) in

def isometrySetoid : Setoid (HermLB p) := ⟨Isometric, Isometric.refl, Isometric.symm, Isometric.trans⟩
variable (p) in

def IsomClass : Type 1 := Quotient (isometrySetoid p)
def icls (L : HermLB p) : IsomClass p := Quotient.mk _ L
theorem icls_eq_iff : L.icls = M.icls ↔ L.Isometric M := Quotient.eq (r := isometrySetoid p)
instance : Add (IsomClass p) := ⟨Quotient.map₂ tens fun _ _ h _ _ h' => Isometric.tens h h'⟩
instance : Zero (IsomClass p) := ⟨(triv p).icls⟩
instance : Neg (IsomClass p) := ⟨Quotient.map dual fun _ _ h => Isometric.dual h⟩
instance : AddGroup (IsomClass p) := AddGroup.ofLeftAxioms
  (by rintro ⟨L⟩ ⟨M⟩ ⟨N⟩; exact icls_eq_iff.2 (isometric_tens_assoc L M N))
  (by rintro ⟨L⟩; exact icls_eq_iff.2 L.isometric_triv_tens)
  (by rintro ⟨L⟩; exact icls_eq_iff.2 L.isometric_dual_tens)
instance : AddCommGroup (IsomClass p) where
  add_comm := by rintro ⟨L⟩ ⟨M⟩; exact icls_eq_iff.2 (isometric_tens_comm L M)
def IsomClass.pull (π : Y ⟶ X) (hπ : π ≫ p = q) : IsomClass p →+ IsomClass q :=
  AddMonoidHom.mk' (Quotient.map (fun L => L.pull π hπ) fun _ _ h => Isometric.pull h π hπ)
    (by rintro ⟨L⟩ ⟨M⟩; exact icls_eq_iff.2 (isometric_pull_tens L M π hπ))
end HermLB
namespace ArInt
open HermLB
variable {ι : Type} [Fintype ι]
end ArInt
namespace HermLB
variable {L M : HermLB p} {D : ℕ}
end HermLB
namespace HermLB
variable {L M : HermLB p} {D : ℕ}
end HermLB
namespace ArInt
variable {ι κ : Type} [Fintype ι] [Fintype κ]
end ArInt
end GlobalTheory


