-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.lie_der_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:09:51.93128+00:00
-- url     : https://prove2.me/submissions/c47c2150-9175-424b-86d5-1c0428d92cef

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Theorems.hex_9a.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_frv_left
import Theorems.hex_e3.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_isLieBasis_frv
import Theorems.hex_ec.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_snd_val_jet
import Theorems.hex_30.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_jet_inj
import Theorems.hex_34.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_exists_dual_pt
import Theorems.hex_04.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_eta_pull
import Theorems.hex_2c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_tan_over
import Theorems.hex_39.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_val_cst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_90.hex_c6.Thm_GlobalTheory_TangentOrigin_eq_spMap_of_evalPt
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6d.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_one_left__f4b8b6e904c4
import Theorems.hex_30.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_chart_of_basis
import Theorems.hex_ae.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Chart_frameLieBC
import Theorems.hex_9c.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_dualLift
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_68.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_jetAug_alt
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (g : ℕ) (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (φ : R →+* ℂ), Smooth G.hom → ∀ (V : G.left.Opens), IsAffineOpen V → ⊤ ≤ (1 : Over.mk (spMap φ) ⟶ G).left ⁻¹ᵁ V →
  ∀ D : Γ(G.left, V) →+ ℂ, (∀ r, D (GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.cst G.hom V r) = 0) →
    (∀ f f', D (f * f') = valAt' (1 : Over.mk (spMap φ) ⟶ G).left V f * D f' + valAt' (1 : Over.mk (spMap φ) ⟶ G).left V f' * D f) →
    ∃! c : Fin g → ℂ, ∀ f, D f = ∑ a, c a * TrivSqZeroExt.snd (valR (spMap (dualMap φ) ≫ (M.pt (Pi.single a 1)).left) V f) := by
  intro R _ G _ g M φ hs V hV h1 D hc hD
  have : Smooth G.hom := hs
  let G' := (Over.pullback (spMap φ)).obj G
  let F : G'.left ⟶ G.left := pullback.fst G.hom (spMap φ)
  have hG : IsGrpPullback G' G (spMap φ) F := isGrpPullback_pullback G (spMap φ)
  have hS : Smooth G'.hom := show Smooth (pullback.snd G.hom _) from inferInstance
  let u : Fin g → (epsR R ⟶ G) := fun a => frv M (Pi.single a 1)
  have hu : IsLieBasis u := isLieBasis_frv M
  have hw : ∀ a, (spMap (Chart.dualMapR φ) ≫ (u a).left) ≫ G.hom =
      spMap (algebraMap ℂ (DualNumber ℂ)) ≫ spMap φ := fun a => by
    rw [frv_left]
    exact (tan_over M φ _).trans (by simp [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
  let u' : Fin g → (epsR ℂ ⟶ G') := fun a => Over.homMk (pullback.lift _ _ (hw a)) (pullback.lift_snd _ _ _)
  have hu' : IsLieBasis u' := Chart.frameLieBC G hu φ hG fun i => pullback.lift_fst _ _ _
  obtain ⟨x, hx, hxv⟩ := Chart.chart_of_basis hu'
  let ξ : Sp (J1 g) ⟶ G.left := (x 1).left ≫ F
  have hη : (η[G']).left ≫ F = (1 : Over.mk (spMap φ) ⟶ G).left := eta_pull G φ
  have hleft : ∀ c : Fin g → ℂ, (Chart.spMap (Chart.dualLift c) ≫ x 1).left ≫ F = spMap (dl c) ≫ ξ := by
    intro c
    rw [Over.comp_left, Chart.spMap_left, Category.assoc]
    rfl
  have hξ : spMap (Chart.jetAug ℂ (Fin g) 1 : J1 g →+* ℂ) ≫ ξ = (1 : Over.mk (spMap φ) ⟶ G).left := by
    have h := congrArg (fun q => q.left) (Chart.spMap_jetAug_alt hx 1)
    simp only [Over.comp_left, Chart.spMap_left, Chart.one_left'] at h
    rw [← hη, ← Category.assoc, show spMap (Chart.jetAug ℂ (Fin g) 1 : J1 g →+* ℂ) ≫ (x 1).left = _ from h]
    simp
  have ht : ∀ a, spMap (dualMap φ) ≫ (M.pt (Pi.single a 1)).left = spMap (dl (Pi.single a 1)) ≫ ξ := by
    intro a
    rw [← hleft, ← hxv a, ← frv_left]
    exact (pullback.lift_fst _ _ (hw a)).symm
  simp only [ht]
  obtain ⟨y, hy, hyf, hyv⟩ := exists_dual_pt hV h1 D (by simpa using hc 1) hD
  have hyo : y ≫ G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ spMap φ := by
    have e := GlobalTheory.TangentOrigin.eq_spMap_of_evalPt (y ≫ G.hom) ((algebraMap ℂ (DualNumber ℂ)).comp φ) (fun a => by
      rw [← GlobalTheory.TangentOrigin.evalPt_constFn G.hom y V hy a]
      have h := hyv (cst G.hom V a)
      rw [valR_eq y V hy, val_cst V _ h1 a, hc a] at h
      refine h.trans ?_
      simp [TrivSqZeroExt.algebraMap_eq_inl'])
    rw [e]
    simp [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let w : epsR ℂ ⟶ G' := Over.homMk (pullback.lift y _ hyo) (pullback.lift_snd _ _ _)
  have hwt : Chart.IsTan w := by
    apply (Chart.isTan_iff w).2
    show spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ w.left = (η[G']).left
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc]
      refine ((congrArg _ (pullback.lift_fst _ _ hyo)).trans hyf).trans hη.symm
    · rw [Category.assoc]
      refine (congrArg _ (pullback.lift_snd _ _ hyo)).trans ?_
      have e := Over.w (η[G'])
      refine Eq.trans ?_ e.symm
      simp [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨c, hcw, -⟩ := Chart.exists_coord hx w hwt
  have hyc : y = spMap (dl c) ≫ ξ := by
    rw [← hleft, ← hcw]
    exact (pullback.lift_fst _ _ hyo).symm
  refine ⟨c, fun f => ?_, fun c' hc' => ?_⟩
  · rw [← snd_val_jet hξ h1, ← hyc, hyv]
    simp
  · have e1 := jet_inj hξ hV h1 (c := c) (c' := c') fun f => by
      rw [← hc' f, ← snd_val_jet hξ h1, ← hyc, hyv]
      simp
    have e2 : Chart.spMap (Chart.dualLift c) ≫ x 1 = Chart.spMap (Chart.dualLift c') ≫ x 1 := by
      refine Over.OverMorphism.ext (pullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
      exact (hleft c).trans (e1.trans (hleft c').symm)
    exact ((Chart.exists_coord hx _ (Chart.isTan_dualLift hx c)).unique rfl e2).symm
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
