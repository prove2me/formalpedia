-- Prove2me | solution 1 for GlobalTheory.ZH.PolAgree.lbIso_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:06:33.204332+00:00
-- url     : https://prove2.me/submissions/244a2c4a-25b2-4b5a-add3-2a4500a2cfd1

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsChartUnit
import Definitions.hex_5f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleTrivialIsoDescendField
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_bd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlatStatement
import Definitions.hex_57.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoPullOfHomPreservingCoordinates
import Theorems.hex_30.hex_d4.Thm_GlobalTheory_ZH_PolAgree_gs_comp
import Theorems.hex_d8.hex_2b.Thm_GlobalTheory_ZH_PolAgree_crd_pull
import Theorems.hex_4a.hex_d7.Thm_GlobalTheory_ZH_PolAgree_mulA_comp
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_T_lbIso_of_associated_germs_flat
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_ZH_CrdIso_exists_chart_unit
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PolAgree
open FieldDescentGen
namespace GlobalTheory.ZH.PolAgree
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] [IsAlgClosed K] (P P' : Out.PolAV (Sp K)) (N m : ℕ) (J : Type) (s : J → (lbPow P.L N).Sec) (s' : J → (lbPow P'.L N).Sec) (a : J) (θ : (lbPow P.L 1).Sec) (θ' : (lbPow P'.L 1).Sec) (φ : P.A ⟶ P'.A), 1 ≤ m → IsMonHom φ → ⨆ j, Out.nonzeroLocus (s j) = ⊤ → (∀ (F : Type) [Field F] (y : Sp F ⟶ P.A.left) (v : J → F), Crd (lbPow P.L N) s y v → Crd (lbPow P'.L N) s' (y ≫ φ.left) v) → (∃ l, θ.f l ≠ 0) → (∀ (y : P.A.left) k l, y ∈ (lbPow P.L N).U k → (Out.mulA P.A m).left y ∈ (lbPow P.L 1).U l → Associated (gs (𝟙 P.A.left) y ((lbPow P.L N).U k) ((s a).f k)) (gs (Out.mulA P.A m).left y ((lbPow P.L 1).U l) ((θ).f l))) → (∀ (y : P'.A.left) k l, y ∈ (lbPow P'.L N).U k → (Out.mulA P'.A m).left y ∈ (lbPow P'.L 1).U l → Associated (gs (𝟙 P'.A.left) y ((lbPow P'.L N).U k) ((s' a).f k)) (gs (Out.mulA P'.A m).left y ((lbPow P'.L 1).U l) ((θ').f l))) → LBIso (P'.L.pull φ.left) P.L := by
  intro h K _ _ P P' N m J s s' a θ θ' φ hm hφ hs hcrd hθ hP hP'
  have := polAV_isIntegral_of_isAlgClosed K P
  have hL := P.isLB
  have hL' := P'.isLB
  have hN : (lbPow P.L N).IsLB := LB.isLB_linComb hL _ _
  have hN' : (lbPow P'.L N).IsLB := LB.isLB_linComb hL' _ _
  have h1 : (lbPow P.L 1).IsLB := LB.isLB_linComb hL _ _
  have h1' : (lbPow P'.L 1).IsLB := LB.isLB_linComb hL' _ _
  have hmul := h.mulN _ P m hm
  have hfl : Flat (Out.mulA P.A m).left := hmul.2.1
  have hsu : Surjective (Out.mulA P.A m).left := hmul.2.2.1
  have hc : (Out.mulA P.A m).left ≫ φ.left = φ.left ≫ (Out.mulA P'.A m).left := by
    rw [← Over.comp_left, mulA_comp, Over.comp_left]
  have hw := CrdIso.exists_chart_unit (H := lbPow P.L N) (H' := (lbPow P'.L N).pull φ.left) (s := s)
    (s' := fun j => secPull _ φ.left (s' j)) hs (fun F _ y v hv => crd_pull _ _ _ _ _ (hcrd F y v hv))
  have key : LBIso (lbPow P.L 1) ((lbPow P'.L 1).pull φ.left) := by
    refine GlobalTheory.T.lbIso_of_associated_germs_flat _ _ (Out.mulA P.A m).left _ _ θ (secPull _ φ.left θ') h1 (pull_isLB h1' _) hθ fun y => ?_
    obtain ⟨k, hk⟩ := exists_chart hN y
    obtain ⟨k', hk'⟩ := exists_chart hN' (φ.left y)
    obtain ⟨l, hl⟩ := exists_chart h1 ((Out.mulA P.A m).left y)
    obtain ⟨l', hl'⟩ := exists_chart h1' (φ.left ((Out.mulA P.A m).left y))
    have hl'' : (Out.mulA P'.A m).left (φ.left y) ∈ (lbPow P'.L 1).U l' := by
      rw [← Scheme.Hom.comp_apply, ← hc]; exact hl'
    have hlp : (Out.mulA P.A m).left y ∈ ((lbPow P'.L 1).pull φ.left).U (fun _ => l') := mem_pull.2 hl'
    have hkp : y ∈ ((lbPow P'.L N).pull φ.left).U (fun _ => k') := mem_pull.2 hk'
    refine ⟨l, fun _ => l', hl, hlp, ?_⟩
    have e1 : gs (Out.mulA P.A m).left y _ ((secPull _ φ.left θ').f (fun _ => l')) =
        (φ.left.stalkMap y).hom (gs (Out.mulA P'.A m).left (φ.left y) _ (θ'.f l')) := by
      rw [← gs_comp _ _ _ _ hl'', ← hc]
      exact gs_appLE _ _ _ _ _ _ hlp _
    have e2 : gs (𝟙 P.A.left) y _ ((secPull _ φ.left (s' a)).f (fun _ => k')) =
        (φ.left.stalkMap y).hom (gs (𝟙 P'.A.left) (φ.left y) _ ((s' a).f k')) := by
      rw [← gs_stalkMap _ _ _ hk']
      exact (gs_appLE _ _ _ _ _ _ hkp _).trans (by rw [Category.id_comp])
    obtain ⟨w, hw⟩ := hw k (fun _ => k')
    have hx : (𝟙 P.A.left : _ ⟶ _) y ∈ ((lbPow P'.L N).pull φ.left).U (fun _ => k') ⊓ (lbPow P.L N).U k :=
      ⟨hkp, hk⟩
    have e := congrArg (gs (𝟙 P.A.left) y _) (hw a)
    rw [gs_mul _ _ _ hx, gs_res _ _ _ hx, gs_res _ _ _ hx, gs_unit _ _ _ hx, e2] at e
    have a1 := (hP' (φ.left y) k' l' hk' hl'').map (φ.left.stalkMap y).hom
    rw [e1]
    refine (hP y k l hk hl).symm.trans (Associated.trans ?_ a1)
    exact ⟨_, (_root_.mul_comm _ _).trans e.symm⟩
  have e := (CechPic.cls_eq_iff h1 (pull_isLB h1' _)).2 key
  rw [CechPic.cls_lbPow hL, CechPic.cls_pull h1', CechPic.cls_lbPow hL', one_smul, one_smul] at e
  rw [← CechPic.cls_eq_iff (pull_isLB hL' _) hL, CechPic.cls_pull hL', e]
end GlobalTheory.ZH.PolAgree
