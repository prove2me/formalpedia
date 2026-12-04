-- Prove2me | solution 1 for GlobalTheory.ConstLie.exists_tr_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:40:36.068354+00:00
-- url     : https://prove2.me/submissions/08fb5e91-8b0d-4811-89df-e537141c50f4

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_60.hex_36.Thm_GlobalTheory_ConstPoint_th_pushPt
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel GlobalTheory.ConstFam
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {f : R₀ →+* R} {φ : D.P.A.left ⟶ D₀.P.A.left}
variable {w : LB.Iso D.P.L (D₀.P.L.pull φ)}
namespace GlobalTheory.ConstLie
theorem _root_.solution (hG : GlobalFnsSt) (gp : IsGrpPullback D.P.A D₀.P.A (spMap f) φ) (hw : w.IsGen)
    (e : D₀.X ≃+ D.X) (hc : ∀ y, (D.c (e y)).left ≫ φ = spMap f ≫ (D₀.c y).left) {T : Over (Sp R)}
    (s₀ : T.left ⟶ Sp R₀) (hs : s₀ = T.hom ≫ spMap f) (g : GtPt D T) :
    ∃ g₀ : GtPt D₀ (Over.mk s₀), Tr w e (𝟙 T.left) g g₀ := by
  subst hs
  have hcP : ∀ y, pushPt gp.1.w (cP D T (e y)) = cP D₀ _ y := fun y => Over.OverMorphism.ext (by
    show (T.hom ≫ (D.c (e y)).left) ≫ φ = (T.hom ≫ spMap f) ≫ (D₀.c y).left
    rw [Category.assoc, hc, Category.assoc])
  have hψ : ∀ y k, DegPre.gtφT D T g.b (e y) k ≫ φ =
      DegPre.gtφT D₀ (Over.mk (T.hom ≫ spMap f)) (pushPt gp.1.w g.b) y k := fun y k => by
    fin_cases k
    · refine congrArg (fun q => q.left) ((map_mul (pushHom gp T) (cP D T (e y)) g.b).trans ?_)
      exact congrArg (· * pushPt gp.1.w g.b) (hcP y)
    · exact congrArg (fun q => q.left) (hcP y)
    · rfl
    · exact congrArg (fun q => q.left) (map_one (pushHom gp T))
  choose t ht vt using fun y => exists_up ((isGen_iff w).1 hw) D₀.P.isLB D.P.isLB (g.s (e y)) (g.isGen _)
  have vt₁ : ∀ y (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J', Good D₀.P.L z J → Good D.P.L z J' →
      val (t y) r z J = (∏ k, wVal w z J J' (r ≫ DegPre.gtφT D T g.b (e y) k) ^ DegPre.gtε k) *
        val (g.s (e y)) r z J' := fun y Z r z J J' hJ hJ' => by
    rw [val_of (t y) r z J (fun k => J ((r ≫ DegPre.gtφT D T g.b (e y) k) ≫ φ)) (fun k => by rw [Category.assoc])]
    exact vt y Z r z _ _ (Set.mem_iInter.2 fun k => hJ ((r ≫ DegPre.gtφT D T g.b (e y) k) ≫ φ)) (hJ'.mem _ r)
  have vt' : ∀ y (z : T.left) J J', Good D₀.P.L z J → Good D.P.L z J' → val (t y) (𝟙 _) z J =
      (wVal w z J J' (cP D T (e y) * g.b).left)⁻¹ * wVal w z J J' (cP D T (e y)).left *
        wVal w z J J' g.b.left * (wVal w z J J' (1 : T ⟶ D.P.A).left)⁻¹ *
        cv g (e y) z J' := fun y z J J' hJ hJ' => by
    have v := vt₁ y _ (𝟙 _) z J J' hJ hJ'
    simp only [Category.id_comp] at v
    exact v.trans (congrArg (· * _) (prod_pt g.b (e y) (wVal w z J J')))
  obtain ⟨g₀, hb, hv⟩ := exists_pt (D := D₀) (T := Over.mk (T.hom ≫ spMap f)) (pushPt gp.1.w g.b) t ht
    (fun y U _ h => Finset.prod_congr rfl fun k _ => congrArg (fun q => h q ^ DegPre.gtε k) (hψ y k))
    (fun z J hJ => by
      obtain ⟨J', hJ'⟩ := exists_good' D.P.isLB z
      refine (vt' 0 z J J' hJ hJ').trans ?_
      rw [map_zero, cv_zero g hJ', cPoint_zero, _root_.one_mul]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_one]
      abel)
    (fun y y' z J hJ => by
      obtain ⟨J', hJ'⟩ := exists_good' D.P.isLB z
      have e₁ := congrArg Additive.ofMul (cv_add g hJ' (e y) (e y'))
      have c := ConstPoint.th_pushPt hG gp ((isGen_iff w).1 hw) (T' := T) hJ hJ' (cP D T (e y)) (cP D T (e y')) g.b
      rw [hcP, hcP] at c
      refine (congrArg₂ (fun a b : (T.left.presheaf.stalk z)ˣ => a * b) (vt' _ z J J' hJ hJ') c).trans
        (Eq.trans ?_ (congrArg₂ (· * ·) (vt' _ z J J' hJ hJ') (vt' _ z J J' hJ hJ')).symm)
      rw [map_add, cPoint_add]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv] at e₁ ⊢
      linear_combination (norm := abel) e₁)
  refine ⟨g₀, fun x => ⟨fun k => ?_, fun Z r z J J' hJ hJ' => ?_⟩⟩
  · rw [hb]; exact (hψ x k).trans (Category.id_comp _).symm
  · exact (congrArg (fun q => val (g₀.s x) q z J) (Category.comp_id r)).trans
      ((hv x Z r z J hJ).trans (vt₁ x Z r z J J' hJ hJ'))
end GlobalTheory.ConstLie
