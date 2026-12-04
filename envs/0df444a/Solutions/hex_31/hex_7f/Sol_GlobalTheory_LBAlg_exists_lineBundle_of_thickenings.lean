-- Prove2me | solution 1 for GlobalTheory.LBAlg.exists_lineBundle_of_thickenings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:17:32.015695+00:00
-- url     : https://prove2.me/submissions/877184e6-7813-4f5b-837d-8527cdaa52ff

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_17.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmpleStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPull
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_ef.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomEqOfPullSections
import Definitions.hex_db.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfLeChart
import Definitions.hex_de.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompatibleSections
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_42.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLineBundleOfThickenings
import Theorems.hex_e8.hex_0f.Thm_GlobalTheory_LBAlg_lbIso_self
import Theorems.hex_e3.hex_e2.Thm_GlobalTheory_LBAlg_lbIso_tw_congr
import Theorems.hex_4a.hex_8f.Thm_GlobalTheory_LBAlg_lbIso_tw_tw
import Theorems.hex_c6.hex_cf.Thm_GlobalTheory_LBAlg_surjective_thickTrans
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_23.hex_c2.Thm_GlobalTheory_AbLaw_VeryAmplePull_veryAmpleBy_pull
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_b1.hex_d3.Thm_GlobalTheory_MapUniq_hom_eq_of_pull_sections
import Theorems.hex_34.hex_c1.Thm_GlobalTheory_MorAlg_exists_hom_of_thickenings
import Theorems.hex_3e.hex_a8.Thm_GlobalTheory_MorAlg_exists_isPull
import Theorems.hex_8a.hex_58.Thm_GlobalTheory_ProjQuot_exists_veryAmpleBy_of_ideal
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_29.hex_58.Thm_GlobalTheory_SecLifts_exists_compatible_sections
import Theorems.hex_72.hex_d2.Thm_GlobalTheory_SecPullIso_section_pull
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_88.hex_35.Thm_GlobalTheory_T_serre_vanishing_very_ample
import Theorems.hex_6e.hex_cf.Thm_GlobalTheory_TwistGen_twist_generated
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_a2.hex_60.Thm_GlobalTheory_exists_hom_of_veryAmpleBy
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LBAlg
variable {X Y Z : Scheme.{0}}
open GlobalTheory.MorAlg
namespace GlobalTheory.LBAlg
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (V ⧸ (IsLocalRing.maximalIdeal V) ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left), (∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans V (IsLocalRing.maximalIdeal V) e)) → ∀ (B : Over (Spec (CommRingCat.of V))) (b : ∀ e, (Y e).left ⟶ B.left), IsProjBy B.hom → Flat B.hom → (∀ e, IsPullback (b e) (Y e).hom B.hom (thick V (IsLocalRing.maximalIdeal V) e)) → (∀ e, β e ≫ b (e + 1) = b e) → ∀ (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e))), (∀ e, (N e).IsLB ∧ (v e).IsGen) → ∃ M : LB B.left, M.IsLB ∧ ∀ e, LBIso (N e) (M.pull (b e)) := by
  intro V _ _ _ _ Y β hβ B b hB hfl hb hc N v hN
  obtain ⟨H, hH, m, σ, hσ⟩ := id hB
  have hL : ∀ e, (H.pull (b e)).IsLB := fun e => pull_isLB hH _
  obtain ⟨σ₀, w₀, hw₀, c₀⟩ := exists_isPull (b 0) hH σ
  have hva : VeryAmpleBy (Y 0).hom (H.pull (b 0)) σ₀ := by
    refine GlobalTheory.AbLaw.VeryAmplePull.veryAmpleBy_pull V B.left B.hom H m σ hH hσ _
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal V ^ (0 + 1))) _ _ (b 0) (hb 0).w ?_ _ w₀ _ (hL 0) hw₀ c₀
    have e : pullback.lift (b 0) (Y 0).hom (hb 0).w = (hb 0).isoPullback.hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst]
      · rw [pullback.lift_snd, IsPullback.isoPullback_hom_snd]
    rw [e]
    infer_instance
  obtain ⟨t₁, ht₁⟩ := GlobalTheory.T.serre_vanishing_very_ample.1 _ _ _ _ _ _ (hL 0) hva (N 0) (hN 0).1
  obtain ⟨t₂, ht₂⟩ := GlobalTheory.TwistGen.twist_generated _ _ _ _ _ _ (hL 0) hva (N 0) (hN 0).1
  obtain ⟨t, h₁, h₂⟩ : ∃ t, t₁ ≤ t ∧ t₂ ≤ t := ⟨max t₁ t₂, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨n, u, hu⟩ := ht₂ t h₂
  have hT : ∀ e, (tw (N e) (H.pull (b e)) t).IsLB := fun e => isLB_tw (hN e).1 (hL e) t
  have hv' : ∀ e, LBIso (tw (N e) (H.pull (b e)) t) ((tw (N (e + 1)) (H.pull (b (e + 1))) t).pull (β e)) :=
    fun e => LBIso.trans (hT e) (isLB_tw (pull_isLB (hN (e + 1)).1 _) (hL e) t) (pull_isLB (hT (e + 1)) _)
      (lbIso_tw_congr (hL e) t ⟨v e, (hN e).2⟩)
      (LBIso.chartPull (chartPullTw (Geo.Tor.chartPullPull _ _ _ rfl)
        (chartPullSame H _ _ _ (β e) fun _ => (hc e).symm) t) (Geo.Tor.chartPullPull _ _ _ rfl) (lbIso_self (hT (e + 1))))
  choose v' hv' using hv'
  have hflY : ∀ e, Flat (Y e).hom := fun e => MorphismProperty.of_isPullback (P := @Flat) (hb e) hfl
  choose s hs0 hs using fun j => GlobalTheory.SecLifts.exists_compatible_sections V Y β hβ hflY
    (fun e => tw (N e) (H.pull (b e)) t) v' (fun e => ⟨hT e, hv' e⟩) (ht₁ t h₁) (u j)
  have hcov : ∀ e, ⨆ j, nonzeroLocus (s j e) = ⊤ := by
    intro e
    induction e with
    | zero => simpa only [hs0] using hu
    | succ e ih =>
      have hsurj : Surjective (β e) :=
        MorphismProperty.of_isPullback (P := @Surjective) (hβ e).flip (surjective_thickTrans V _ e)
      refine top_le_iff.1 fun y _ => ?_
      obtain ⟨x, rfl⟩ := hsurj.surj y
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show x ∈ ⨆ j, nonzeroLocus (s j e) by rw [ih]; trivial)
      rw [(GlobalTheory.SecPullIso.section_pull _ _ (β e) _ _ (v' e) (hT (e + 1)) (hT e) (hv' e) (s j (e + 1))).2 _
        (hs j e)] at hj
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, hj⟩
  obtain ⟨P, p, O, x, hO, hx, heq⟩ := GlobalTheory.ProjQuot.exists_veryAmpleBy_of_ideal V n ⊥ (by
    intro F hF d
    rw [Ideal.mem_bot] at hF ⊢
    rw [hF, map_zero])
  choose φ w hφ hw cw using fun e => GlobalTheory.exists_hom_of_veryAmpleBy V P p O n x hO hx (Y e).left
    ((Y e).hom ≫ thick V (IsLocalRing.maximalIdeal V) e) _ (fun j => s j e) (hT e) (hcov e) (by
      intro d F hF h0 k
      obtain ⟨i, hi⟩ := (heq d F hF).1 h0 0
      rw [Ideal.mem_bot, mul_eq_zero] at hi
      rw [hi.resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _)), map_zero])
  have hφc : ∀ e, β e ≫ φ (e + 1) = φ e := fun e => by
    obtain ⟨w₁, hw₁, c₁⟩ := IsPull.comp (s := x) (s' := fun j => s j (e + 1)) (s'' := fun j => s j e)
      hO (hT (e + 1)) (hT e) ⟨w (e + 1), hw (e + 1), cw (e + 1)⟩ ⟨v' e, hv' e, fun j => hs j e⟩
    refine GlobalTheory.MapUniq.hom_eq_of_pull_sections V P p O n x hO hx _ _ (fun j => s j e) _ _ w₁ (w e) (hT e) ?_
      hw₁ (hw e) c₁ (cw e)
    rw [Category.assoc, hφ, hφ, ← Category.assoc, (hβ e).w, Category.assoc, thickTrans_comp]
  have hi : ∀ e, (hb e).isoPullback.inv ≫ β e =
      thickMap V (IsLocalRing.maximalIdeal V) e B ≫ (hb (e + 1)).isoPullback.inv := fun e => by
    apply (hb (e + 1)).hom_ext
    · rw [Category.assoc, Category.assoc, hc, IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_inv_fst]
      exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm
    · rw [Category.assoc, Category.assoc, (hβ e).w, IsPullback.isoPullback_inv_snd_assoc,
        IsPullback.isoPullback_inv_snd]
      exact (pullback.lift_snd _ _ _).symm
  obtain ⟨g, hg⟩ := exists_hom_of_thickenings V B (Over.mk p) hB ⟨O, hO, n, x, hx⟩ hfl
    (fun e => (hb e).isoPullback.inv ≫ φ e) (fun e => by
      refine (Category.assoc _ _ _).trans ((congrArg _ (hφ e)).trans ?_)
      rw [IsPullback.isoPullback_inv_snd_assoc]
      exact pullback.condition.symm) (fun e => by
      rw [← hφc e]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ (e + 1)) (hi e).symm).trans
        (Category.assoc _ _ _)))
  let g' : B.left ⟶ P := g.left
  have hbg : ∀ e, φ e = b e ≫ g' := fun e => by
    have h : pullback.fst B.hom (thick V (IsLocalRing.maximalIdeal V) e) ≫ g' = (hb e).isoPullback.inv ≫ φ e := hg e
    rw [← (hb e).isoPullback_hom_fst, Category.assoc, h, Iso.hom_inv_id_assoc]
  have hM : (tw (O.pull g') H (-t)).IsLB := isLB_tw (pull_isLB hO _) hH _
  refine ⟨tw (O.pull g') H (-t), hM, fun e => ?_⟩
  have hO' : (tw (O.pull (φ e)) (H.pull (b e)) (-t)).IsLB := isLB_tw (pull_isLB hO _) (hL e) _
  exact LBIso.trans (hN e).1 hO' (pull_isLB hM _)
    (LBIso.trans (hN e).1 (isLB_tw (hT e) (hL e) _) hO' (lbIso_tw_tw (hN e).1 (hL e) t)
      (lbIso_tw_congr (hL e) (-t) ⟨w e, hw e⟩))
    (LBIso.chartPull (chartPullTw (chartPullSame O _ _ _ (b e) fun _ => hbg e) (Geo.Tor.chartPullPull _ _ _ rfl) (-t))
      (Geo.Tor.chartPullPull _ _ _ rfl) (lbIso_self hM))
end GlobalTheory.LBAlg
