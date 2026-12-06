-- Prove2me | solution 1 for GlobalTheory.HodgePull.form_eq_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:05:50.419483+00:00
-- url     : https://prove2.me/submissions/7e3d6b24-ee06-452f-a51e-a2f91d5925d7

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_91.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRiemannDataPull
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_66.hex_89.Thm_GlobalTheory_Met_ext_of_exists
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_8d.hex_42.Thm_GlobalTheory_Met_form_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
noncomputable section
open GlobalTheory GlobalTheory.HodgePull
open GlobalTheory.Points GlobalTheory.HermFrame
namespace GlobalTheory.HodgePull
theorem _root_.solution {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k}
    {σ : k →+* ℂ} {π : Y ⟶ X} (hπ : π ≫ p = q) {E : X.Modules} {E' : Y.Modules} {r r' : ℕ}
    (hr : r' = r) (h : Met p σ E r) (h' : Met q σ E' r')
    (α : (Scheme.Modules.pullback π).obj E ⟶ E') [IsIso α]
    (H : ∀ z : CxPts q σ, ∃ c : Chart E r, PtsOver.map π hπ _ z ∈ ptsIn p σ c.U ∧ ∀ a b,
      h'.form (α.app _ (QCoh.pullbackSections π E (le_refl (π ⁻¹ᵁ c.U)) (c.e a)))
        (α.app _ (QCoh.pullbackSections π E (le_refl (π ⁻¹ᵁ c.U)) (c.e b))) z =
        h.form (c.e a) (c.e b) (PtsOver.map π hπ _ z))
    {U : Y.Opens} (s s' : Γ((Scheme.Modules.pullback π).obj E, U)) {z : CxPts q σ}
    (hz : z ∈ ptsIn q σ U) :
    h'.form (α.app U s) (α.app U s') z = (h.pull π hπ).form s s' z := by
  subst hr
  have key : h' = (h.pull π hπ).map (asIso α) := Met.ext_of_exists fun z => by
    obtain ⟨c, hy, e⟩ := H z
    have hz' : z ∈ ptsIn q σ ((c.pull h.isVB π).map (asIso α)).U := hy
    refine ⟨_, hz', Matrix.ext fun a b => ?_⟩
    have e₁ := ((h.pull π hπ).map_G (asIso α) (c.pull h.isVB π) hz').trans (h.pull_G π hπ c hy)
    exact ((h'.form_frame _ hz' a b).symm.trans (e a b)).trans
      ((h.form_frame c hy a b).trans (congrFun₂ e₁ a b).symm)
  rw [key]
  exact Met.form_map _ (asIso α) s s' hz
end GlobalTheory.HodgePull
