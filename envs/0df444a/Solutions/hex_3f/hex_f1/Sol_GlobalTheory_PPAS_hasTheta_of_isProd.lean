-- Prove2me | solution 1 for GlobalTheory.PPAS.hasTheta_of_isProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:16:55.521943+00:00
-- url     : https://prove2.me/submissions/8efe87e5-1c1e-483b-85bd-e3647861aad6

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_fc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitModelToPlaceModel
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaProd
import Theorems.hex_06.hex_47.Thm_GlobalTheory_PPAS_lam_add_class
import Theorems.hex_5c.hex_c8.Thm_GlobalTheory_PPAS_pull_inv_pull
import Theorems.hex_a5.hex_5d.Thm_GlobalTheory_CechPic_lam_pull
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_85.hex_e4.Thm_GlobalTheory_CechPic_sym_of_isSymmetric
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PPAS
open CechPic
namespace GlobalTheory.PPAS
theorem _root_.solution {S : Scheme.{0}} {P P₁ P₂ : PPAS S} (h : P.IsProd P₁ P₂) (h₁ : P₁.HasTheta)
    (h₂ : P₂.HasTheta) : P.HasTheta := by
  obtain ⟨π₁, π₂, m₁, m₂, -, -, hc⟩ := h
  obtain ⟨L₁, hL₁, s₁, e₁⟩ := h₁
  obtain ⟨L₂, hL₂, s₂, e₂⟩ := h₂
  obtain ⟨L, hL, hcls⟩ := cls_surj (pull π₁.left (cls L₁ hL₁) + pull π₂.left (cls L₂ hL₂))
  refine ⟨L, hL, ?_, ?_⟩
  · refine PolCompare.sym_of_isSymmetric (A := P.A) hL ((PolCompare.isSymmetric_iff_cls (A := P.A) hL).2 ?_)
    have k₁ := (PolCompare.isSymmetric_iff_cls (A := P₁.A) hL₁).1
      ((PolCompare.sym_iff (A := P₁.A) P₁.isAb hL₁).1 s₁)
    have k₂ := (PolCompare.isSymmetric_iff_cls (A := P₂.A) hL₂).1
      ((PolCompare.sym_iff (A := P₂.A) P₂.isAb hL₂).1 s₂)
    rw [hcls, map_add, pull_inv_pull π₁, pull_inv_pull π₂, sub_eq_zero.1 k₁, sub_eq_zero.1 k₂, sub_self]
  · rw [hc, e₁, e₂, hcls, pull_lam, pull_lam, tensorHom_fst, tensorHom_snd, tensorHom_fst, tensorHom_snd,
      ← lam_pull, ← lam_pull, lam_add_class]
end GlobalTheory.PPAS
