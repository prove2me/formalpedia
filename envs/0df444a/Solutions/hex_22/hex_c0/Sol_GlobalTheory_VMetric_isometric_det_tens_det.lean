-- Prove2me | solution 1 for GlobalTheory.VMetric.isometric_det_tens_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:15:22.096682+00:00
-- url     : https://prove2.me/submissions/1f0d98ef-2e0a-4925-b076-ec9f7877ce91

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_AbLaw_SecOnR_invertible
import Theorems.hex_72.hex_6f.Thm_GlobalTheory_AbLaw_SecOn_invertible
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_00.hex_e0.Thm_GlobalTheory_CurveDens_IsDens_sub
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_10.hex_b7.Thm_GlobalTheory_HermFrame_posDef_quotGram
import Theorems.hex_74.hex_0c.Thm_GlobalTheory_HermFrame_posDef_subGram
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_41.hex_88.Thm_GlobalTheory_VBExt_detUnit_sumElim
import Theorems.hex_9b.hex_6d.Thm_GlobalTheory_VBExt_exists_adaptedChart
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VMetric
namespace GlobalTheory.VMetric
theorem _root_.solution (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k)
    (S : ShortComplex X.Modules) (r s : ℕ) (h : VMetric p S.X₂ (r + s)) (H : h.IsCInf)
    (hS : S.ShortExact) (h₁ : IsVB S.X₁ r) (h₃ : IsVB S.X₃ s) (hf : IsSubbundle S.f) :
    ((VMetric.det (H.restrict hf h₁)).tens (VMetric.det (H.quot hS h₁ h₃))).Isometric (VMetric.det H) := by
  refine HermLB.isometric_of_local (J := VBExt.AdaptedChart S r s) (fun a => a.U)
    (fun x => VBExt.exists_adaptedChart hS h₁ h₃ x)
    (fun a => a.mid hS) (fun a => (a.sub, a.quot)) (fun _ => le_rfl) (fun _ => le_inf le_rfl le_rfl)
    (fun _ => 1) (fun x a a' hx hx' => ?_) (fun σ a y hy => ?_)
  · have key : gm (𝟙 X) x _ ((VMetric.det H).B.g (a.mid hS) (a'.mid hS)) =
        gm (𝟙 X) x _ (((VMetric.det (H.restrict hf h₁)).tens (VMetric.det (H.quot hS h₁ h₃))).B.g
          (a.sub, a.quot) (a'.sub, a'.quot)) :=
      ((congrArg (gm (𝟙 X) x _) (VBExt.detUnit_sumElim hS a.he a.ht a'.he a'.ht inf_le_left inf_le_right)).trans
        (map_mul _ _ _)).trans
        (CechPic.gm_tens (VB.det S.X₁ r) (VB.det S.X₃ s) (𝟙 X) x (a.sub, a.quot) (a'.sub, a'.quot)
          ⟨hx, hx⟩ ⟨hx', hx'⟩).symm
    rw [map_one, map_one, mul_one, key, mul_inv_cancel]
  · rw [CxPts.logSq_one hy, add_zero]
    change -Real.log ((h.met σ).G (a.mid hS) y).det.re =
      -Real.log (((h.met σ).restrict hf h₁).G a.sub y).det.re +
        -Real.log (((h.met σ).quot hS h₁ h₃).G a.quot y).det.re
    have hP := (h.met σ).posDef_gram_frame hS a hy
    have e₁ : ((h.met σ).restrict hf h₁).G a.sub y = subGram ((h.met σ).gram a.frame y) := rfl
    have e₂ : ((h.met σ).G (a.mid hS) y).det = ((h.met σ).gram a.frame y).det := by
      rw [(h.met σ).gram_frame hS a hy, Matrix.det_submatrix_equiv_self]
    have e₃ : ((h.met σ).gram a.frame y).det =
        (subGram ((h.met σ).gram a.frame y)).det * (quotGram ((h.met σ).gram a.frame y)).det := by
      have hA := posDef_subGram hP
      letI : Invertible ((h.met σ).gram a.frame y).toBlocks₁₁ := hA.isUnit.invertible
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks ((h.met σ).gram a.frame y)]
      rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
      rfl
    rw [e₁, (h.met σ).quot_G hS h₁ h₃ a hy, e₂, e₃]
    have hA := posDef_subGram hP
    have hQ := posDef_quotGram hP
    have i₁ : (subGram ((h.met σ).gram a.frame y)).det.im = 0 := (Complex.lt_def.1 hA.det_pos).2.symm
    rw [Complex.mul_re, i₁, zero_mul, sub_zero, Real.log_mul (det_re_pos hA).ne' (det_re_pos hQ).ne']
    ring
end GlobalTheory.VMetric
