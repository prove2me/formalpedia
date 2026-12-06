-- Prove2me | solution 1 for GlobalTheory.PolFrame.exists_frame_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:11:00.104798+00:00
-- url     : https://prove2.me/submissions/88597b67-6dc7-4f7a-96af-4244ae60c163

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianContinuousCoords
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_PolFrame_exists_chart_pt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_a4.hex_92.Thm_GlobalTheory_ArchMetricCompare_ex_add_period
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_WeilExp_le_wchart_iff
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_eb.hex_ab.Thm_P2M_GlobalTheory_ThetaGroupFrame_valAt__unit_ne_zero_1f417e79e6fc
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_02.hex_71.Thm_P2M_GlobalTheory_valAt__unit_ne_zero_54a31b83d959
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped ContDiff
open scoped CategoryTheory.Obj MonObj
open GlobalTheory GlobalTheory.PolFrame
open GlobalTheory.ArchMetricCompare (val_iso val_g_self le_pull_iff val_pull_g ex_add_period)
open GlobalTheory.WeilExp (le_wchart_iff)
variable {X Y : Scheme.{0}}
namespace GlobalTheory.PolFrame
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {N N' : LB Y} (hN : N.IsLB)
    (hN' : N'.IsLB) {w : LB.Iso N N'} (hw : w.IsGen) {c : V → (Sp ℂ ⟶ Y)} (hc : IsHolTo Set.univ c)
    (G : N.ι → V → ℂ) (h₁ : ∀ i q, ⊤ ≤ c q ⁻¹ᵁ N.U i → ContinuousAt (G i) q)
    (h₂ : ∀ i q, ⊤ ≤ c q ⁻¹ᵁ N.U i → G i q ≠ 0)
    (h₃ : ∀ i j q, ⊤ ≤ c q ⁻¹ᵁ (N.U i ⊓ N.U j) → G i q = valAt' (c q) (N.U i ⊓ N.U j) (N.g i j).val * G j q) :
    ∃ F : N'.ι → V → ℂ, (∀ j q, ⊤ ≤ c q ⁻¹ᵁ N'.U j → ContinuousAt (F j) q) ∧
      (∀ j q, ⊤ ≤ c q ⁻¹ᵁ N'.U j → F j q ≠ 0) ∧
      (∀ j j' q, ⊤ ≤ c q ⁻¹ᵁ (N'.U j ⊓ N'.U j') →
        F j q = valAt' (c q) (N'.U j ⊓ N'.U j') (N'.g j j').val * F j' q) ∧
      ∀ j i q, ⊤ ≤ c q ⁻¹ᵁ N'.U j → ⊤ ≤ c q ⁻¹ᵁ N.U i →
        F j q = valAt' (c q) (N'.U j ⊓ N.U i) (w.s (j, i)).val * G i q := by
  choose a ha using fun q => exists_chart_pt hN (c q)
  have key : ∀ j i q, ⊤ ≤ c q ⁻¹ᵁ N'.U j → ⊤ ≤ c q ⁻¹ᵁ N.U i →
      valAt' (c q) (N'.U j ⊓ N.U (a q)) (w.s (j, a q)).val * G (a q) q =
        valAt' (c q) (N'.U j ⊓ N.U i) (w.s (j, i)).val * G i q := fun j i q hj hi => by
    have hm := (top_le_preimage_inf _ _ _).2 ⟨hi, ha q⟩
    have := valAt'_unit_ne_zero _ hm (N.g i (a q))
    rw [val_iso hw _ j j i (a q) hj hj hi (ha q), val_g_self hN' _ j hj, h₃ i (a q) q hm]
    field_simp
  refine ⟨fun j q => valAt' (c q) (N'.U j ⊓ N.U (a q)) (w.s (j, a q)).val * G (a q) q, fun j q hj => ?_,
    fun j q hj => ?_, fun j j' q hq => ?_, key⟩
  · have H := hc (N'.U j ⊓ N.U (a q)) (w.s (j, a q)).val
    have hn := H.1.mem_nhds (x := q) ⟨trivial, (top_le_preimage_inf _ _ _).2 ⟨hj, ha q⟩⟩
    refine ((H.2.differentiableAt hn).continuousAt.mul (h₁ _ q (ha q))).congr ?_
    filter_upwards [hn] with y hy
    exact (key j (a q) y (top_le_preimage_mono _ inf_le_left hy.2) (top_le_preimage_mono _ inf_le_right hy.2)).symm
  · exact mul_ne_zero (valAt'_unit_ne_zero _ ((top_le_preimage_inf _ _ _).2 ⟨hj, ha q⟩) _) (h₂ _ q (ha q))
  · obtain ⟨hj, hj'⟩ := (top_le_preimage_inf _ _ _).1 hq
    beta_reduce
    rw [val_iso hw _ j j' (a q) (a q) hj hj' (ha q) (ha q), val_g_self hN _ _ (ha q), inv_one, _root_.mul_one,
      _root_.mul_assoc]
end GlobalTheory.PolFrame
