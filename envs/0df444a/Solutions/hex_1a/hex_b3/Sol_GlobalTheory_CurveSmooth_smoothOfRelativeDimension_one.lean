-- Prove2me | solution 1 for GlobalTheory.CurveSmooth.smoothOfRelativeDimension_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:06:23.575561+00:00
-- url     : https://prove2.me/submissions/5cc53f58-3acf-4fb8-91c9-ff972fe4ad4e

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_17.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricallyConnectedOfAlgClosedInFunctionField
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Definitions.hex_b7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSmooth
import Theorems.hex_a4.hex_2e.Thm_GlobalTheory_CurveSmooth_genericPoint_mem
import Theorems.hex_24.hex_36.Thm_GlobalTheory_CurveSmooth_chart_smooth
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_51.hex_33.Thm_GlobalTheory_PositivityModel_genericPoint_mem
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_13.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_chart_smooth
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveSmooth
namespace GlobalTheory.CurveSmooth
theorem _root_.solution : ∀ (K : Type) [Field K] [PerfectField K] (C : Scheme.{0})
    [IsIntegral C] [Algebra K Γ(C, ⊤)], LocallyOfFiniteType (strHom K C) →
    topologicalKrullDim C = 1 →
    (∀ U : C.Opens, IsAffineOpen U → Nonempty U → IsDedekindDomain Γ(C, U)) →
    SmoothOfRelativeDimension 1 (strHom K C) := by
  intro K _ _ C _ _ hft hd h
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : C, x₀ ≠ genericPoint C := by
    by_contra! hall
    haveI : Subsingleton C := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology C
    rw [hd] at h0
    exact absurd h0 (by decide)
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun U : {U : C.affineOpens // ∃ x ∈ U.1, x ≠ genericPoint C} => U.1) ?_ ?_
  · rw [eq_top_iff]
    intro y _
    obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
    by_cases hex : ∃ x ∈ U, x ≠ genericPoint C
    · exact Opens.mem_iSup.2 ⟨⟨⟨U, hU⟩, hex⟩, hy⟩
    · push_neg at hex
      obtain ⟨V, hV, hx₀V, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x₀) trivial
      rw [hex y hy]
      exact Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, x₀, hx₀V, hx₀⟩, genericPoint_mem V hx₀V⟩
  · rintro ⟨⟨U, hU⟩, x, hx, hxη⟩
    exact chart_smooth K C hft h U hU hx hxη
end GlobalTheory.CurveSmooth
