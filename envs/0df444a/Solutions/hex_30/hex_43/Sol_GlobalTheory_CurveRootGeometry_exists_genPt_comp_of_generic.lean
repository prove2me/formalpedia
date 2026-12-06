-- Prove2me | solution 1 for GlobalTheory.CurveRootGeometry.exists_genPt_comp_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:54:45.587581+00:00
-- url     : https://prove2.me/submissions/5f910129-a0e8-4f15-907d-f1a9793029d0

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjOfIsGrpPullback
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericPullback
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CurveRootGeometry
namespace GlobalTheory.CurveRootGeometry
theorem _root_.solution {C C' : Scheme.{0}} [IsIntegral C] [IsIntegral C'] (π : C' ⟶ C)
    (h : π (genericPoint C') = genericPoint C) :
    ∃ f : Sp C'.functionField ⟶ Sp C.functionField, f ≫ genPt C = genPt C' ≫ π := by
  have key : ∀ y : C, π (genericPoint C') = y →
      ∃ f : Spec (C'.presheaf.stalk (genericPoint C')) ⟶ Spec (C.presheaf.stalk y),
        f ≫ C.fromSpecStalk y = C'.fromSpecStalk (genericPoint C') ≫ π := by
    rintro y rfl
    exact ⟨Spec.map (π.stalkMap _), Scheme.SpecMap_stalkMap_fromSpecStalk π⟩
  exact key _ h
end GlobalTheory.CurveRootGeometry
