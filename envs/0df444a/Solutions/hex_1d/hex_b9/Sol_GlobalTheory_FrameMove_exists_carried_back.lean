-- Prove2me | solution 1 for GlobalTheory.FrameMove.exists_carried_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:59.199033+00:00
-- url     : https://prove2.me/submissions/6900a709-25a4-45bf-8df2-c32e3fa8f215

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_CarriedGeneratorUnique
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Theorems.hex_32.hex_e3.Thm_GlobalTheory_FrameMove_exists_carry
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'}
variable {F : X' ⟶ X} {p : Y ⟶ X} {p' : Y' ⟶ X'} {pm : Y' ⟶ Y}
namespace GlobalTheory.FrameMove
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {w : LB.Iso L' (L.pull F)} (hw : PGen w)
    (h : pm ≫ p = p' ≫ F) (σ : LB.Sec (pullOne L p)) : ∃ t : LB.Sec (pullOne L' p'), Carried w pm t σ := by
  have e : ∀ y, p (pm y) = F (p' y) := fun y => congrArg (fun g => g y) h
  have le : ∀ i j, p' ⁻¹ᵁ L'.U i ⊓ pm ⁻¹ᵁ p ⁻¹ᵁ L.U j ≤ p' ⁻¹ᵁ ((L.pull F).U (fun _ => j) ⊓ L'.U i) :=
    fun i j y hy => ⟨mem_pull.2 (e y ▸ hy.2), hy.1⟩
  have k : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) i j, p' (r z) ∈ L'.U i → p (pm (r z)) ∈ L.U j →
      gm r z _ (res (le i j) (pullU p' _ (w.s (fun _ => j, i))))⁻¹ = (gw w (r ≫ p') z j i)⁻¹ :=
    fun Z r z i j hi hj => (map_inv _ _).trans (congrArg (·⁻¹)
      ((gm_res r z (le i j) ⟨hi, hj⟩ _).trans (gm_pull r p' z _ (le i j ⟨hi, hj⟩) _)))
  obtain ⟨t, ht⟩ := exists_carry hL' hL p' p pm (fun i j => (res (le i j) (pullU p' _ (w.s (fun _ => j, i))))⁻¹)
    (fun y i i' j j' hi hi' hj hj' => by
      rw [k _ _ y i j hi hj, k _ _ y i' j' hi' hj', Category.id_comp, h,
        hw _ p' y j j' i i' (e y ▸ hj) (e y ▸ hj') hi hi', mul_inv, mul_inv, inv_inv, _root_.mul_comm (_ : (Y'.presheaf.stalk y)ˣ)⁻¹]) σ
  refine ⟨t, fun Z r z j i hj hi => ?_⟩
  rw [ht Z r z i j hi ((e _).symm ▸ hj), k Z r z i j hi ((e _).symm ▸ hj), Units.mul_inv_cancel_left]
end GlobalTheory.FrameMove
