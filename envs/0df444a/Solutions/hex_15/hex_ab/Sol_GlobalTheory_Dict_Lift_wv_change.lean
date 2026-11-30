-- Prove2me | solution 1 for GlobalTheory.Dict.Lift.wv_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:18:26.840185+00:00
-- url     : https://prove2.me/submissions/c0d2897f-20f1-47bf-b698-2f9d3a7b452a

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftOfProjective
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_Dict_Lift_val_res
import Theorems.hex_f8.hex_77.Thm_GlobalTheory_Dict_Lift_mem_wchart
import Theorems.hex_91.hex_c5.Thm_GlobalTheory_Dict_Lift_val_pull_g
import Theorems.hex_f2.hex_7e.Thm_GlobalTheory_Dict_Lift_mem_both
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_25.hex_91.Thm_P2M_GlobalTheory_valAt__units_inv_d8876f25a60d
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Lift
variable {X Y : Scheme.{0}}
namespace GlobalTheory.Dict.Lift
theorem _root_.solution {L : LB X} {L' : LB Y} {φ : Y ⟶ X} {w : LB.Iso L' (L.pull φ)} (hw : w.IsGen) {x : Sp ℂ ⟶ Y}
    {a b : L.ι} {j k : L'.ι} (ha : ⊤ ≤ (x ≫ φ) ⁻¹ᵁ L.U a) (hb : ⊤ ≤ (x ≫ φ) ⁻¹ᵁ L.U b)
    (hj : ⊤ ≤ x ⁻¹ᵁ L'.U j) (hk : ⊤ ≤ x ⁻¹ᵁ L'.U k) :
    wv w x a j = valAt' (x ≫ φ) (L.U a ⊓ L.U b) (L.g a b).val *
      (valAt' x (L'.U j ⊓ L'.U k) (L'.g j k).val)⁻¹ * wv w x b k := by
  have h : ⊤ ≤ x ⁻¹ᵁ (((L.pull φ).U (fun _ => a) ⊓ L'.U j) ⊓ ((L.pull φ).U (fun _ => b) ⊓ L'.U k)) :=
    (top_le_preimage_inf _ _ _).2 ⟨mem_both ha hj, mem_both hb hk⟩
  have e := congrArg (fun u => valAt' x _ (Units.val u)) (hw (fun _ => a, j) (fun _ => b, k))
  refine ((val_res x _ _ h).symm.trans e).trans ?_
  refine (valAt'_mul x _ _ _).trans (congrArg₂ (· * ·) ?_ (val_res x _ _ h))
  refine (valAt'_mul x _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine (val_res x _ _ h).trans (val_pull_g x L φ a b ?_)
    exact (top_le_preimage_inf _ _ _).2 ⟨(mem_wchart x L _ _).2 fun _ => ha, (mem_wchart x L _ _).2 fun _ => hb⟩
  · exact (valAt'_units_inv x h _).trans (congrArg (·⁻¹) (val_res x _ _ h))
end GlobalTheory.Dict.Lift
