-- Prove2me | solution 1 for GlobalTheory.EndCalc.end_calculus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:38.319916+00:00
-- url     : https://prove2.me/submissions/2a94519c-8c1d-4556-acbc-f467ef6e9da8

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_9e.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_CancelSecAct
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Theorems.hex_8b.hex_e6.Thm_GlobalTheory_EndCalc_congr_data
import Theorems.hex_a8.hex_38.Thm_GlobalTheory_EndCalc_add_data
import Theorems.hex_5d.hex_40.Thm_GlobalTheory_EndCalc_comp_data
import Theorems.hex_08.hex_14.Thm_GlobalTheory_EndCalc_exists_act
import Theorems.hex_54.hex_24.Thm_GlobalTheory_EndCalc_act_unique
import Theorems.hex_a3.hex_b1.Thm_GlobalTheory_EndCalc_act_isAdd
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_EndCalc_act_isTor
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_EndCalc_act_congr
import Theorems.hex_ca.hex_86.Thm_GlobalTheory_EndCalc_act_add_end
import Theorems.hex_da.hex_7c.Thm_GlobalTheory_EndCalc_act_comp_end
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.EndCalc
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.EndCalc
theorem _root_.solution : LL → AllUF fun {R} _ _ {I} {D} {A} {G} _ _ U F _ _ => ∀ E E' E'' : EndU U.toUnifPre, (∀ g : GtPtF D.toPre F, ∃! g', E.Act g g') ∧ (∀ g₁ g₂ g₃ g₁' g₂' g₃' : GtPtF D.toPre F, g₁.IsAdd g₂ g₃ → E.Act g₁ g₁' → E.Act g₂ g₂' → E.Act g₃ g₃' → g₁'.IsAdd g₂' g₃') ∧ (∀ t (g g' : GtPtF D.toPre F), IsTor t g → E.Act g g' → IsTor (t.comp (AddMonoidHom.toMultiplicative E.h)) g') ∧ (E.aG = E'.aG → E.aB = E'.aB ∧ E.h = E'.h ∧ ∀ g g' : GtPtF D.toPre F, E.Act g g' ↔ E'.Act g g') ∧ (E''.aG = E.aG * E'.aG → E''.aB = E.aB * E'.aB ∧ E''.h = E.h + E'.h ∧ ∀ g g₁ g₂ g₃ : GtPtF D.toPre F, E.Act g g₁ → E'.Act g g₂ → g₁.IsAdd g₂ g₃ → E''.Act g g₃) ∧ (E''.aG = E.aG ≫ E'.aG → E''.aB = E.aB ≫ E'.aB ∧ E''.h = E.h.comp E'.h ∧ ∀ g g₁ g₂ : GtPtF D.toPre F, E.Act g g₁ → E'.Act g₁ g₂ → E''.Act g g₂) := by
  intro hL R _ _ _ I hR D A G _ _ _ U F _ _ _ E E' E''
  have hG := hL.1.globalFns
  refine ⟨fun g => ?_, fun _ _ _ _ _ _ => act_isAdd hG, fun _ _ _ => act_isTor, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨g', hg⟩ := exists_act hG E g
    exact ⟨g', hg, fun _ h => act_unique h hg⟩
  · obtain ⟨hb, hh⟩ := congr_data hR E E' h
    exact ⟨hb, hh, fun _ _ => ⟨act_congr hG hb hh, act_congr hG hb.symm hh.symm⟩⟩
  · obtain ⟨hb, hh⟩ := add_data hR E E' E'' h
    exact ⟨hb, hh, fun _ _ _ _ => act_add_end hG hb hh⟩
  · obtain ⟨hb, hh⟩ := comp_data hR E E' E'' h
    exact ⟨hb, hh, fun _ _ _ => act_comp_end hG hb hh⟩
end GlobalTheory.EndCalc
