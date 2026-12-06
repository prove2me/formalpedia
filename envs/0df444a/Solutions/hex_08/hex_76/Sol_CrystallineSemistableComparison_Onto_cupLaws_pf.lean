-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.cupLaws_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:45:25.48161+00:00
-- url     : https://prove2.me/submissions/9abdf862-6ddb-4e8b-99cc-8f4d873bea38

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_48.hex_a0.Thm_CrystallineSemistableComparison_Onto_RCupLaws_hdg_comm
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_86.hex_55.Thm_CrystallineSemistableComparison_HT_kForm
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_5d.hex_5e.Thm_GlobalTheory_CatH_Mor_pull_cup
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_LogCris_Mor_pull_cup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison.Onto.RCupLaws
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : CrystallineSemistableComparison.Onto.CupLaws := by
  intro K _ X q
  have F := CrystallineSemistableComparison.HT.kForm
  refine ⟨fun ha h => F.bilin q ha h, fun h₁ h₂ h₃ h₄ g₁ g₂ g₃ g₄ x y z => F.assoc q h₁ h₂ h₃ h₄ g₁ g₂ g₃ g₄ x y z,
    fun ha ha' h h' x y => hdg_comm q ha ha' h h' x y, fun x => (F.one_cup q _ _ x).1,
    fun Y p u hu _ _ _ _ _ _ ha h x y => F.pull_cup u hu ha h x y, fun a n x => F.pull_id q (𝟙 X) _ rfl a n x,
    fun Y Y' p p' u hu v hv w hw e a n x => ?_⟩
  subst e
  exact (F.pull_comp v hv u hu hw a n x).symm
end CrystallineSemistableComparison.Onto
