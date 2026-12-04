-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.dp_twAcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:13:11.04656+00:00
-- url     : https://prove2.me/submissions/1f93a64c-52d4-46d4-bfd9-cd5b3ceb49dc

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_3d.hex_4a.Thm_CrystallineSemistableComparison_PAlg_isPd_pdFil
import Theorems.hex_2b.hex_5e.Thm_CrystallineSemistableComparison_PAlg_mkAcr_surjective
import Theorems.hex_0e.hex_26.Thm_CrystallineSemistableComparison_RL_pd_mor
import Theorems.hex_14.hex_ef.Thm_CrystallineSemistableComparison_RL_pdi
import Theorems.hex_a4.hex_25.Thm_CrystallineSemistableComparison_RL_tw_fil
import Theorems.hex_7e.hex_2f.Thm_GlobalTheory_CompanionTheory_PerfFil_GradedFiltration_mkAcr_surjective
import Theorems.hex_c5.hex_ff.Thm_GlobalTheory_CompanionTheory_TwFil_tw_fil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (A : PAlg l)
variable {A} {B : PAlg l}
variable (A)
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (n : ℕ) :
    DividedPowers.IsDPMorphism ((tw σ A).pdFil n) (A.pdFil n) (twAcr σ A n) :=
  RL.pd_mor _ _ _ _ _ _ (pdOk_twId σ A).acr0 _ ((tw σ A).mkAcr_surjective n) (RL.pdi _).1 ((tw σ A).isPd_pdFil n)
    (A.isPd_pdFil n) (RL.tw_fil A σ).1 fun _ => rfl
end CrystallineSemistableComparison.PAlg
