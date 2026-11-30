-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.ExpandW.expand_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:51.528361+00:00
-- url     : https://prove2.me/submissions/2d28c82a-f95a-4ae1-8f14-1f4d672b6977

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_7e.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_OrthogonalSplitPolarizationVanishes
import Definitions.hex_31.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Expand
import Theorems.hex_46.hex_45.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_ph_pt_sum
import Theorems.hex_01.hex_f1.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_rhsBy_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram PI.UnitaryGroupMassFormula.PhGram.ExpandW
open PI.FglGram PI.UnitaryGroupMassFormula.PhGram
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]} {σ : Type}
namespace PI.UnitaryGroupMassFormula.PhGram.ExpandW
theorem _root_.solution (hGA : GoodAdd) (hBS : BiaddSub) : Expand := by
  intro p _ l ex ph S H σ m a ha
  rw [← rhsBy_eq]
  exact ph_pt_sum hGA hBS H a ha
end PI.UnitaryGroupMassFormula.PhGram.ExpandW
