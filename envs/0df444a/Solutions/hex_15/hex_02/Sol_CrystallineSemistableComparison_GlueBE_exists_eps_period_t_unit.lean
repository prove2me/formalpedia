-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueBE.exists_eps_period_t_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:08:52.994893+00:00
-- url     : https://prove2.me/submissions/1c4ec7a2-906c-4e5c-87ff-32912a172744

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Definitions.hex_6c.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ExistsEpsPeriodTUnit
import Theorems.hex_7c.hex_2d.Thm_P2M_CrystallineSemistableComparison_GlueBE_eps___8cca67b8f461
import Theorems.hex_d8.hex_b5.Thm_GroundTheory_PAdicHodge_ACris_exists_periodT_eq_mu_mul_unit
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueBE
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.GlueBE
theorem _root_.solution (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : ∃ ε : B.Eps l, ∃ u : (per l K).A, IsUnit u ∧ (per l K).t = (show (per l K).A from ε.μ) * u := by
  obtain ⟨u, hu, e⟩ := ACris.exists_periodT_eq_mu_mul_unit (K := ℂ_[l]) (p := l) (untilt_epsilon (p := l))
    untilt_frobeniusEquiv_symm_epsilon_ne_one
  exact ⟨eps l, u, hu, by rw [eps_μ]; exact e⟩
end CrystallineSemistableComparison.GlueBE
