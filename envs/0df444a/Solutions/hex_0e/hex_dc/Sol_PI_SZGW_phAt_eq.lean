-- Prove2me | solution 1 for PI.SZGW.phAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:20:14.821643+00:00
-- url     : https://prove2.me/submissions/614f92fc-3345-45ac-a894-792eb9a726bb

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd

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
open PI PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf
variable {p : ℕ} [Fact p.Prime] {σ : Type} (l ex ph : PowerSeries ℂ_[p])
namespace PI.SZGW
theorem _root_.solution (a : MvPowerSeries σ ℂ_[p]) : PI.SplitZeroG.phAt ph a = phAt ph a := rfl
end PI.SZGW
