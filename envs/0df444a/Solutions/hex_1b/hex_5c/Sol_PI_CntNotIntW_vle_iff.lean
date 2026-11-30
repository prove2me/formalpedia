-- Prove2me | solution 1 for PI.CntNotIntW.vle_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:10:46.114151+00:00
-- url     : https://prove2.me/submissions/953bf75e-3630-4ac5-baea-c87fcf53464a

import Mathlib
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Definitions.hex_ae.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_ValOneOfNotMem
import Definitions.hex_d5.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace PI.CntNotIntW
theorem _root_.solution (p : PlF D) (x y : D.host.F) :
    valuation (D.s.atP p).Fp ((D.s.atP p).ιF x) ≤ valuation (D.s.atP p).Fp ((D.s.atP p).ιF y) ↔
      p.valuation D.host.F x ≤ p.valuation D.host.F y := by
  rw [← (D.s.atP p).val x y]
  exact (Valuation.Compatible.vle_iff_le (v := valuation (D.s.atP p).Fp) _ _).symm
end PI.CntNotIntW
