-- Prove2me | solution 1 for PI.GTNum.interlacing_defect_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T05:15:47.909148+00:00
-- url     : https://prove2.me/submissions/2cab5338-d04d-4cf7-99bf-6f03726805ee

import Mathlib
import Definitions.hex_ca.hex_b8.Def_Formalism_PeriodIntegrals_GTDefs
import Definitions.hex_1e.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinTopCoefficient_CardEraseIccMin
import Definitions.hex_8a.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinTopCoefficient_InterlacingDefectEqCard
import Theorems.hex_9c.hex_92.Thm_PI_GTNum_interlacing_defect_eq_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GTNum
open Formalism.BasicNotions PI Finset
variable {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n)
namespace PI.GTNum
theorem _root_.solution (hI : Interlace h lam sg) : 0 ≤ D1 h lam sg := by
  rw [interlacing_defect_eq_card h lam sg hI]
  exact Nat.cast_nonneg _
end PI.GTNum
