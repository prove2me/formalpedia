-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.satOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:04:33.661268+00:00
-- url     : https://prove2.me/submissions/43b7c29f-4874-4faa-9dae-756294ec41ea

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Theorems.hex_24.hex_31.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_N
import Theorems.hex_c9.hex_b6.Thm_PI_UnitaryGroupMassFormula_GsFr_xcof_esI
import Theorems.hex_44.hex_8b.Thm_PI_UnitaryGroupMassFormula_GsFr_xcof_N

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution : SatOm := by
  intro k r z z' hk hr hz hz' y hy hG n hn n' hn'
  unfold omW
  rw [xcof_N hz hz' hn hn' y, prW_N hn (xcof_esI z z' y)]
end PI.UnitaryGroupMassFormula.GsFr
