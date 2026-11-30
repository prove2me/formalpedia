-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.hm_sub_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:30:57.939599+00:00
-- url     : https://prove2.me/submissions/789aee02-3147-45ea-891f-182e2c098c1e

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe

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
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (x y w : Fin m → ℂ) : herm H (x - y) w = herm H x w - herm H y w := by
  simp [herm, Matrix.mulVec_sub]
end PI.UnitaryGroupMassFormula.GsFr
