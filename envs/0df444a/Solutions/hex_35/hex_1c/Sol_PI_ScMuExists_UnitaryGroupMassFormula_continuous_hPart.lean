-- Prove2me | solution 1 for PI.ScMuExists.UnitaryGroupMassFormula.continuous_hPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T10:31:35.91104+00:00
-- url     : https://prove2.me/submissions/159ef800-6d0a-44ad-9858-15823c7fdfca

import Mathlib
import Definitions.hex_49.hex_a4.Def_Formalism_PeriodIntegrals_ScMuExists
import Definitions.hex_ed.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstDecomp
import Definitions.hex_b4.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ContinuousUMatApply
import Definitions.hex_0b.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_HJMulVecGen
import Definitions.hex_16.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ContinuousHPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.ScMuExists PI.ScMuExists.UnitaryGroupMassFormula
variable {n r : ℕ} (ε : Fin n → Bool)
variable {ε}
variable {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ}
namespace PI.ScMuExists.UnitaryGroupMassFormula
theorem _root_.solution (ε : Fin n → Bool) (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ) :
    Continuous (hPart ε e f z) := by
  unfold hPart
  fun_prop
end PI.ScMuExists.UnitaryGroupMassFormula
