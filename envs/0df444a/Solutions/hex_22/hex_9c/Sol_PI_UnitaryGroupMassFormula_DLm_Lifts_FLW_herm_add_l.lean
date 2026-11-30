-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Lifts.FLW.herm_add_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:20:32.385899+00:00
-- url     : https://prove2.me/submissions/15cc69a6-0c36-4c8d-84a0-e4e9660f0d5e

import Definitions.hex_02.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFramesCut
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_08.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFlWitt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Lifts
open PI.UnitaryGroupMassFormula.DLm.Lifts.FLW
variable {n : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.Lifts.FLW
theorem _root_.solution (H : Matrix (Fin n) (Fin n) ℂ) (u u' w : Fin n → ℂ) :
    herm H (u + u') w = herm H u w + herm H u' w := by
  simp [herm, Matrix.mulVec_add, dotProduct_add]
end PI.UnitaryGroupMassFormula.DLm.Lifts.FLW
