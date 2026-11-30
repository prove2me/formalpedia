-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.Hpk_we
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:34.826878+00:00
-- url     : https://prove2.me/submissions/79d299db-3977-4edc-8b8f-c769451ce989

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_d2.hex_a1.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_apply
import Theorems.hex_46.hex_3b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_wI
import Theorems.hex_89.hex_2b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_ne_wI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (j : Fin (k + 1)) (b : Fin r) : Hpk k r (wI k r j) (eI k r b) = 0 := by
  simp [Hpk_apply, piI_wI, eI_ne_wI]
end PI.UnitaryGroupMassFormula.DLm.NBk
