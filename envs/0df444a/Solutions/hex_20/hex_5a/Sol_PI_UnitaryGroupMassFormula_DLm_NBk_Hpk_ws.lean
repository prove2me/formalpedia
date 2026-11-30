-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.Hpk_ws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:38:03.912341+00:00
-- url     : https://prove2.me/submissions/ab3ac30f-60e3-4a7b-9990-6bb72f05ff43

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_d2.hex_a1.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_apply
import Theorems.hex_46.hex_3b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_wI
import Theorems.hex_36.hex_1f.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_wI_ne_esI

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
theorem _root_.solution (j : Fin (k + 1)) (b : Fin r) : Hpk k r (wI k r j) (esI k r b) = 0 := by
  simp [Hpk_apply, piI_wI, (wI_ne_esI j b).symm]
end PI.UnitaryGroupMassFormula.DLm.NBk
