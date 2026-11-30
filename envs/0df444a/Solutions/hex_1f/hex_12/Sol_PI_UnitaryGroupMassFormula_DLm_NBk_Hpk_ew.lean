-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.Hpk_ew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:28.519137+00:00
-- url     : https://prove2.me/submissions/1bdb8394-a600-4760-bd92-1028bb90509c

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_d2.hex_a1.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_apply
import Theorems.hex_89.hex_7e.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_eI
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
theorem _root_.solution (a : Fin r) (j : Fin (k + 1)) : Hpk k r (eI k r a) (wI k r j) = 0 := by
  simp [Hpk_apply, piI_eI, wI_ne_esI]
end PI.UnitaryGroupMassFormula.DLm.NBk
