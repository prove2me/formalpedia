-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.mid_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:54:26.740274+00:00
-- url     : https://prove2.me/submissions/2152026a-2694-472e-9727-8071baef93e2

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_3c.hex_63.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_hW_sq
import Theorems.hex_9a.hex_01.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_star_hW
import Theorems.hex_5a.hex_fa.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_X_apply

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
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (a b : Fin r) :
    ∑ j, star (-(hW k j) * star (Bm a j)) * (hW k j * (-(hW k j) * star (Bm b j))) =
      (Bm * Matrix.diagonal (hW k) * Bmᴴ) a b := by
  rw [X_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [star_mul', star_neg, star_star, star_hW]
  linear_combination (Bm a j * star (Bm b j) * hW k j) * hW_sq j
end PI.UnitaryGroupMassFormula.DLm.NBk
