-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.herm_wb_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:33:31.458168+00:00
-- url     : https://prove2.me/submissions/4865cccb-5daf-47fd-94b8-4b3456127959

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_7d.hex_1c.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_ct
import Theorems.hex_d4.hex_dc.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_out_wb
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm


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
theorem _root_.solution {u v : Fin (2 * r + k + 1) → ℂ} (hu : inWb k r u)
    (hv : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → i.val ≤ r + k → v i = 0) :
    herm (Hpk k r) u v = 0 := by
  rw [hm_symm _ hH_ct v u, herm_out_wb hv hu, star_zero]
end PI.UnitaryGroupMassFormula.GsFr
