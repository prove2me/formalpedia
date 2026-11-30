-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.herm_Hpk_xcof_eq_det_Zhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:53.438466+00:00
-- url     : https://prove2.me/submissions/a3aaf760-5fde-4c08-bd36-64457972bf59

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_6b.hex_75.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_last
import Theorems.hex_9c.hex_f8.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sum_l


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
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (y : B.Mat k r) :
    herm (Hpk k r) (xcof k r z z' y) z = (Zhat k r z z' y).det := by
  unfold xcof
  rw [hm_sum_l]
  have h := congrFun (congrFun (Matrix.mul_adjugate (Zhat k r z z' y)) (Fin.last r)) (Fin.last r)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]
  simp only [Zhat, fv_last]
end PI.UnitaryGroupMassFormula.GsFr
