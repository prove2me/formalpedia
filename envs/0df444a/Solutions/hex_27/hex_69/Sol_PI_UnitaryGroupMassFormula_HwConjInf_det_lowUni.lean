-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.det_lowUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:13:44.337722+00:00
-- url     : https://prove2.me/submissions/e51e0ef4-e93e-4183-9e6a-1351d95e59ae

import Mathlib
import Definitions.hex_e7.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaN
import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
import Theorems.hex_98.hex_43.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cc
import Theorems.hex_30.hex_ce.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cl
import Theorems.hex_2b.hex_c8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_lc
import Theorems.hex_a3.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_ll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cl
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_lc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_ll

set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ} (h : LowUni L) : L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L (fun i j hij => h.1 i j hij)]
  simp [h.2]
end PI.UnitaryGroupMassFormula.HwConjInf
