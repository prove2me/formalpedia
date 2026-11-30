-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.qr_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:30.668515+00:00
-- url     : https://prove2.me/submissions/3b7c207e-1b82-4d19-96e0-91bee06ae9a6

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_f7.hex_dd.Thm_PI_UnitaryGroupMassFormula_GsFr_vmv_mulVec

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
theorem _root_.solution (u : Fin m → ℂ) (c : ℂ) (v : Fin m → ℂ) :
    qr H u c *ᵥ v = v - (herm H v u / c) • u := by
  rw [qr, sub_mulVec, one_mulVec, smul_mulVec, vmv_mulVec, smul_smul, div_eq_inv_mul]
end PI.UnitaryGroupMassFormula.GsFr
