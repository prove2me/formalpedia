-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:54:36.466805+00:00
-- url     : https://prove2.me/submissions/220cb213-94f7-4020-854b-5c7e6297b0da

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Theorems.hex_f1.hex_5e.Thm_PI_UnitaryGroupMassFormula_GsFr_sm_iff
import Theorems.hex_76.hex_ee.Thm_PI_UnitaryGroupMassFormula_GsFr_s_star
import Theorems.hex_d6.hex_91.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_iff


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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ} (hA : Sm A s) : Sm (fun x => (A x)ᴴ) s := by
  rw [sm_iff]
  intro i j
  simp only [Matrix.conjTranspose_apply]
  exact s_star (sm_iff.1 hA j i)
end PI.UnitaryGroupMassFormula.GsFr
