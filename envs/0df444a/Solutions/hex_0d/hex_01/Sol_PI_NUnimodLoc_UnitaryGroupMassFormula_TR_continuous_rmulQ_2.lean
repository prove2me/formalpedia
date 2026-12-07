-- Prove2me | solution 2 for PI.NUnimodLoc.UnitaryGroupMassFormula.TR.continuous_rmulQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:15.809271+00:00
-- url     : https://prove2.me/submissions/31dc50f2-9e17-4bef-91d4-bb3ce860f03e

import Definitions.hex_76.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnimodularLattice_Development
import Definitions.hex_89.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnimodularLattice_Transf
import Theorems.hex_bf.hex_ab.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_continuous_rmulQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology
noncomputable section
open PI PI.NUnimodLoc PI.NUnimodLoc.UnitaryGroupMassFormula PI.NUnimodLoc.UnitaryGroupMassFormula.TR
open PI Formalism.REAL
variable {m : ℕ}
theorem solution (a : Matrix (Fin m) (Fin m) ℂ) : Continuous (rmulQ (m := m) a) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
