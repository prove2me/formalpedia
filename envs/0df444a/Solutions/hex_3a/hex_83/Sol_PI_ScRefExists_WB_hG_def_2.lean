-- Prove2me | solution 2 for PI.ScRefExists.WB.hG_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:30.565066+00:00
-- url     : https://prove2.me/submissions/aae515b9-b87b-44a5-891c-b1c5a9389a4e

import Mathlib
import Definitions.hex_9a.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_WBasis
import Definitions.hex_85.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_HGZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open PI.ScRefExists.Sk
open PI PI.ScRefExists PI.ScRefExists.WB
variable (I : Formalism.MainNotions.S.AutInst)
theorem solution (x y : Fin I.n → I.E) : hG I x y = ∑ i, ∑ j, star (x i) * I.J i j * y j := by 
  rfl
