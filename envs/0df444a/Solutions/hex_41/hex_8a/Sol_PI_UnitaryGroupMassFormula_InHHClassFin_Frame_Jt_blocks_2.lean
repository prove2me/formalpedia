-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.InHHClassFin.Frame.Jt_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:05:59.086191+00:00
-- url     : https://prove2.me/submissions/d16dd8d2-33b6-4ebe-8944-317cdd292d2f

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Theorems.hex_05.hex_33.Thm_P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__eq_dcb540cc7f1c
import Theorems.hex_bc.hex_4d.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_Jt_12
import Theorems.hex_c0.hex_4b.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_Jt_21

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}
namespace PI.UnitaryGroupMassFormula.InHHClassFin
namespace Frame
theorem _root_.solution (fr : Frame I S) : fr.Jt = Matrix.fromBlocks fr.Jt.toBlocks₁₁ 0 0 fr.J' := by
  have h := (Matrix.fromBlocks_toBlocks fr.Jt).symm
  rw [Frame.Jt_12, Frame.Jt_21, ← Frame.J'_eq] at h
  exact h
end Frame
end PI.UnitaryGroupMassFormula.InHHClassFin
