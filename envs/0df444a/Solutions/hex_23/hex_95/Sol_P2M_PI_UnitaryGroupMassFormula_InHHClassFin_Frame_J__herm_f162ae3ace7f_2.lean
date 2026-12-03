-- Prove2me | solution 2 for P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__herm_f162ae3ace7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:04:42.5772+00:00
-- url     : https://prove2.me/submissions/5adfa94d-8c79-4dfa-b779-3caae7e85bae

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Theorems.hex_b0.hex_c4.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_sig_eq
import Theorems.hex_05.hex_33.Thm_P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__eq_dcb540cc7f1c
import Theorems.hex_ce.hex_9e.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_hform_swap
import Theorems.hex_d5.hex_10.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_Jt_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}
namespace PI.UnitaryGroupMassFormula.InHHClassFin
namespace Frame
theorem _root_.solution (fr : Frame I S) : IsHerm (I.cm.sig : I.E →+* I.E) fr.J' := by
  rw [Formalism.UG.IsHerm, sig_eq]
  ext p q
  simp only [Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply]
  rw [Frame.J'_eq]
  show starRingEnd I.E (fr.Jt (Sum.inr q) (Sum.inr p)) = fr.Jt (Sum.inr p) (Sum.inr q)
  rw [Frame.Jt_apply, Frame.Jt_apply,
    hform_swap (fun a => fr.B a (Sum.inr q)) (fun a => fr.B a (Sum.inr p))]
end Frame
end PI.UnitaryGroupMassFormula.InHHClassFin
