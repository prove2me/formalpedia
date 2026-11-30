-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gWb_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:50.181905+00:00
-- url     : https://prove2.me/submissions/318d8ce9-676f-46b8-9133-0ab05f733449

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Theorems.hex_fd.hex_08.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gWb_mk
import Theorems.hex_0f.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hWb_mk
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {D F0}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D F0) :
    gWb hγ ∈ Formalism.HermitianLatticesTheory.isom (hWb D F0) := by
  intro x y
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  induction y using Submodule.Quotient.induction_on with | H b => ?_
  rw [gWb_mk, gWb_mk]
  rw [hWb_mk, hWb_mk, gPerp_apply, gPerp_apply]
  exact stabF_isom hγ a.1 b.1
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
