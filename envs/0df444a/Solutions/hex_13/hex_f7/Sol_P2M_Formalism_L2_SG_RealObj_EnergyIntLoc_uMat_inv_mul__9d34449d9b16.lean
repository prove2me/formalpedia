-- Prove2me | solution 1 for P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_inv_mul__9d34449d9b16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:44:32.806669+00:00
-- url     : https://prove2.me/submissions/9f25391a-29c1-48b2-8f28-86668e8cdd10

import Mathlib
import Definitions.hex_d1.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MuNcHaar
import Definitions.hex_39.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UMatInvMul
import Theorems.hex_f2.hex_36.Thm_P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_mul__dfb574492711
import Theorems.hex_53.hex_6d.Thm_P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntLoc
variable {k r : ℕ}
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.RealObj.EnergyIntLoc
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (a : Formalism.REAL.UJ ε) : uMat a⁻¹ * uMat a = 1 := by
  rw [← uMat_mul', inv_mul_cancel]; rfl
end Formalism.L2.SG.RealObj.EnergyIntLoc
