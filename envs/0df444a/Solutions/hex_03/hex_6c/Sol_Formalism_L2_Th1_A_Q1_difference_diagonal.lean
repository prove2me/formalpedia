-- Prove2me | solution 1 for Formalism.L2.Th1.A.Q1.difference_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:59:53.844554+00:00
-- url     : https://prove2.me/submissions/8eb9f789-d0b9-4e64-ac5b-0d872a748545

import Definitions.hex_3c.hex_a5.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementQ
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Definitions.hex_f0.hex_fd.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_DifferenceLinearCoeff
import Theorems.hex_5c.hex_44.Thm_Formalism_L2_Th1_A_Q1_X_cc
import Theorems.hex_66.hex_2f.Thm_Formalism_L2_Th1_A_Q1_difference_subst
import Theorems.hex_0b.hex_ed.Thm_Formalism_L2_Th1_A_Fgl2_hasSubst_X_iSer
import Theorems.hex_89.hex_55.Thm_Formalism_L2_Th1_A_fglInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.Q1
open CubeR
local notation "cc" => MvPowerSeries.constantCoeff
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace Formalism.L2.Th1.A.Q1
theorem _root_.solution : (diff2 W).subst
    ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 0] = 0 := by
  rw [difference_subst W (X_cc 0) (X_cc 0)]
  have h := congrArg (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R)) (fglInv R W)
  have hX : HasSubst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) := HasSubst.X 0
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply (Fgl2.hasSubst_X_iSer W) hX.const,
    ← coe_substAlgHom hX, map_zero] at h
  rw [← h]
  congr 1
  funext i
  fin_cases i
  · exact (PowerSeries.subst_X hX).symm
  · rfl
end Formalism.L2.Th1.A.Q1
