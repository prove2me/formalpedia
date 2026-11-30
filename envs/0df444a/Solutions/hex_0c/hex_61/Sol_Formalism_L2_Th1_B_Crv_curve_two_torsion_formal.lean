-- Prove2me | solution 1 for Formalism.L2.Th1.B.Crv.curve_two_torsion_formal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:20:08.534199+00:00
-- url     : https://prove2.me/submissions/bfaf5151-3ca5-423a-9348-664a827f5e90

import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_79.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_SigmaOneCocycleShifted
import Definitions.hex_89.hex_40.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_MultiplicationBiadditiveHolds
import Definitions.hex_80.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementC
import Definitions.hex_6d.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementW
import Definitions.hex_e2.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormHalfB2SubTwoTorsionLeOne
import Theorems.hex_05.hex_06.Thm_Formalism_L2_Th1_B_Crv_kap_eq
import Theorems.hex_25.hex_14.Thm_Formalism_L2_Th1_B_Crv_two_torsion_x_root_of_cubic
import Theorems.hex_ca.hex_fd.Thm_Formalism_L2_Th1_B_Crv_norm_kap
import Theorems.hex_7c.hex_bd.Thm_Formalism_L2_Th1_B_Crv_norm_half_b2_sub_two_torsion_le_one
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_Th1_A_bridgeCurve
import Theorems.hex_f7.hex_51.Thm_Formalism_L2_Th1_A_bridgeLaw
import Theorems.hex_06.hex_19.Thm_Formalism_L2_Th1_A_bridgeWp
import Theorems.hex_21.hex_5c.Thm_Formalism_L2_Th1_B_diffPh
import Theorems.hex_31.hex_f5.Thm_Formalism_L2_Th1_B_parE
import Theorems.hex_52.hex_4f.Thm_Formalism_L2_Th1_B_phEEven
import Theorems.hex_bc.hex_1a.Thm_Formalism_L2_Th1_B_wEven
import Theorems.hex_bb.hex_10.Thm_Formalism_L2_Th1_B_wIntegral
import Theorems.hex_48.hex_4a.Thm_Formalism_L2_Th1_B_wOfWp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Crv
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)
open Formalism.L2.Th1.A (fgl iSer logSer wpReg g₂ g₃ IntModel xS bridgeWp bridgeLaw bridgeCurve)
namespace Formalism.L2.Th1.B.Crv
theorem _root_.solution : CurveTwo := by
  intro K _ _ _ W s2 xT yT hW hE h2 hx hy
  obtain ⟨hF, hi, -⟩ := bridgeLaw K W hW
  have hC := bridgeCurve K W hW
  have hP := bridgeWp K W
  have he := two_torsion_x_root_of_cubic W xT yT hE h2
  have hc := norm_half_b2_sub_two_torsion_le_one W xT hx
  have hk := norm_kap W xT yT hW h2 hx hy
  have hIW : IsW (3 * e1W W xT) (kapW W xT) (wOf (e1W W xT) (wpReg W)) :=
    wOfWp K (g₂ W) (g₃ W) (e1W W xT) (wpReg W) hP he
  have hw := (wIntegral K (W.b₂ / 12) (e1W W xT) (wpReg W) (logSer W) (iSer W) (xS W) (fgl W)
    hF hC hc).2
  refine ⟨kap_eq W xT yT h2, he, ?_, ?_, ?_⟩
  · exact phEEven K s2 (e1W W xT) (kapW W xT) _ (logSer W) (iSer W)
      (wEven K _ _ _ hIW) hF.2.2.1 hi
  · exact parE K (3 * e1W W xT) (kapW W xT) (e1W W xT) s2 _ (logSer W) (iSer W) (fgl W)
      hIW hF hi hk hw
  · exact (diffPh K (g₂ W) (g₃ W) s2 (W.b₂ / 12) (e1W W xT) (wpReg W) (logSer W) (iSer W) (xS W)
      (fgl W) hP he hF hC).2 hc
end Formalism.L2.Th1.B.Crv
