-- Prove2me | solution 1 for Formalism.L2.Th1.C.curveEndoAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:21.642751+00:00
-- url     : https://prove2.me/submissions/2cfe7a31-79ea-4543-bb59-6aa9c6d5bc08

import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FglInvariant
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_37.hex_34.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CurveIntegerMultiplicationSeries
import Theorems.hex_b0.hex_ba.Thm_Formalism_L2_Th1_C_curve_formal_frame
import Theorems.hex_27.hex_61.Thm_Formalism_L2_Th1_C_curveEndoR_of
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_e0.hex_55.Thm_Formalism_L2_Th1_C_endoAllFromData
import Theorems.hex_00.hex_4e.Thm_Formalism_L2_Th1_C_jetAdj
import Theorems.hex_90.hex_c1.Thm_Formalism_L2_Th1_C_jetOne
import Theorems.hex_06.hex_73.Thm_Formalism_L2_Th1_C_odd_phi_is_phi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xS xPlus)
open WeierstrassCurveSeries
namespace Formalism.L2.Th1.C
theorem _root_.solution (hD : CurveSecondLogDerivative) : CurveEndoAll := by
  intro K _ _ _ _ R hR h2 W hW s2 hF1 O _ _ _ τ hτ hstar hself h2O hsum Dn hDn hdata
  obtain ⟨hlp, hwp, hA, hFG, hl'⟩ := curve_formal_frame K R W hW
  have hPh : IsPh (wpReg W) s2 (logSer W) (Formalism.L2.Th1.B.phO s2 (wpReg W) (logSer W)) :=
    (odd_phi_is_phi K (wpReg W) (logSer W) s2 hlp.1 hlp.2.1).2
  have hFr : Frame R (logSer W) (expSer W) (Formalism.L2.Th1.B.phO s2 (wpReg W) (logSer W)) :=
    ⟨hlp, hFG, hPh.1⟩
  have hall := endoAllFromData K R hR (wpReg W) s2 (logSer W) (expSer W)
    (Formalism.L2.Th1.B.phO s2 (wpReg W) (logSer W)) (xS W) (W.b₂ / 12) hFr hF1 hPh hwp hA O τ hτ hstar
    hself h2 h2O hsum Dn hDn (by
      intro α hα
      obtain ⟨ι, hι, neg, xP, yP, hE, hx, hy, hN, ha, ha', hc, hs⟩ := hdata α hα
      exact ⟨ι, hι, neg, xP, fun P => wTr W (xP P) (yP P), fun P => xPlus W (xP P) (yP P),
        curveEndoR_of hD K R W hW ι neg xP yP (τ α) (τ (star α)) hE hx hy hN ha ha' hc, hs⟩)
  refine ⟨fun α => ⟨(hall α).1, (hall α).2.1, (hall α).2.2, ?_⟩, ?_⟩
  · exact jetAdj K R (logSer W) (expSer W) _ (τ α) (τ (star α)) hlp hPh.1 (hall α).2.2
  · have hm := (hall (-1)).2.1
    rw [star_neg, star_one, map_neg, map_one] at hm
    exact jetOne K R (logSer W) (expSer W) _ hlp hl' hPh.1 hm h2
end Formalism.L2.Th1.C
