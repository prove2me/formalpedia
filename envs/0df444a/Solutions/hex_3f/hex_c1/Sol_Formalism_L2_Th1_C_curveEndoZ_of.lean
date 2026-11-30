-- Prove2me | solution 1 for Formalism.L2.Th1.C.curveEndoZ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:09:48.221697+00:00
-- url     : https://prove2.me/submissions/6db5e88f-e964-4226-918d-ad9a48629fdb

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
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg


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
theorem _root_.solution (hD : CurveSecondLogDerivative) : CurveEndoZ := by
  intro K _ _ W ι _ neg xP yP al h
  obtain ⟨hE, hn, hxy, hsum⟩ := h
  refine ⟨hn, ?_, hsum⟩
  intro P
  have := hD K W (xP P) (yP P) (hE P)
  show HasSecondLogDeriv (wpShift (wpReg W) (xP P + W.b₂ / 12))
    (2 * wpReg W - wTr W (xP P) (yP P) - wTr W (xP (neg P)) (yP (neg P)))
  rw [(hxy P).1, (hxy P).2]
  exact this
end Formalism.L2.Th1.C
