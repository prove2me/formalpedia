-- Prove2me | solution 1 for Formalism.L2.Th1.C.curveEndoR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:52:47.380252+00:00
-- url     : https://prove2.me/submissions/ae842647-90cd-4636-8e98-6fcfe04c61cd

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
import Theorems.hex_18.hex_80.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_subst_wTr
import Theorems.hex_3f.hex_c1.Thm_Formalism_L2_Th1_C_curveEndoZ_of
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_f2.hex_58.Thm_Formalism_L2_Th1_A_coeffMem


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
theorem _root_.solution (hD : CurveSecondLogDerivative) : CurveEndoR := by
  intro K _ _ R W hW ι _ neg xP yP al albar h hx hy hN ha ha' hc
  obtain ⟨h1, h2, h3, h4, h6⟩ := hW
  have hM := Formalism.L2.Th1.A.coeffMem.{0} K W R h1 h2 h3 h4 h6
  refine ⟨curveEndoZ_of hD K W ι neg xP yP al h, hN, fun P => subst_wTr W _ _, ?_, hx, ha, ha', hc⟩
  intro P n
  exact (hM.2.2.2.2.2.2.2.2.2.2 (xP P) (hx P) (yP P) (hy P) n).1
end Formalism.L2.Th1.C
