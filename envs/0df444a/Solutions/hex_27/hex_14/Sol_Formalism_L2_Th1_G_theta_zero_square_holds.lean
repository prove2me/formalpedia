-- Prove2me | solution 1 for Formalism.L2.Th1.G.theta_zero_square_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:03.85633+00:00
-- url     : https://prove2.me/submissions/aed01e2a-725f-453a-bd4a-60f3e973776c

import Definitions.hex_26.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementT
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
import Theorems.hex_14.hex_53.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_wpShift_eq
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_05.hex_73.Thm_Formalism_L2_Th1_C_Gram_constantCoeff_lam
import Theorems.hex_fc.hex_bb.Thm_Formalism_L2_Th1_C_constantCoeff_lam
import Theorems.hex_f0.hex_84.Thm_Formalism_L2_Th1_C_mvExpLaws
import Theorems.hex_15.hex_cf.Thm_Formalism_L2_Th1_C_pExp_add
import Theorems.hex_82.hex_f2.Thm_Formalism_L2_Th1_C_pExp_mul_neg
import Theorems.hex_7d.hex_4c.Thm_Formalism_L2_Th1_C_pExp_nsmul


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
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xPlus)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair)
open GramFrameCompositionTwoFacts
namespace Formalism.L2.Th1.G
theorem _root_.solution : ThetaZeroSquare := by
  intro K _ _ W x0 y0 s2 hE h2
  have c1 : PowerSeries.constantCoeff (lam (wpReg W) s2) = 0 := constantCoeff_lam _ _
  have c2 : PowerSeries.constantCoeff (-(lam (wTr W x0 y0) s2)) = 0 := by
    rw [map_neg, constantCoeff_lam, neg_zero]
  have e1 : PowerSeries.constantCoeff (2 • lam (wpReg W) s2) = 0 := by
    rw [map_nsmul, c1, smul_zero]
  have e2 : PowerSeries.constantCoeff (2 • (-(lam (wTr W x0 y0) s2))) = 0 := by
    rw [map_nsmul, c2, smul_zero]
  rw [wpShift_eq W x0 y0 s2 hE h2, pExp_add mvExpLaws _ _ e1 e2, pExp_nsmul mvExpLaws _ c1,
    pExp_nsmul mvExpLaws _ c2]
  have h := pExp_mul_neg mvExpLaws (lam (wpReg W) s2) c1
  change PowerSeries.X ^ 2 * pExp (-(lam (wTr W x0 y0) s2)) ^ 2 =
    (PowerSeries.X * pExp (-(lam (wpReg W) s2))) ^ 2 *
      (pExp (lam (wpReg W) s2) ^ 2 * pExp (-(lam (wTr W x0 y0) s2)) ^ 2)
  linear_combination (-(PowerSeries.X ^ 2 * pExp (-(lam (wTr W x0 y0) s2)) ^ 2 *
    (pExp (lam (wpReg W) s2) * pExp (-(lam (wpReg W) s2)) + 1))) * h
end Formalism.L2.Th1.G
