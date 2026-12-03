-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.wC_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:29.935043+00:00
-- url     : https://prove2.me/submissions/cdae26e8-e372-499c-b8fe-bbe7662a15d1

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_3b.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_xC_split
import Theorems.hex_a4.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fac_ne
import Theorems.hex_2a.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_eval_x_polynomial
import Theorems.hex_93.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_eval_wNum
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c8.hex_de.Thm_Formalism_FourierDecayAlt_P_Mx5_eval_wNum
import Theorems.hex_d5.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_eval_x_polynomial
import Theorems.hex_4b.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_fac_ne
import Theorems.hex_78.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx5_xC_split
import Theorems.hex_93.hex_5c.Thm_Formalism_FourierDecayAlt_P_Mx6_xC_split
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_a8.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx7_fac_ne
import Theorems.hex_cb.hex_fd.Thm_Formalism_FourierDecayAlt_P_weight_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution (hP : P.OK) (π : Ty P) (Y : ℂ) (h1 : xC P π (Y + 1) ≠ 0) :
    wC P π Y = qC P Y * (xC P π (Y + 1))⁻¹ +
      ∑ l ∈ Icc 1 (P.k - 1), xEx P {l} π Y * ((Nrm P l π : ℝ) : ℂ) * (Y + (rho P π l : ℂ) + 1)⁻¹ := by
  have hW : (wNum P π).eval Y = xC P π (Y + 1) * wC P π Y := by
    have h := congrArg (eval Y) (weight_exact P hP π)
    rw [eval_mul, eval_x_polynomial] at h
    exact h
  apply mul_left_cancel₀ h1
  rw [← hW, eval_wNum, mul_add, mul_sum]
  congr 1
  · rw [mul_comm (qC P Y), ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
  · refine sum_congr rfl fun l hl => ?_
    have hne : Y + 1 + (rho P π l : ℂ) ≠ 0 := fac_ne P h1 hl
    have e : Y + (rho P π l : ℂ) + 1 = Y + 1 + (rho P π l : ℂ) := by ring
    rw [xC_split P l hl π (Y + 1), e]
    calc ((Nrm P l π : ℝ) : ℂ) * (xEx P {l} π Y * xEx P {l} π (Y + 1))
        = ((Y + 1 + (rho P π l : ℂ)) * (Y + 1 + (rho P π l : ℂ))⁻¹) *
          (((Nrm P l π : ℝ) : ℂ) * (xEx P {l} π Y * xEx P {l} π (Y + 1))) := by
          rw [mul_inv_cancel₀ hne, one_mul]
      _ = _ := by ring
end Formalism.FourierDecayAlt.P.MAx1.D5
