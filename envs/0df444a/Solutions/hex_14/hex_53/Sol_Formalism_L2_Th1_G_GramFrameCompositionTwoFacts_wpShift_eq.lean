-- Prove2me | solution 1 for Formalism.L2.Th1.G.GramFrameCompositionTwoFacts.wpShift_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:09:34.092744+00:00
-- url     : https://prove2.me/submissions/b747f70b-18b2-42d4-879b-094bee870cc0

import Definitions.hex_26.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementT
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
import Theorems.hex_9d.hex_1c.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_negY_two
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_05.hex_73.Thm_Formalism_L2_Th1_C_Gram_constantCoeff_lam
import Theorems.hex_fd.hex_60.Thm_Formalism_L2_Th1_C_constantCoeff_derivative_lam
import Theorems.hex_fc.hex_bb.Thm_Formalism_L2_Th1_C_constantCoeff_lam
import Theorems.hex_0e.hex_13.Thm_Formalism_L2_Th1_C_constantCoeff_pExp
import Theorems.hex_73.hex_8f.Thm_Formalism_L2_Th1_C_curve_second_log_derivative
import Theorems.hex_0d.hex_5d.Thm_Formalism_L2_Th1_C_derivative2_lam
import Theorems.hex_14.hex_91.Thm_Formalism_L2_Th1_C_derivative_pExp
import Theorems.hex_e0.hex_58.Thm_Formalism_L2_Th1_C_hasSecondLogDeriv_left_unique
import Theorems.hex_80.hex_11.Thm_Formalism_L2_Th1_C_hasSecondLogDeriv_powerSeriesExp
import Theorems.hex_f0.hex_84.Thm_Formalism_L2_Th1_C_mvExpLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xPlus)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair)
open Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
namespace Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
theorem _root_.solution {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (x0 y0 s2 : K)
    (hE : W.toAffine.Equation x0 y0) (h2 : 2 * y0 + W.a₁ * x0 + W.a₃ = 0) :
    wpShift (wpReg W) (x0 + W.b₂ / 12) =
      pExp (2 • lam (wpReg W) s2 + 2 • (-(lam (wTr W x0 y0) s2))) := by
  have hD := curve_second_log_derivative K W x0 y0 hE
  rw [negY_two W x0 y0 h2] at hD
  set L : PowerSeries K := 2 • lam (wpReg W) s2 + 2 • (-(lam (wTr W x0 y0) s2)) with hL
  have cL : PowerSeries.constantCoeff L = 0 := by
    rw [hL, map_add, map_nsmul, map_nsmul, map_neg, constantCoeff_lam, constantCoeff_lam]
    simp
  have cL' : PowerSeries.constantCoeff (PowerSeries.derivative K L) = 0 := by
    rw [hL, map_add, map_nsmul, map_nsmul, map_neg, map_add, map_nsmul, map_nsmul, map_neg,
      constantCoeff_derivative_lam, constantCoeff_derivative_lam]
    simp
  have dL : PowerSeries.derivative K (PowerSeries.derivative K L) =
      2 * wpReg W - wTr W x0 y0 - wTr W x0 y0 := by
    rw [hL]
    simp only [map_add, map_nsmul, map_neg, derivative2_lam]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hP := hasSecondLogDeriv_powerSeriesExp L cL
  rw [dL] at hP
  refine hasSecondLogDeriv_left_unique ?_ (constantCoeff_pExp mvExpLaws L cL) ?_ hD hP
  · simp [wpShift]
  · rw [derivative_pExp L cL, map_mul, cL', mul_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative, wpShift, map_add, PowerSeries.coeff_X_pow_mul']
    simp [PowerSeries.coeff_one]
end Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
