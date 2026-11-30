-- Prove2me | solution 1 for Formalism.L2.Th1.D.CurveNormEndomorphisms.theta_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:00:39.939695+00:00
-- url     : https://prove2.me/submissions/9c504a1a-2e93-47e9-9175-b0cc4112197d

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_a6.hex_d6.Thm_Formalism_InvariantFactorPaths_G7_ScaledSeriesSubstitution_subst_C_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_86.hex_70.Thm_Formalism_L2_Th1_A_ZSer_subst_C_mul
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_4b.hex_e1.Thm_Formalism_L2_Th1_D_EAux_cc_a
import Theorems.hex_a4.hex_a0.Thm_Formalism_L2_Th1_D_EAux_cc_theta
import Theorems.hex_12.hex_1a.Thm_Formalism_L2_Th1_D_EAux_log_theta
import Theorems.hex_78.hex_b4.Thm_Formalism_L2_Th1_D_EAux_subst_C_mul
import Theorems.hex_7c.hex_f8.Thm_Formalism_L2_Th1_D_EAux_thetaS_eq
import Theorems.hex_bc.hex_2e.Thm_Formalism_L2_Th1_D_Pair_isMul_mulF
import Theorems.hex_26.hex_80.Thm_Formalism_L2_Th1_D_Pair_ps_comp
import Theorems.hex_7b.hex_72.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_C_mul
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms
namespace Formalism.L2.Th1.D.CurveNormEndomorphisms
theorem _root_.solution {K : Type} [Field K] [CharZero K] {l : ℕ} (hl : 2 ≤ l) (g2 g3 ε α : K) :
    PowerSeries.subst (mulS K l α) (thetaS l g2 g3 ε) =
      PowerSeries.subst (thetaS l g2 g3 ε)
        (Formalism.L2.Th1.C.mulBy (logSer (shortW g2 g3)) (expSer (shortW g2 g3)) α) := by
  have hmul : IsMul l α (mulS K l α) := Pair.isMul_mulF expSpec hl α
  have hθ0 := EAux.cc_theta hl g2 g3 ε
  have hL0 : PowerSeries.constantCoeff (logSer (shortW g2 g3)) = 0 :=
    (Formalism.L2.Th1.C.curveFrame K ⊤ (shortW g2 g3) (by simp [Formalism.L2.Th1.C.CoeffIn])).1.1
  have hcl : PowerSeries.constantCoeff (PowerSeries.C α * logSer (shortW g2 g3)) = 0 := by
    rw [map_mul, hL0, mul_zero]
  unfold Formalism.L2.Th1.C.mulBy
  rw [← Pair.ps_comp (τ := Unit) hθ0 hcl, EAux.subst_C_mul (τ := Unit) hθ0, EAux.log_theta hl]
  conv_lhs => rw [EAux.thetaS_eq]
  rw [← Pair.ps_comp (τ := Unit) hmul.1 (EAux.cc_a hl ε), EAux.subst_C_mul (τ := Unit) hmul.1,
    hmul.2]
  congr 1
  change PowerSeries.C ε * (PowerSeries.C α * lgF K l) = PowerSeries.C α * (PowerSeries.C ε * lgF K l)
  ring
end Formalism.L2.Th1.D.CurveNormEndomorphisms
