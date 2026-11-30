-- Prove2me | solution 1 for Formalism.L2.Th1.B.GCob.dz_wOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:33:50.354133+00:00
-- url     : https://prove2.me/submissions/30d341e8-0c00-4d83-adc8-b8f8b42e8252

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_24.hex_1c.Thm_Formalism_L2_Th1_B_GCob_wOf_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_70.hex_ad.Thm_Formalism_L2_Th1_B_dz_C
import Theorems.hex_2a.hex_75.Thm_Formalism_L2_Th1_B_dz_X_pow
import Theorems.hex_90.hex_82.Thm_Formalism_L2_Th1_B_dz_add
import Theorems.hex_0f.hex_a6.Thm_Formalism_L2_Th1_B_dz_mul
import Theorems.hex_c0.hex_eb.Thm_Formalism_L2_Th1_B_dz_one
import Theorems.hex_26.hex_2f.Thm_Formalism_L2_Th1_B_dz_sub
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.GCob
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob)
open PowerSeries
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B.GCob
theorem _root_.solution (e1 : K) (P : PowerSeries K) :
    (1 + X ^ 2 * P - C e1 * X ^ 2) ^ 2 * dz (wOf e1 P) = -(X * (-2 + X ^ 3 * dz P)) := by
  have h1 := wOf_mul e1 P
  have e2 : dz ((X : PowerSeries K) ^ 2) = 2 * X := by
    have := dz_X_pow (K := K) 1; push_cast at this; linear_combination this
  have hd := congrArg dz h1
  simp only [dz_sub, dz_add, dz_mul, dz_one, dz_C, e2] at hd
  linear_combination (1 + X ^ 2 * P - C e1 * X ^ 2) * hd -
    (X ^ 2 * dz P + P * (2 * X) - C e1 * (2 * X)) * h1
end Formalism.L2.Th1.B.GCob
