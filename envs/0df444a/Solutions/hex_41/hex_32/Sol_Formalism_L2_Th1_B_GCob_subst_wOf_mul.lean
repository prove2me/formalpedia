-- Prove2me | solution 1 for Formalism.L2.Th1.B.GCob.subst_wOf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:40.940766+00:00
-- url     : https://prove2.me/submissions/dd085e79-67d0-44c8-b052-89796bf31a91

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_24.hex_1c.Thm_Formalism_L2_Th1_B_GCob_wOf_mul
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
theorem _root_.solution (e1 : K) (P : PowerSeries K) {l : PowerSeries K}
    (hl : constantCoeff l = 0) :
    subst l (wOf e1 P) * (1 + l ^ 2 * subst l P - C e1 * l ^ 2) = l ^ 2 := by
  have hs : HasSubst l := HasSubst.of_constantCoeff_zero' hl
  have := congrArg (subst l) (wOf_mul e1 P)
  rw [← coe_substAlgHom hs] at this
  simp only [map_sub, map_mul, map_add, map_one, map_pow] at this
  rw [coe_substAlgHom hs, subst_X hs, subst_C] at this
  exact this
end Formalism.L2.Th1.B.GCob
