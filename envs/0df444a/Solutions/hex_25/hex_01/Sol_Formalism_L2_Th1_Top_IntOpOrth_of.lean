-- Prove2me | solution 1 for Formalism.L2.Th1.Top.IntOpOrth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:27:48.221056+00:00
-- url     : https://prove2.me/submissions/f07dfa36-6c34-4344-95a8-8602d2cd147e

import Definitions.hex_50.hex_6b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementC
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Theorems.hex_3d.hex_da.Thm_Formalism_L2_Th1_Top_CAux_frame
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_a0.hex_88.Thm_Formalism_L2_Th1_G_kernelTwo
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.G (linSub sqSum betaPair)
open Formalism.L2.Th1.D (GaussNormEstimates.normZ_lt GaussNormEstimates.normZ_one)
open Formalism.G (unitBall)
open CAux
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hJ : JetsCM) (hK : KernelJoint) : IntOpOrth := by
  intro dK L _ hmod hcm p _ h2 hd ι hW n _ ω₀ hω hω2 κ _ r s N hr hN hpN hs
  obtain ⟨hlp, hu, hph0⟩ := frame L ι hW
  obtain ⟨G, hG, hΘ⟩ := hK p L ι h2 hW n ω₀ hω hω2 κ r s N hr hN hpN hs
  rw [hΘ]
  exact Formalism.L2.Th1.G.kernelTwo ℂ_[p] _ _ _ hlp hu hph0 (hJ dK L hmod hcm p h2 hd ι hW) n (fun _ => 1)
    (fun _ => by simp) G hG
end Formalism.L2.Th1.Top
