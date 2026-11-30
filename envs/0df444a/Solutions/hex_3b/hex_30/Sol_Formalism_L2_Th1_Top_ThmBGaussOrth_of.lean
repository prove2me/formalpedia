-- Prove2me | solution 1 for Formalism.L2.Th1.Top.ThmBGaussOrth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:32.846049+00:00
-- url     : https://prove2.me/submissions/ba26d271-8e39-48e3-b2c4-5fb4a4167b89

import Definitions.hex_50.hex_6b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementC
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Theorems.hex_d6.hex_23.Thm_Formalism_L2_Th1_Top_CAux_norm_two
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Th1_Top_CAux_ne_two
import Theorems.hex_5a.hex_2c.Thm_Formalism_L2_Th1_Top_CAux_norm_d_eq
import Theorems.hex_3d.hex_da.Thm_Formalism_L2_Th1_Top_CAux_frame
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_96.hex_91.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_83.hex_d4.Thm_Formalism_L2_Th1_G_kernelThmBGauss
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
theorem _root_.solution (hS : ShapeCM) (hK : KernelJoint) : ThmBGaussOrth := by
  intro dK L hsq hmod hcm p _ hd ι hW H _ _ N0 N1 n _ A u th Q2 hA hth hu1 hQ0 hQ hid ω₀ hω hω2 κ _ r s N hr
    hN hpN hs
  obtain ⟨hlp, hu, hph0⟩ := frame L ι hW
  have hSh := hS dK L hmod hcm p hd ι hW
  have hSh' : Formalism.L2.Th1.G.ShapeAt (logSer (curveL p L ι)) (expSer (curveL p L ι)) (phC p L ι) p := by
    refine ⟨?_, hSh.2⟩
    rw [← norm_d_eq hsq hd]
    exact hSh.1
  obtain ⟨G, hG, hΘ⟩ := hK p L ι (ne_two hmod hd) hW n ω₀ hω hω2 κ r s N hr hN hpN hs
  rw [hΘ]
  exact Formalism.L2.Th1.G.kernelThmBGauss p _ _ _ hlp hu hph0 hSh'
    H N0 N1 n (fun _ => 1) A u th Q2 (norm_two (ne_two hmod hd)) (fun _ => by simp) hA hth hu1 hQ0 hQ hid G hG
end Formalism.L2.Th1.Top
