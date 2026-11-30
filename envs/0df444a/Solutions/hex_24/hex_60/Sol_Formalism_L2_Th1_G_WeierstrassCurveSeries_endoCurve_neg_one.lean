-- Prove2me | solution 1 for Formalism.L2.Th1.G.WeierstrassCurveSeries.endoCurve_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T07:22:45.225885+00:00
-- url     : https://prove2.me/submissions/8e20d09e-5b26-410f-bf35-26fe9716b354

import Definitions.hex_27.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementR
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_38.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveFormalFirstLevelHolds
import Theorems.hex_8b.hex_81.Thm_Formalism_L2_Th1_G_WeierstrassCurveSeries_rescale_neg_one_of_even
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_32.hex_61.Thm_Formalism_L2_Th1_A_wpShape
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xS xPlus)
open Formalism.G (unitBall)
open Formalism.L2.Th1.G.WeierstrassCurveSeries
namespace Formalism.L2.Th1.G.WeierstrassCurveSeries
theorem _root_.solution {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) :
    IsEndoCurve W (id : Empty → Empty) (fun _ => (0 : K)) (fun _ => (0 : K)) (-1) := by
  refine ⟨fun P => P.elim, fun P => P.elim, fun P => P.elim, ?_⟩
  rw [rescale_neg_one_of_even _ (Formalism.L2.Th1.A.wpShape.{0} K W).2.2.1]
  simp
end Formalism.L2.Th1.G.WeierstrassCurveSeries
