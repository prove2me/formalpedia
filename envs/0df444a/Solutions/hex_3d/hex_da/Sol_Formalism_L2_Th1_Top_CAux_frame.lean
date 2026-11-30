-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CAux.frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:16:15.634687+00:00
-- url     : https://prove2.me/submissions/d59abe70-5744-4b2a-8d7c-5196bdcfe1ae

import Definitions.hex_50.hex_6b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementC
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Theorems.hex_70.hex_45.Thm_Formalism_L2_Th1_Top_CAux_coeffIn
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_f8.hex_71.Thm_Formalism_L2_Th1_C_phOIsPh
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.G (linSub sqSum betaPair)
open Formalism.L2.Th1.D (GaussNormEstimates.normZ_lt GaussNormEstimates.normZ_one)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.CAux
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.Th1.Top.CAux
theorem _root_.solution (L : PeriodPair) (ι : ℂ ≃+* ℂ_[p]) (hW : IntCurve (curveL p L ι)) :
    Formalism.L2.Th1.C.IsLogPair (logSer (curveL p L ι)) (expSer (curveL p L ι)) ∧
    Formalism.L2.Th1.C.IsOneUnit (unitBall ℂ_[p]) (PowerSeries.derivative ℂ_[p] (logSer (curveL p L ι))) ∧
    PowerSeries.constantCoeff (phC p L ι) = 0 := by
  obtain ⟨hlp, -, -, -, hu⟩ := Formalism.L2.Th1.C.curveFrame ℂ_[p] (unitBall ℂ_[p]) _ (coeffIn hW)
  exact ⟨hlp, hu, (Formalism.L2.Th1.C.phOIsPh ℂ_[p] _ _ _ hlp.1 hlp.2.1).2.1⟩
end Formalism.L2.Th1.Top.CAux
