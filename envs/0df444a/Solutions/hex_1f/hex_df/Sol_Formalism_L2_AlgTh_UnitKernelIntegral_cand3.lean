-- Prove2me | solution 1 for Formalism.L2.AlgTh.UnitKernelIntegral.cand3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:02.387162+00:00
-- url     : https://prove2.me/submissions/5389f845-7391-4b6c-804a-4c7921470636

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_90.hex_24.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_UnitKer
import Theorems.hex_06.hex_b3.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_em_fst
import Theorems.hex_12.hex_a5.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_em_snd
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.UnitKernelIntegral
open PowerSeries
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL ptOf px py GaussOne IntS)
open Formalism.L2.Th1.A (logSer expSer wpReg xS)
open Formalism.L2.Th1.C (IntPS IntMv LG Cong mvExp mulBy EndInt PhNormAt IsEndoZ)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.L2.Th1.Top.CalcPAux
open Formalism.G (unitBall)
variable {p : ℕ} [Fact p.Prime] {dK : ℕ} (ι : ℂ ≃+* ℂ_[p])
namespace Formalism.L2.AlgTh.UnitKernelIntegral
theorem _root_.solution (hw : ‖ι (omegaK dK)‖ < 1 ∨ ‖ι (omegaK dK) - 1‖ < 1) (r s : ℤ) (hr : r = 1 ∨ r = 2)
    (hs : s = 1 ∨ s = 2) :
    ∃ a : ℤ × ℤ, ‖(em dK ι a).1 - (r : ℂ_[p])‖ < 1 ∧ ‖(em dK ι a).2 - (s : ℂ_[p])‖ < 1 := by
  have diag : ∀ k : ℤ, ‖(em dK ι (k, 0)).1 - (k : ℂ_[p])‖ < 1 ∧
      ‖(em dK ι (k, 0)).2 - (k : ℂ_[p])‖ < 1 := by
    intro k
    rw [em_fst, em_snd]
    simp
  have hwn : (‖ι (omegaK dK)‖ < 1 → ‖-ι (omegaK dK)‖ < 1) ∧
      (‖ι (omegaK dK) - 1‖ < 1 → ‖-(ι (omegaK dK) - 1)‖ < 1) :=
    ⟨fun h => by rwa [norm_neg], fun h => by rwa [norm_neg]⟩
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · exact ⟨_, diag 1⟩
  · rcases hw with hw | hw
    · refine ⟨(1, 1), ?_, ?_⟩
      · rw [em_fst]; convert hw using 2; push_cast; try ring
      · rw [em_snd]; convert hwn.1 hw using 2; push_cast; try ring
    · refine ⟨(2, -1), ?_, ?_⟩
      · rw [em_fst]; convert hwn.2 hw using 2; push_cast; try ring
      · rw [em_snd]; convert hw using 2; push_cast; try ring
  · rcases hw with hw | hw
    · refine ⟨(2, -1), ?_, ?_⟩
      · rw [em_fst]; convert hwn.1 hw using 2; push_cast; try ring
      · rw [em_snd]; convert hw using 2; push_cast; try ring
    · refine ⟨(1, 1), ?_, ?_⟩
      · rw [em_fst]; convert hw using 2; push_cast; try ring
      · rw [em_snd]; convert hwn.2 hw using 2; push_cast; try ring
  · exact ⟨_, diag 2⟩
end Formalism.L2.AlgTh.UnitKernelIntegral
