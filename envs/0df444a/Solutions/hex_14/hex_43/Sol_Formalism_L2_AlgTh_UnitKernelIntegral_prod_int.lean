-- Prove2me | solution 1 for Formalism.L2.AlgTh.UnitKernelIntegral.prod_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:48.404229+00:00
-- url     : https://prove2.me/submissions/db3bf7fa-0f69-4fa3-825a-1bed31d096d8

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
import Theorems.hex_12.hex_2f.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_intPS_mul
import Theorems.hex_bf.hex_7e.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_intPS_C
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_38.hex_66.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_intPS_mul
import Theorems.hex_d3.hex_9d.Thm_Formalism_L2_Th1_C_USideA_intPS_C
import Theorems.hex_f1.hex_d9.Thm_Formalism_L2_Th1_C_USideA_intPS_mul
import Theorems.hex_d0.hex_f9.Thm_Formalism_L2_Th1_C_lGSubgroup
import Theorems.hex_f0.hex_84.Thm_Formalism_L2_Th1_C_mvExpLaws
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
variable {K : Type} [Field K] (R : Subring K)
namespace Formalism.L2.AlgTh.UnitKernelIntegral
theorem _root_.solution [CharZero K] (v ph A : PowerSeries K) {ι : Type} [Fintype ι] (xP : ι → K) (al N : K)
    (hal : al ≠ 0) (hali : al⁻¹ ∈ R) (hv0 : constantCoeff v = 0) (hv : IntPS R v)
    (hph0 : constantCoeff ph = 0)
    (hD : Cong R (PowerSeries.subst v ph) (N • ph))
    (hU : v ^ 2 * mvExp (-((2 : K) • PowerSeries.subst v ph)) * X ^ (2 * Fintype.card ι) =
      C (al ^ 2) * X ^ (2 * (Fintype.card ι + 1)) * mvExp (-((2 * N) • ph))
        * ∏ P, (A - C (xP P) * X ^ 2)) :
    IntPS R (∏ P, (A - C (xP P) * X ^ 2)) := by
  set D : PowerSeries K := PowerSeries.subst v ph - N • ph with hDdef
  obtain ⟨hexp0, hcc1, hadd, -⟩ := Formalism.L2.Th1.C.mvExpLaws K Unit
  obtain ⟨-, hLGadd, hLGneg⟩ := Formalism.L2.Th1.C.lGSubgroup K R Unit
  have h2D : LG R (-(D + D)) := hLGneg _ (hLGadd _ _ hD hD)
  have hM0 : MvPowerSeries.constantCoeff (-((2 * N) • ph) : MvPowerSeries Unit K) = 0 := by
    rw [MvPowerSeries.smul_eq_C_mul]
    simp only [map_neg, map_mul, MvPowerSeries.constantCoeff_C, neg_eq_zero, mul_eq_zero]
    right
    exact hph0
  have e1 : -((2 : K) • PowerSeries.subst v ph) = -(D + D) + -((2 * N) • ph) := by
    rw [hDdef, mul_smul, two_smul, two_smul]
    abel
  have hsplit : mvExp (-((2 : K) • PowerSeries.subst v ph)) =
      mvExp (-(D + D)) * mvExp (-((2 * N) • ph)) := by
    rw [e1]
    exact hadd _ _ h2D.1 hM0
  set E1 : PowerSeries K := mvExp (-(D + D))
  set E2 : PowerSeries K := mvExp (-((2 * N) • ph))
  have hE2 : E2 ≠ 0 := by
    intro h0
    have := hcc1 _ hM0
    change MvPowerSeries.constantCoeff E2 = 1 at this
    rw [h0, map_zero] at this
    exact zero_ne_one this
  rw [hsplit] at hU
  have hX : (X : PowerSeries K) ≠ 0 := X_ne_zero
  have h1 : (v ^ 2 * E1) * (E2 * X ^ (2 * Fintype.card ι)) =
      (C (al ^ 2) * X ^ 2 * ∏ P, (A - C (xP P) * X ^ 2)) * (E2 * X ^ (2 * Fintype.card ι)) := by
    linear_combination hU
  have h2 := mul_right_cancel₀ (mul_ne_zero hE2 (pow_ne_zero _ hX)) h1
  obtain ⟨h, rfl⟩ := X_dvd_iff.2 hv0
  have h3 : X ^ 2 * (h ^ 2 * E1) = X ^ 2 * (C (al ^ 2) * ∏ P, (A - C (xP P) * X ^ 2)) := by
    linear_combination h2
  have h4 := mul_left_cancel₀ (pow_ne_zero 2 hX) h3
  have h5 : ∏ P, (A - C (xP P) * X ^ 2) = C (al⁻¹ ^ 2) * (h ^ 2 * E1) := by
    rw [h4, ← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hal, one_pow, map_one, one_mul]
  rw [h5]
  have hh : IntPS R h := by
    intro n
    have := hv (n + 1)
    rwa [coeff_succ_X_mul] at this
  have hE1 : IntPS R E1 := fun n => h2D.2 _
  exact intPS_mul R (intPS_C R (R.pow_mem hali 2)) (intPS_mul R (by rw [pow_two]; exact intPS_mul R hh hh) hE1)
end Formalism.L2.AlgTh.UnitKernelIntegral
