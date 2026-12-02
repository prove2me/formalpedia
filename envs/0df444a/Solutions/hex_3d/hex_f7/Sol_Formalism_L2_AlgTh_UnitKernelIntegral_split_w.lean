-- Prove2me | solution 1 for Formalism.L2.AlgTh.UnitKernelIntegral.split_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:51.34447+00:00
-- url     : https://prove2.me/submissions/4dac3eed-906d-469b-b298-9b1bd23147aa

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
import Theorems.hex_cb.hex_67.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_three_split
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_13.hex_6c.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_omega_sq
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_f1.hex_c3.Thm_Formalism_L2_Th1_Top_CalcPAux_em_norm_le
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
namespace Formalism.L2.AlgTh.UnitKernelIntegral
theorem _root_.solution {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {dK : ℕ} (hmod : dK % 4 = 3) (hp : p = 3)
    (hpd : ¬ p ∣ dK) {m n : ℤ} (hN : (p : ℤ) ∣ normInt dK m n)
    (hα1 : ‖ι ((m : ℂ) + (n : ℂ) * omegaK dK)‖ = 1) :
    ‖ι (omegaK dK)‖ < 1 ∨ ‖ι (omegaK dK) - 1‖ < 1 := by
  have h3 : ‖((3 : ℤ) : ℂ_[p])‖ < 1 := normZ_lt.2 (by rw [hp]; norm_num)
  have hmn : ¬ ((3 : ℤ) ∣ m ∧ (3 : ℤ) ∣ n) := by
    rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have e : ι (((3 * a : ℤ) : ℂ) + ((3 * b : ℤ) : ℂ) * omegaK dK) =
        ((3 : ℤ) : ℂ_[p]) * (em dK ι (a, b)).1 := by
      rw [em_fst]
      simp only [map_add, map_mul, map_intCast]
      push_cast
      ring
    rw [e, norm_mul] at hα1
    have hle := (em_norm_le ι hmod (a, b)).1
    have : ‖((3 : ℤ) : ℂ_[p])‖ * ‖(em dK ι (a, b)).1‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hle) h3
    linarith
  have hpd' : ¬ (3 : ℤ) ∣ (dK : ℤ) := by
    intro h
    apply hpd
    rw [hp]
    exact_mod_cast h
  have hN' : (3 : ℤ) ∣ normInt dK m n := by
    rw [hp] at hN
    exact_mod_cast hN
  have hc := three_split hpd' hmod hN' hmn
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (dK : ℤ) + 1 = 4 * k := ⟨((dK : ℤ) + 1) / 4, by omega⟩
  have hdiv : ((dK : ℤ) + 1) / 4 = k := by omega
  rw [hdiv] at hc
  have hkC : (1 + (dK : ℂ)) / 4 = (k : ℂ) := by
    have : ((dK : ℤ) : ℂ) + 1 = 4 * (k : ℂ) := by exact_mod_cast hk
    push_cast at this
    linear_combination this / 4
  have hprod : ι (omegaK dK) * (ι (omegaK dK) - 1) = -((k : ℤ) : ℂ_[p]) := by
    rw [show ι (omegaK dK) * (ι (omegaK dK) - 1) = ι (omegaK dK * (omegaK dK - 1)) by
      rw [map_mul, map_sub, map_one]]
    rw [show omegaK dK * (omegaK dK - 1) = -((k : ℤ) : ℂ) by
      linear_combination Formalism.L2.Th1.D.CurveNormEndomorphisms.omega_sq dK - hkC]
    rw [map_neg, map_intCast]
  have hn : ‖ι (omegaK dK) * (ι (omegaK dK) - 1)‖ < 1 := by
    rw [hprod, norm_neg]
    exact normZ_lt.2 (by rw [hp]; exact_mod_cast hc)
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  rw [norm_mul] at hn
  nlinarith [hcon.1, hcon.2]
end Formalism.L2.AlgTh.UnitKernelIntegral
