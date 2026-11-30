-- Prove2me | solution 1 for GaussianLSI.deriv_sliceFunction_eq_partialDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:51.104639+00:00
-- url     : https://prove2.me/submissions/ce202d01-ae87-4b26-91b4-f80d17bde3b8

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI
namespace GaussianLSI
theorem _root_.solution {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg_diff : Differentiable ℝ g) (x : Fin n → ℝ) (y : ℝ) :
    deriv (sliceFunction i g x) y = partialDeriv i g (Function.update x i y) := by
  have h_update : HasFDerivAt (fun y => Function.update x i y)
      (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) y := by
    simpa using (hasFDerivAt_update (x := x) (i := i) (y := y))
  have h_g : HasFDerivAt g (fderiv ℝ g (Function.update x i y)) (Function.update x i y) :=
    (hg_diff (Function.update x i y)).hasFDerivAt
  have h_comp : HasFDerivAt (sliceFunction i g x)
      ((fderiv ℝ g (Function.update x i y)).comp
        (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ)))) y :=
    h_g.comp y h_update
  have h_update_apply :
      (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) 1 =
        (Pi.single (M := fun _ : Fin n => ℝ) i 1) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [ContinuousLinearMap.pi_apply, Pi.single]
    · simp [ContinuousLinearMap.pi_apply, Pi.single, hji]
  have h_deriv_eq := h_comp.hasDerivAt.deriv
  simpa [partialDeriv, ContinuousLinearMap.comp_apply, h_update_apply] using h_deriv_eq
end GaussianLSI
