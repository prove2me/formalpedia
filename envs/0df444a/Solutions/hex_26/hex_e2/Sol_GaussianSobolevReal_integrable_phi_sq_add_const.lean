-- Prove2me | solution 1 for GaussianSobolevReal.integrable_phi_sq_add_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:02.723808+00:00
-- url     : https://prove2.me/submissions/c83922be-d376-4b52-a987-dd8ec9a32e40

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Theorems.hex_71.hex_6f.Thm_GaussianSobolevReal_integrable_phi_sq_of_compactSupport

set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}
namespace GaussianSobolevReal
theorem _root_.solution {g : ℝ → ℝ} (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure μ]
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x => phi ((g x)^2) + 1 / Real.exp 1) μ := by
  have h_phi : Integrable (fun x => phi ((g x)^2)) μ :=
    integrable_phi_sq_of_compactSupport (μ := μ) hg_cont hg_supp
  have h_const : Integrable (fun _ : ℝ => 1 / Real.exp 1) μ := integrable_const _
  exact h_phi.add h_const
end GaussianSobolevReal
