-- Prove2me | solution 1 for LogSobolev.entropy_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:50.022107+00:00
-- url     : https://prove2.me/submissions/155b6e92-833f-47ff-998e-dc9f8d4bde4e

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    entropy μ (fun _ => c) = 0 := by
  simp only [entropy, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring
end LogSobolev
