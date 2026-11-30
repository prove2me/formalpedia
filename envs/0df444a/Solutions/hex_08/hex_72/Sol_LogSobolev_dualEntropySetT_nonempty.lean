-- Prove2me | solution 1 for LogSobolev.dualEntropySetT_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:08.300128+00:00
-- url     : https://prove2.me/submissions/21296e37-604d-4205-8e6e-b58c19ca7400

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_c4.hex_41.Thm_LogSobolev_entropy_mem_dualEntropySetT

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    (dualEntropySetT μ Y).Nonempty :=
  ⟨(entropy μ Y : EReal), entropy_mem_dualEntropySetT Y hY_meas hY_nn hY_int hY_mean_pos hY_log_int⟩
end LogSobolev
