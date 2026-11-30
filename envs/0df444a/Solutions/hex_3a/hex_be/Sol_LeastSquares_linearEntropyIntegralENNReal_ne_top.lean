-- Prove2me | solution 1 for LeastSquares.linearEntropyIntegralENNReal_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:41:49.83285+00:00
-- url     : https://prove2.me/submissions/fa749ced-ffed-4788-856e-c80c2db91fde

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Theorems.hex_c0.hex_8a.Thm_LeastSquares_dudleyIntegrand_linearLocalizedBall_le
import Theorems.hex_00.hex_b1.Thm_LeastSquares_linearEntropyIntegral_integrableOn
import Theorems.hex_de.hex_aa.Thm_measurable_sqrt_d_log_one_plus_c_div


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    entropyIntegralENNReal (linearLocalizedBallImage n d δ x) (2*δ) ≠ ⊤ := by
  -- The dudleyIntegrand is bounded pointwise
  have hbound_dudley : ∀ ε ∈ Set.Ioc (0 : ℝ) (2*δ),
      dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
      ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := fun ε hε =>
    dudleyIntegrand_linearLocalizedBall_le hn hd x hε.1 hδ hinj
  -- The explicit bound function is integrable (from linearEntropyIntegral_le_explicit proof)
  have hDδ : 2 * δ ≤ 2 * δ := le_refl _
  have hint := linearEntropyIntegral_integrableOn (d := d) hδ hDδ
  -- Bound the lintegral
  have hlt : ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ),
      dudleyIntegrand ε (linearLocalizedBallImage n d δ x) < ⊤ := by
    calc ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), dudleyIntegrand ε (linearLocalizedBallImage n d δ x)
        ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ),
            ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
          apply MeasureTheory.setLIntegral_mono
          · exact (ENNReal.measurable_ofReal.comp (measurable_sqrt_d_log_one_plus_c_div d (2*δ)))
          · intro ε hε
            exact hbound_dudley ε hε
      _ = ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) (2*δ),
            Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
          exact MeasureTheory.ae_of_all _ (fun _ => Real.sqrt_nonneg _)
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ne_top_of_lt hlt
end LeastSquares
