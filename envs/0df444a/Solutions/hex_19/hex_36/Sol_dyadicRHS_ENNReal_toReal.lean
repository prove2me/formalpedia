-- Prove2me | solution 1 for dyadicRHS_ENNReal_toReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:15.656337+00:00
-- url     : https://prove2.me/submissions/61285928-b3e7-459f-92c0-b96f23eba46c

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_33.hex_bf.Thm_sqrtEntropy_nonneg

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} {K : ℕ}
    (hD : 0 < D) :
    (dyadicRHS_ENNReal s D K).toReal = dyadicRHS_real s D K := by
  unfold dyadicRHS_ENNReal dyadicRHS_real dudleyIntegrand
  -- All terms are finite ENNReal.ofReal values, so we can convert to real.
  -- The key lemmas are ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_sum.
  have h_sum_finite : ENNReal.ofReal D *
      ∑ k ∈ Finset.range K, ENNReal.ofReal (2 ^ (-((k : ℤ) + 1))) *
        ENNReal.ofReal (sqrtEntropy (D * 2 ^ (-((k : ℤ) + 1))) s) ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ne_top_of_lt
    rw [ENNReal.sum_lt_top]
    intro k _
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h_tail_finite : ENNReal.ofReal (D * 2 ^ (-(K : ℤ))) *
      ENNReal.ofReal (sqrtEntropy (D * 2 ^ (-(K : ℤ))) s) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add h_sum_finite h_tail_finite]
  congr 1
  · -- Sum part
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hD)]
    congr 1
    have h_terms_finite : ∀ k ∈ Finset.range K,
        ENNReal.ofReal (2 ^ (-((k : ℤ) + 1))) *
          ENNReal.ofReal (sqrtEntropy (D * 2 ^ (-((k : ℤ) + 1))) s) ≠ ⊤ := fun k _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_sum h_terms_finite]
    apply Finset.sum_congr rfl
    intro k _
    rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ (-((k : ℤ) + 1))),
        ENNReal.toReal_ofReal (sqrtEntropy_nonneg _ _)]
  · -- Tail part
    rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ D * 2 ^ (-(K : ℤ))),
        ENNReal.toReal_ofReal (sqrtEntropy_nonneg _ _)]
