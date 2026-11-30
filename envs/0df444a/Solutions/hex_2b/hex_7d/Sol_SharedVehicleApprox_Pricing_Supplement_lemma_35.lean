-- Prove2me | solution 1 for SharedVehicleApprox.Pricing.Supplement.lemma_35
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:48.294458+00:00
-- url     : https://prove2.me/submissions/70d8685c-79e6-45e1-a45f-576de6bef834

import Mathlib
import Definitions.hex_ad.hex_e2.Def_QueueingFundamentals_Networks_ClosedJackson
import Definitions.hex_89.hex_c8.Def_SharedVehicleApprox_Pricing_Model

open Finset QueueingFundamentals.Networks

open SharedVehicleApprox
open SharedVehicleApprox.Pricing

/-- Lemma 35, p. 41: for `X ∼ Poisson(lam)` with `lam > 0` and `0 ≤ x ≤ lam`,
`P[X > lam + x] ≤ exp (−(x² / (2 lam)) (1 − x / lam))`. -/
theorem solution (lam : NNReal) (hlam : 0 < lam) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ (lam : ℝ)) :
    (ProbabilityTheory.poissonMeasure lam).real {k : ℕ | (lam : ℝ) + x < (k : ℝ)} ≤
      Real.exp (-(x ^ 2 / (2 * (lam : ℝ))) * (1 - x / (lam : ℝ))) := by
        have hL : 0 < (lam : ℝ) := by exact_mod_cast hlam
        let u : ℝ := x / (lam : ℝ)
        have hu : 0 ≤ u := div_nonneg hx0 hL.le
        have huL : (lam : ℝ) * u = x := by
          dsimp [u]
          field_simp
        have hlog : u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
          apply le_trans _ (Real.le_log_one_add_of_nonneg hu)
          apply (le_div_iff₀ (by linarith : 0 < u + 2)).2
          nlinarith [pow_nonneg hu 3]
        let t : ℝ := Real.log (1 + u)
        have ht : 0 ≤ t := Real.log_nonneg (by linarith)
        have het : Real.exp t = 1 + u := Real.exp_log (by linarith)
        have hterm (n : ℕ) :
            (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) *
                Real.exp (t * (n : ℝ)) =
              Real.exp (-(lam : ℝ)) * (((lam : ℝ) * Real.exp t) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) t]
          ring
        have hsum : HasSum (fun n : ℕ =>
            (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) *
                Real.exp (t * (n : ℝ)))
            (Real.exp (-(lam : ℝ)) * Real.exp ((lam : ℝ) * Real.exp t)) := by
          simp_rw [hterm]
          simpa only [Real.exp_eq_exp_ℝ] using
            (NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ) * Real.exp t)).mul_left
              (Real.exp (-(lam : ℝ)))
        have hint : MeasureTheory.Integrable (fun n : ℕ => Real.exp (t * (n : ℝ)))
            (ProbabilityTheory.poissonMeasure lam) := by
          apply ProbabilityTheory.integrable_poissonMeasure_iff.2
          simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hsum.summable
        have hmgf : ProbabilityTheory.mgf (fun n : ℕ => (n : ℝ))
            (ProbabilityTheory.poissonMeasure lam) t =
            Real.exp ((lam : ℝ) * (Real.exp t - 1)) := by
          unfold ProbabilityTheory.mgf
          rw [ProbabilityTheory.integral_poissonMeasure lam]
          simp only [smul_eq_mul]
          rw [hsum.tsum_eq, ← Real.exp_add]
          congr 1
          ring
        calc
          (ProbabilityTheory.poissonMeasure lam).real {k : ℕ | (lam : ℝ) + x < (k : ℝ)}
            ≤ (ProbabilityTheory.poissonMeasure lam).real
                {k : ℕ | (lam : ℝ) + x ≤ (k : ℝ)} :=
              MeasureTheory.measureReal_mono (fun k (hk : (lam : ℝ) + x < (k : ℝ)) =>
                show (lam : ℝ) + x ≤ (k : ℝ) from hk.le)
          _ ≤ Real.exp (-t * ((lam : ℝ) + x)) *
              ProbabilityTheory.mgf (fun n : ℕ => (n : ℝ))
                (ProbabilityTheory.poissonMeasure lam) t :=
            ProbabilityTheory.measure_ge_le_exp_mul_mgf ((lam : ℝ) + x) ht hint
          _ = Real.exp (-t * ((lam : ℝ) + x) + (lam : ℝ) * (Real.exp t - 1)) := by
            rw [hmgf, Real.exp_add]
          _ ≤ Real.exp (-(x ^ 2 / (2 * (lam : ℝ))) * (1 - x / (lam : ℝ))) := by
            apply Real.exp_le_exp.mpr
            rw [het]
            have hh := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ (lam : ℝ) + x)
            change -Real.log (1 + u) * ((lam : ℝ) + x) + (lam : ℝ) * (1 + u - 1) ≤ _
            have heq : -(x ^ 2 / (2 * (lam : ℝ))) * (1 - x / (lam : ℝ)) =
                x - ((lam : ℝ) + x) * (u - u ^ 2 / 2) := by
              dsimp [u]
              field_simp
              <;> ring
            rw [heq]
            nlinarith
