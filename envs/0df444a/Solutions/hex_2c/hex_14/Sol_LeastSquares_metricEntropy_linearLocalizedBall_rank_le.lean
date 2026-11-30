-- Prove2me | solution 1 for LeastSquares.metricEntropy_linearLocalizedBall_rank_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:37.381313+00:00
-- url     : https://prove2.me/submissions/219dfce5-cfb9-40b1-80bf-f18122b2beba

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Theorems.hex_14.hex_fa.Thm_LeastSquares_linearLocalizedBallImage_totallyBounded
import Theorems.hex_f9.hex_46.Thm_LeastSquares_metricEntropyOfNat_le_log
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_b8.hex_d9.Thm_LeastSquares_linearCoveringNumber_le_euclideanBall_rank
import Theorems.hex_9e.hex_2d.Thm_coveringNumber_euclideanBall_le
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical
attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    metricEntropy ε (linearLocalizedBallImage n d δ x) ≤
    (designMatrixRank x) * Real.log (1 + 2 * δ / ε) := by
  -- Step 1: Get bounds on the covering number
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hε_scaled : 0 < ε * Real.sqrt n := mul_pos hε hsqrt_pos
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ
  -- Step 2: Use linearCoveringNumber_le_euclideanBall_rank
  have hcov_lin := linearCoveringNumber_le_euclideanBall_rank (s := ε) (δ := δ) hn x hr
  -- Step 3: Get the Euclidean ball covering number bound (need Nonempty Fin r)
  haveI : Nonempty (Fin (designMatrixRank x)) := Fin.pos_iff_nonempty.mp hr
  have hball_bound := coveringNumber_euclideanBall_le (ι := Fin (designMatrixRank x))
    (mul_nonneg hδ_nonneg (le_of_lt hsqrt_pos)) hε_scaled
  -- Step 4: The RHS simplifies because (δ√n)/(ε√n) = δ/ε
  have h_simp : 1 + 2 * (δ * Real.sqrt n) / (ε * Real.sqrt n) = 1 + 2 * δ / ε := by
    have hsqrt_ne : Real.sqrt n ≠ 0 := ne_of_gt hsqrt_pos
    field_simp
  simp only [Fintype.card_fin] at hball_bound
  rw [h_simp] at hball_bound
  -- Step 5: Extract natural numbers from covering numbers and apply log bound
  unfold metricEntropy linearCoveringNumber at *
  have htb : TotallyBounded (linearLocalizedBallImage n d δ x) :=
    linearLocalizedBallImage_totallyBounded hn x δ
  have hfin : coveringNumber ε (linearLocalizedBallImage n d δ x) < ⊤ :=
    coveringNumber_lt_top_of_totallyBounded hε htb
  -- Get the natural number value
  split
  · -- Case: coveringNumber = ⊤ (contradicts hfin)
    rename_i heq
    rw [heq] at hfin
    exact absurd rfl (ne_of_lt hfin)
  · rename_i m hm
    -- m = coveringNumber ε (linearLocalizedBallImage)
    -- Need to show: metricEntropyOfNat m ≤ r * log(1 + 2δ/ε)
    -- The covering number of euclideanBall is finite
    have htb_ball : TotallyBounded (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) :=
      euclideanBall_totallyBounded _
    have hfin_ball : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) < ⊤ :=
      coveringNumber_lt_top_of_totallyBounded hε_scaled htb_ball
    have hne_ball : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) ≠ ⊤ :=
      ne_top_of_lt hfin_ball
    -- Extract natural number from ball covering number
    let m_ball := (coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x))))).untop hne_ball
    have hm_ball_eq : coveringNumber (ε * Real.sqrt n) (euclideanBall (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) = m_ball :=
      (WithTop.coe_untop _ hne_ball).symm
    -- m ≤ m_ball (using that euclideanBall = Metric.closedBall 0)
    have hm_le_ball : m ≤ m_ball := by
      rw [hm, hm_ball_eq] at hcov_lin
      exact WithTop.coe_le_coe.mp hcov_lin
    -- m_ball ≤ (1 + 2δ/ε)^r from hball_bound
    have hball_le : (m_ball : ℝ) ≤ (1 + 2 * δ / ε) ^ (designMatrixRank x) := by
      convert hball_bound using 2
    -- m ≤ (1 + 2δ/ε)^r
    have hm_le : (m : ℝ) ≤ (1 + 2 * δ / ε) ^ (designMatrixRank x) := le_trans (Nat.cast_le.mpr hm_le_ball) hball_le
    -- Use metricEntropyOfNat_le_log
    have hN_pos : 1 < (1 + 2 * δ / ε) ^ (designMatrixRank x) := by
      have hbase : 1 < 1 + 2 * δ / ε := by
        have : 0 < 2 * δ / ε := by positivity
        linarith
      have hr_ne : designMatrixRank x ≠ 0 := Nat.pos_iff_ne_zero.mp hr
      exact one_lt_pow₀ hbase hr_ne
    calc metricEntropyOfNat m
        ≤ Real.log ((1 + 2 * δ / ε) ^ (designMatrixRank x)) := metricEntropyOfNat_le_log hN_pos hm_le
      _ = (designMatrixRank x) * Real.log (1 + 2 * δ / ε) := by rw [Real.log_pow]
end LeastSquares
