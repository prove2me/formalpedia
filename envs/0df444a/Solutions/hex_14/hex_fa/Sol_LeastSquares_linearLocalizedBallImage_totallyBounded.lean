-- Prove2me | solution 1 for LeastSquares.linearLocalizedBallImage_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:26:18.010166+00:00
-- url     : https://prove2.me/submissions/587f1edf-b8d8-43a2-bd09-a3ceb2db21e4

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_85.hex_7c.Thm_LeastSquares_dist_euclidean_eq_sqrt_n_mul_dist_empirical
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_90.hex_30.Thm_LeastSquares_empiricalToEuclidean_image_eq
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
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
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    TotallyBounded (linearLocalizedBallImage n d δ x) := by
  -- The image under empiricalToEuclidean is the euclideanLocalizedBall, which is totally bounded
  -- (since it's a closed and bounded set in finite dimension)
  -- Then pull back via the uniformly continuous map empiricalToEuclidean
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  -- Show that empiricalToEuclidean '' linearLocalizedBallImage is totally bounded
  have himage_eq := empiricalToEuclidean_image_eq hn x δ
  have htb_euc : TotallyBounded (euclideanLocalizedBall n d δ x) := by
    -- euclideanLocalizedBall is contained in a ball of radius δ√n
    apply TotallyBounded.subset (s₂ := Metric.closedBall 0 (δ * Real.sqrt n))
    · intro v hv
      unfold euclideanLocalizedBall euclideanBallOrigin at hv
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right] at hv ⊢
      exact hv.1
    · exact (ProperSpace.isCompact_closedBall 0 _).totallyBounded
  rw [← himage_eq] at htb_euc
  -- Use that the inverse map euclideanToEmpirical is Lipschitz
  -- Pull back totally bounded via the bijection
  -- The map empiricalToEuclidean scales distances by √n, so euclideanToEmpirical divides by √n
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  -- Get a finite cover for the image
  have hε_scaled : 0 < ε * Real.sqrt n := mul_pos hε hsqrt_pos
  obtain ⟨t, ht_finite, ht_cover⟩ := Metric.totallyBounded_iff.mp htb_euc (ε * Real.sqrt n) hε_scaled
  -- Map back to EmpiricalSpace
  use t.image (euclideanToEmpirical n)
  constructor
  · exact ht_finite.image _
  · intro y hy
    -- y is in linearLocalizedBallImage
    -- empiricalToEuclidean y is in the image, so covered by some ball
    have hy_euc : empiricalToEuclidean n y ∈ empiricalToEuclidean n '' linearLocalizedBallImage n d δ x :=
      Set.mem_image_of_mem _ hy
    have hy_cover := ht_cover hy_euc
    rw [Set.mem_iUnion₂] at hy_cover
    obtain ⟨z, hz_mem, hz_ball⟩ := hy_cover
    rw [Set.mem_iUnion₂]
    refine ⟨euclideanToEmpirical n z, Set.mem_image_of_mem _ hz_mem, ?_⟩
    rw [Metric.mem_ball]
    -- dist y (euclideanToEmpirical z) = dist(empiricalToEuclidean y, z) / √n
    have hdist := dist_euclidean_eq_sqrt_n_mul_dist_empirical hn y (euclideanToEmpirical n z)
    simp only [empiricalToEuclidean_euclideanToEmpirical] at hdist
    have hdist' : dist y (euclideanToEmpirical n z) = dist (empiricalToEuclidean n y) z / Real.sqrt n := by
      have hne : Real.sqrt n ≠ 0 := ne_of_gt hsqrt_pos
      field_simp at hdist ⊢
      linarith
    rw [hdist']
    rw [Metric.mem_ball] at hz_ball
    calc dist (empiricalToEuclidean n y) z / Real.sqrt n
        < (ε * Real.sqrt n) / Real.sqrt n := by
          apply div_lt_div_of_pos_right hz_ball hsqrt_pos
      _ = ε := by field_simp
end LeastSquares
