-- Prove2me | solution 1 for GaussianSobolev.mollify_L2_convergence_gaussian_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:22.748508+00:00
-- url     : https://prove2.me/submissions/a1623c8d-b64b-431a-b726-0e5d64a568fb

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_fa.hex_42.Thm_GaussianSobolev_stdMollifierPi_support_shrinks
import Theorems.hex_f4.hex_82.Thm_GaussianSobolev_mollify_tendsto_uniformly_on_compact

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 4000000
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_cont : Continuous g) (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R)) :
    Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  -- Define the enlarged ball that contains all supports
  set K := Metric.closedBall (0 : E n) (2 * R + 1) with hK_def
  -- stdGaussianE is a probability measure, so μ(K) ≤ 1 < ⊤
  have hμK_finite : stdGaussianE n K < ⊤ := by
    calc stdGaussianE n K ≤ stdGaussianE n Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  -- For small ε, mollify ε g - g is supported in K
  -- First, establish uniform convergence on K
  have h_unif_on_K : TendstoUniformlyOn (fun ε => mollify ε g) g (nhdsWithin 0 (Set.Ioi 0))
      (Metric.closedBall 0 (2 * R + 1)) :=
    mollify_tendsto_uniformly_on_compact (isCompact_closedBall 0 (2 * R + 1)) hg_cont
  -- The goal is Tendsto ... (nhdsWithin 0 (Ioi 0)) (nhds 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  -- From uniform convergence, get ε₀ such that for all 0 < ε < ε₀, mollify ε g is close to g on K
  rw [Metric.tendstoUniformlyOn_iff] at h_unif_on_K
  -- The norm is eLpNorm, so we need to convert δ
  -- Choose η such that η * (μK)^(1/2) ≤ δ
  -- Gaussian measure of a ball with positive radius is always positive
  have hμK_pos : 0 < stdGaussianE n K := by
    -- The ball contains 0 and has positive radius
    have hr_pos : 0 < 2 * R + 1 := by linarith
    have hr_ne : (2 * R + 1) ≠ 0 := ne_of_gt hr_pos
    have h_0_in_K : (0 : E n) ∈ interior K := by
      rw [hK_def, interior_closedBall 0 hr_ne]
      exact Metric.mem_ball_self hr_pos
    -- Interior is non-empty, so measure is positive
    have h_int_nonempty : (interior K).Nonempty := ⟨0, h_0_in_K⟩
    have h_int_open : IsOpen (interior K) := isOpen_interior
    -- Gaussian measure has full support, so positive on non-empty open sets
    haveI : (stdGaussianE n).IsOpenPosMeasure := GaussianSobolev.stdGaussianE_isOpenPosMeasure
    calc 0 < stdGaussianE n (interior K) := h_int_open.measure_pos _ h_int_nonempty
      _ ≤ stdGaussianE n K := measure_mono interior_subset
  -- Now we can proceed with the positive measure case
  -- Handle δ = ⊤ case first
  by_cases hδ_top : δ = ⊤
  · -- For δ = ⊤, the bound is trivially satisfied
    apply Filter.Eventually.of_forall
    intro ε
    rw [hδ_top]
    exact le_top
  · -- Now δ ≠ ⊤, so we can work with Real arithmetic
    have hδ_ne_top : δ ≠ ⊤ := hδ_top
    have h_sqrt_pos : 0 < (stdGaussianE n K).toReal.sqrt :=
      Real.sqrt_pos.mpr (ENNReal.toReal_pos (ne_of_gt hμK_pos) hμK_finite.ne)
    -- Convert δ to Real for division
    set δr := δ.toReal
    have hδr_pos : 0 < δr := ENNReal.toReal_pos hδ.ne' hδ_ne_top
    set η := δr / (2 * (stdGaussianE n K).toReal.sqrt + 1) with hη_def
    have hη_pos : 0 < η := by
      apply div_pos hδr_pos
      linarith [h_sqrt_pos]
    -- h_unif_on_K η hη_pos gives: ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ K, dist (g x) (mollify ε g x) < η
    -- We need ε * √n < 1 for the support bound, so use ε < 1/(√n + 1)
    set ε_bound := 1 / (Real.sqrt n + 1)
    have hε_bound_pos : 0 < ε_bound := by
      apply div_pos one_pos
      linarith [Real.sqrt_nonneg n]
    have h_Ioo : Set.Ioo (0 : ℝ) ε_bound ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε_bound_pos
    have h_unif : ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ x ∈ K, dist (g x) (mollify ε g x) < η :=
      h_unif_on_K η hη_pos
    -- Combine: ε ∈ (0, ε_bound) and the uniform bound
    have h_combined : ∀ᶠ (ε : ℝ) in 𝓝[>] 0, (0 < ε ∧ ε < ε_bound) ∧
        (∀ x ∈ K, dist (g x) (mollify ε g x) < η) := by
      apply Filter.Eventually.and _ h_unif
      exact Filter.eventually_of_mem h_Ioo (fun x hx => ⟨hx.1, hx.2⟩)
    apply Filter.Eventually.mono h_combined
    intro ε ⟨⟨hε_pos, hε_lt_bound⟩, hε_unif⟩
    -- For x in K, |mollify ε g x - g x| < η
    have h_pointwise : ∀ x ∈ K, dist (mollify ε g x) (g x) < η := fun x hx => by
      rw [dist_comm]; exact hε_unif x hx
    -- For x ∉ K, mollify ε g x - g x = 0
    have h_supp_diff : ∀ x, x ∉ K → (mollify ε g - g) x = 0 := by
      intro x hx
      simp only [Pi.sub_apply]
      have h_gx : g x = 0 := by
        by_contra h_ne
        have hx_supp : x ∈ tsupport g := subset_closure (Function.mem_support.mpr h_ne)
        have hx_in : x ∈ Metric.closedBall 0 (2 * R) := hg_supp hx_supp
        have : x ∈ K := Metric.closedBall_subset_closedBall (by linarith) hx_in
        exact hx this
      have h_mol : mollify ε g x = 0 := by
        unfold mollify
        have h_integrand_zero : (fun y => g (x - y) * stdMollifierPi n ε y) = fun _ => 0 := by
          ext y
          by_cases hy_supp : y ∈ Function.support (stdMollifierPi n ε)
          · have hy_norm : ‖y‖ ≤ ε * Real.sqrt n := by
              have h_in_ball := stdMollifierPi_support_shrinks hε_pos hy_supp
              rwa [Metric.mem_closedBall, dist_zero_right] at h_in_ball
            have hxy : x - y ∉ tsupport g := by
              intro hxy_in
              have hxy_ball : x - y ∈ Metric.closedBall 0 (2 * R) := hg_supp hxy_in
              rw [Metric.mem_closedBall, dist_zero_right] at hxy_ball
              have hx_norm : ‖x‖ > 2 * R + 1 := by
                rw [hK_def, Metric.closedBall, Set.mem_setOf] at hx
                push Not at hx
                rw [dist_zero_right] at hx
                exact hx
              have hy_small : ‖y‖ < 1 := by
                have hsqrt_nonneg : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
                have h_denom_pos : 0 < Real.sqrt n + 1 := by linarith
                by_cases hn_zero : n = 0
                · simp only [hn_zero, Nat.cast_zero, Real.sqrt_zero] at hy_norm ⊢
                  calc ‖y‖ ≤ ε * 0 := hy_norm
                    _ = 0 := by ring
                    _ < 1 := by norm_num
                · have hsqrt_pos : 0 < Real.sqrt n := by
                    apply Real.sqrt_pos.mpr
                    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_zero)
                  calc ‖y‖ ≤ ε * Real.sqrt n := hy_norm
                    _ < (1 / (Real.sqrt n + 1)) * Real.sqrt n := by
                        apply mul_lt_mul_of_pos_right hε_lt_bound hsqrt_pos
                    _ = Real.sqrt n / (Real.sqrt n + 1) := by ring
                    _ < 1 := by
                        rw [div_lt_one h_denom_pos]
                        linarith
              have h_norm_diff : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by
                calc ‖x‖ - ‖y‖ = ‖x‖ + (- ‖y‖) := by ring
                  _ ≤ ‖x - y‖ + ‖y‖ + (-‖y‖) := by linarith [norm_sub_norm_le x y]
                  _ = ‖x - y‖ := by ring
              linarith
            have hg_xy : g (x - y) = 0 := by
              by_contra h_ne
              exact hxy (subset_closure (Function.mem_support.mpr h_ne))
            simp [hg_xy]
          · have h_mol_zero : stdMollifierPi n ε y = 0 := Function.notMem_support.mp hy_supp
            simp [h_mol_zero]
        rw [h_integrand_zero, integral_zero]
      linarith
    have h_norm_eq_restrict : eLpNorm (mollify ε g - g) 2 (stdGaussianE n) =
        eLpNorm (mollify ε g - g) 2 ((stdGaussianE n).restrict K) := by
      symm
      apply eLpNorm_restrict_eq_of_support_subset
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hx_not_in
      exact hx (h_supp_diff x hx_not_in)
    rw [h_norm_eq_restrict]
    have h_supp_diff' : ∀ x, x ∉ K → mollify ε g x - g x = 0 := fun x hx => by
      have := h_supp_diff x hx
      simp only [Pi.sub_apply] at this
      exact this
    calc eLpNorm (mollify ε g - g) 2 ((stdGaussianE n).restrict K)
        ≤ eLpNorm (fun _ => η) 2 ((stdGaussianE n).restrict K) := by
          apply eLpNorm_mono_ae
          filter_upwards with x
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos]
          simp only [Pi.sub_apply]
          by_cases hx_in : x ∈ K
          · specialize h_pointwise x hx_in
            rw [dist_eq_norm, Real.norm_eq_abs] at h_pointwise
            exact le_of_lt h_pointwise
          · rw [h_supp_diff' x hx_in, abs_zero]
            exact hη_pos.le
      _ = ENNReal.ofReal |η| * ((stdGaussianE n).restrict K Set.univ) ^ (1/2 : ℝ) := by
          have h_μ_ne_zero : (stdGaussianE n).restrict K ≠ 0 := by
            intro h_eq_zero
            have : (stdGaussianE n).restrict K Set.univ = 0 := by simp [h_eq_zero]
            rw [Measure.restrict_apply_univ] at this
            exact hμK_pos.ne' this
          have h_eq := eLpNorm_const η (by norm_num : (2 : ℝ≥0∞) ≠ 0) h_μ_ne_zero
          simp only [ENNReal.toReal_ofNat] at h_eq
          rw [h_eq]
          congr 1
          exact Real.enorm_eq_ofReal_abs η
      _ = ENNReal.ofReal η * (stdGaussianE n K) ^ (1/2 : ℝ) := by
          rw [abs_of_pos hη_pos, Measure.restrict_apply_univ]
      _ ≤ δ := by
          rw [hη_def]
          have h_denom_pos : 0 < 2 * (stdGaussianE n K).toReal.sqrt + 1 := by linarith [h_sqrt_pos]
          have h1 : (stdGaussianE n K) ^ (1/2 : ℝ) =
              ENNReal.ofReal ((stdGaussianE n K).toReal.sqrt) := by
            have h_rpow_ne_top : (stdGaussianE n K) ^ (1/2 : ℝ) ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/2) hμK_finite.ne
            rw [Real.sqrt_eq_rpow]
            rw [ENNReal.toReal_rpow]
            exact (ENNReal.ofReal_toReal h_rpow_ne_top).symm
          rw [h1]
          rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ δr / (2 * (stdGaussianE n K).toReal.sqrt + 1))]
          calc ENNReal.ofReal (δr / (2 * (stdGaussianE n K).toReal.sqrt + 1) * (stdGaussianE n K).toReal.sqrt)
              ≤ ENNReal.ofReal δr := by
                apply ENNReal.ofReal_le_ofReal
                calc (δr / (2 * (stdGaussianE n K).toReal.sqrt + 1)) * (stdGaussianE n K).toReal.sqrt
                    = δr * ((stdGaussianE n K).toReal.sqrt / (2 * (stdGaussianE n K).toReal.sqrt + 1)) := by ring
                  _ ≤ δr * 1 := by
                      apply mul_le_mul_of_nonneg_left _ hδr_pos.le
                      rw [div_le_one h_denom_pos]
                      calc (stdGaussianE n K).toReal.sqrt
                          ≤ 2 * (stdGaussianE n K).toReal.sqrt := by linarith [h_sqrt_pos]
                        _ ≤ 2 * (stdGaussianE n K).toReal.sqrt + 1 := by linarith
                  _ = δr := mul_one _
            _ = δ := ENNReal.ofReal_toReal hδ_ne_top
end GaussianSobolev
