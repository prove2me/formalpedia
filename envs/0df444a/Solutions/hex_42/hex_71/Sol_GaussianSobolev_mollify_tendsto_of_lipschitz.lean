-- Prove2me | solution 1 for GaussianSobolev.mollify_tendsto_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:54:09.230304+00:00
-- url     : https://prove2.me/submissions/d8c8c218-f651-415d-9905-098ccb61fc58

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_68.hex_2b.Thm_GaussianSobolev_mollify_dist_le_of_lipschitz
import Theorems.hex_a9.hex_85.Thm_GaussianSobolev_tendsto_integral_norm_mul_stdMollifierPi
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x : E n) :
    Filter.Tendsto (fun ε => mollify ε f x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  -- Use the convergence of the first moment integral
  have h_int_tendsto := tendsto_integral_norm_mul_stdMollifierPi (n := n)
  rw [Metric.tendsto_nhdsWithin_nhds] at h_int_tendsto
  -- Get ε₀ such that L * ∫ ‖z‖ * ρ_ε < δ for ε < ε₀
  obtain ⟨ε₀, hε₀_pos, hε₀_bound⟩ := h_int_tendsto (δ / (L + 1)) (by positivity)
  use ε₀
  constructor
  · exact hε₀_pos
  · intro ε hε_mem hε_dist
    have hε_pos : 0 < ε := hε_mem
    have h_int_small := hε₀_bound hε_mem hε_dist
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun z =>
        mul_nonneg (norm_nonneg _) (stdMollifierPi_nonneg ε hε_pos z))] at h_int_small
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc dist (mollify ε f x) (f x)
        ≤ L * ∫ z : E n, ‖z‖ * stdMollifierPi n ε z := mollify_dist_le_of_lipschitz hε_pos hf x
      _ ≤ (↑L + 1) * ∫ z : E n, ‖z‖ * stdMollifierPi n ε z := by
          apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun z =>
              mul_nonneg (norm_nonneg _) (stdMollifierPi_nonneg ε hε_pos z))
          linarith
      _ < (↑L + 1) * (δ / (↑L + 1)) := by
          apply mul_lt_mul_of_pos_left h_int_small hL1_pos
      _ = δ := by field_simp
end GaussianSobolev
