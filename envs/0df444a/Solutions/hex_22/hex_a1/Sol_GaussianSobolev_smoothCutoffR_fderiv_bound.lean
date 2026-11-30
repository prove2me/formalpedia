-- Prove2me | solution 1 for GaussianSobolev.smoothCutoffR_fderiv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:22.011336+00:00
-- url     : https://prove2.me/submissions/c4dc99ad-4582-42f7-8723-bc224e0f9287

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Theorems.hex_1d.hex_2d.Thm_GaussianSobolev_smoothCutoff_deriv_bounded
import Theorems.hex_06.hex_51.Thm_GaussianSobolev_fderiv_norm_div_bound
import Theorems.hex_c1.hex_17.Thm_GaussianSobolev_smoothCutoffR_eq_one_of_norm_le
import Theorems.hex_c4.hex_88.Thm_GaussianSobolev_smoothCutoff_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E n, ‖fderiv ℝ (smoothCutoffR R) x‖ ≤ C / R := by
  -- Get the bound C from smoothCutoff_deriv_bounded
  obtain ⟨C, hC_pos, hC_bound⟩ := smoothCutoff_deriv_bounded
  use C
  constructor
  · exact hC_pos
  · intro x
    -- Case split: either ‖x‖ < R (locally constant) or ‖x‖ ≥ R (use chain rule)
    by_cases hxR : ‖x‖ < R
    · -- Case: ‖x‖ < R, smoothCutoffR R is locally constant = 1 near x
      have h_eq : ∀ᶠ y in nhds x, smoothCutoffR R y = 1 := by
        have hradius : 0 < R - ‖x‖ := by linarith
        refine Metric.eventually_nhds_iff.mpr ⟨R - ‖x‖, hradius, ?_⟩
        intro y hy
        apply smoothCutoffR_eq_one_of_norm_le hR
        rw [dist_eq_norm] at hy
        have hcalc : ‖y‖ < R := calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
          _ < ‖x‖ + (R - ‖x‖) := add_lt_add_right hy ‖x‖
          _ = R := by ring
        exact le_of_lt hcalc
      have hfderiv_eq : fderiv ℝ (smoothCutoffR R) x = 0 := by
        have hconst : fderiv ℝ (fun _ : E n => (1 : ℝ)) x = 0 := by simp
        exact Filter.EventuallyEq.fderiv_eq (h_eq.mono fun y hy => hy) |>.trans hconst
      rw [hfderiv_eq, norm_zero]
      exact div_nonneg (le_of_lt hC_pos) (le_of_lt hR)
    · -- Case: ‖x‖ ≥ R, use chain rule
      push Not at hxR
      -- smoothCutoffR R x = smoothCutoff (‖x‖ / R)
      -- By chain rule: fderiv = (deriv smoothCutoff at ‖x‖/R) ∘ fderiv(‖·‖/R)
      have hx_ne : x ≠ 0 := by
        intro habs
        rw [habs, norm_zero] at hxR
        linarith
      -- Differentiability of components
      have h_norm_diff : DifferentiableAt ℝ (fun y : E n => ‖y‖ / R) x := by
        have h1 : DifferentiableAt ℝ (fun y : E n => ‖y‖) x :=
          (contDiffAt_norm ℝ hx_ne).differentiableAt WithTop.top_ne_zero
        have h2 : DifferentiableAt ℝ (fun y : E n => ‖y‖ * R⁻¹) x := h1.mul_const R⁻¹
        convert h2 using 1
        ext y
        rw [div_eq_mul_inv]
      have h_cutoff_diff : DifferentiableAt ℝ smoothCutoff (‖x‖ / R) :=
        smoothCutoff_contDiff.differentiable (WithTop.coe_ne_zero.mpr WithTop.top_ne_zero) (‖x‖ / R)
      -- Chain rule
      have hchain : fderiv ℝ (smoothCutoffR R) x =
          fderiv ℝ smoothCutoff (‖x‖ / R) ∘L fderiv ℝ (fun y : E n => ‖y‖ / R) x := by
        unfold smoothCutoffR
        exact fderiv_comp x h_cutoff_diff h_norm_diff
      rw [hchain]
      -- Bound the composition
      calc ‖fderiv ℝ smoothCutoff (‖x‖ / R) ∘L fderiv ℝ (fun y : E n => ‖y‖ / R) x‖
          ≤ ‖fderiv ℝ smoothCutoff (‖x‖ / R)‖ * ‖fderiv ℝ (fun y : E n => ‖y‖ / R) x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * (1 / R) := by
            apply mul_le_mul
            · -- ‖fderiv ℝ smoothCutoff (‖x‖ / R)‖ ≤ C
              -- fderiv of scalar function = deriv times identity
              have heq : fderiv ℝ smoothCutoff (‖x‖ / R) = (deriv smoothCutoff (‖x‖ / R)) • (1 : ℝ →L[ℝ] ℝ) := by
                ext
                simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
                rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
              rw [heq, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
              calc |deriv smoothCutoff (‖x‖ / R)| = ‖deriv smoothCutoff (‖x‖ / R)‖ := (Real.norm_eq_abs _).symm
                _ ≤ C := hC_bound (‖x‖ / R)
            · exact fderiv_norm_div_bound hR x
            · exact norm_nonneg _
            · exact le_of_lt hC_pos
        _ = C / R := by ring
end GaussianSobolev
