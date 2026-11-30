-- Prove2me | solution 1 for integrableOn_sqrt_neg_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:51.586863+00:00
-- url     : https://prove2.me/submissions/e1f97333-3255-4601-b967-c6f5274c3656

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_32.hex_aa.Thm_sqrt_eq_rpow_half

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution :
    MeasureTheory.IntegrableOn (fun u => Real.sqrt (-Real.log u)) (Set.Ioo (0 : ℝ) 1) volume := by
  -- First establish the image relationship
  have h_image : Set.image (fun t => Real.exp (-t)) (Set.Ioi 0) = Set.Ioo 0 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    · intro ⟨hu_pos, hu_lt⟩
      exact ⟨-Real.log u, by rw [neg_pos, Real.log_neg_iff hu_pos]; exact hu_lt,
             by rw [neg_neg, Real.exp_log hu_pos]⟩
  rw [← h_image]
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi
      (fun x _ => by
        have : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa [mul_comm] using (hasDerivAt_neg x).exp
        exact this.hasDerivWithinAt)
      (fun x _ y _ hxy => by
        have := Real.exp_injective hxy
        linarith)]
  have h_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      |-(Real.exp (-t))| • Real.sqrt (-Real.log (Real.exp (-t))) =
      Real.sqrt t * Real.exp (-t) := by
    intro t _
    simp only [abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg, smul_eq_mul, mul_comm]
  have h_eq' : Set.EqOn (fun x => |-(Real.exp (-x))| • Real.sqrt (-Real.log (Real.exp (-x))))
      (fun t => Real.sqrt t * Real.exp (-t)) (Set.Ioi 0) := h_eq
  rw [MeasureTheory.integrableOn_congr_fun h_eq' measurableSet_Ioi]
  -- Use Gamma function integrability: exp(-x) * x^(s-1) is integrable on Ioi 0 for s > 0
  -- For s = 3/2, we get √x * exp(-x) is integrable
  have h_gamma := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3/2)
  -- h_gamma says exp(-x) * x^(1/2) is integrable on Ioi 0
  have h_eq'' : Set.EqOn (fun t => Real.sqrt t * Real.exp (-t))
      (fun x => Real.exp (-x) * x ^ ((3 : ℝ)/2 - 1)) (Set.Ioi 0) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    show Real.sqrt t * Real.exp (-t) = Real.exp (-t) * t ^ ((3 : ℝ)/2 - 1)
    have hsqrt : Real.sqrt t = t ^ ((2 : ℝ)⁻¹) := sqrt_eq_rpow_half t
    have hexp : (3 : ℝ) / 2 - 1 = (2 : ℝ)⁻¹ := by norm_num
    rw [hsqrt, hexp, mul_comm]
  rw [MeasureTheory.integrableOn_congr_fun h_eq'' measurableSet_Ioi]
  exact h_gamma
