-- Prove2me | solution 1 for Real.integral_Icc_rpow_mul_one_sub_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:13.657528+00:00
-- url     : https://prove2.me/submissions/24082ff5-7d75-4043-a8b8-4a153ff5234b

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral

set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Real
namespace Real
theorem _root_.solution
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (c - 1) = ProbabilityTheory.beta a c := by
  have hbeta :
      (↑(∫ t in Set.Icc (0 : ℝ) 1,
        t ^ (a - 1) * (1 - t) ^ (c - 1)) : ℂ) =
        Complex.betaIntegral (a : ℂ) (c : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc]
    have hcast :
        (∫ t in Set.Ioc (0 : ℝ) 1,
          (↑(t ^ (a - 1) * (1 - t) ^ (c - 1)) : ℂ)) =
          ↑(∫ t in Set.Ioc (0 : ℝ) 1,
            t ^ (a - 1) * (1 - t) ^ (c - 1)) := integral_ofReal
    rw [← hcast]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have ha_cast : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by norm_num
    have hc_cast : (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) := by norm_num
    have ht_cast : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by norm_num
    rw [ha_cast, hc_cast, ht_cast, ← Complex.ofReal_cpow (le_of_lt ht.1),
      ← Complex.ofReal_cpow (by linarith [ht.2])]
    norm_cast
  apply Complex.ofReal_injective
  rw [hbeta, Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (c : ℂ) (by simpa) (by simpa)]
  simp [ProbabilityTheory.beta, ← Complex.Gamma_ofReal]
end Real
