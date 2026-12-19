-- Prove2me | Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
-- name    : CVQKD_Gaussian_BetaBinomial
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:07.317668+00:00
-- url     : https://prove2.me/theorems/5c386e62-3d5a-5196-b5f3-18a611ce0c50
-- title:
--   CVQKD definitions for Gaussian / BetaBinomial
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Gaussian.BetaBinomial` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `betaDensity`, `betaDensity_nonneg`, `betaIntegral`, `betaSurvival`, `betaTail`, `betaTail_eq_integral_Ioo`, `betaTail_nonneg`, `continuous_betaDensity`, `intervalIntegrable_betaDensity`, `regularizedBeta`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian de Finetti scalar tail bounds, regularized beta integrals, and coherent-state mixtures layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Gaussian.BetaBinomial` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/BetaBinomial.lean#L10-L198

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Bernstein

noncomputable section
open MeasureTheory Set Polynomial
open scoped BigOperators
namespace CVQKD.Gaussian

/-- The integer beta density occurring in the radial estimate. -/
def betaDensity (n j : ℕ) (t : ℝ) : ℝ := t ^ j * (1 - t) ^ (n - 4)

def betaIntegral (n j : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, betaDensity n j t

def betaTail (n j : ℕ) (η : ℝ) : ℝ := ∫ t in η..1, betaDensity n j t

def betaSurvival (n j : ℕ) (η : ℝ) : ℝ := betaTail n j η / betaIntegral n j

 def cumulativePolynomial (N j : ℕ) : ℝ[X] :=
  ∑ r ∈ Finset.range (j + 1), bernsteinPolynomial ℝ N r

@[fun_prop] theorem continuous_betaDensity (n j : ℕ) : Continuous (betaDensity n j) := by
  unfold betaDensity
  fun_prop

theorem intervalIntegrable_betaDensity (n j : ℕ) (a b : ℝ) :
    IntervalIntegrable (betaDensity n j) volume a b :=
  (continuous_betaDensity n j).intervalIntegrable a b

theorem betaTail_eq_integral_Ioo (n j : ℕ) {η : ℝ} (hη : η ≤ 1) :
    betaTail n j η = ∫ t in Ioo η 1, betaDensity n j t := by
  rw [betaTail, intervalIntegral.integral_of_le hη, integral_Ioc_eq_integral_Ioo]

/-- Positivity on the unit interval, independently of the shape restriction. -/
theorem betaDensity_nonneg (n j : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ betaDensity n j t := by
  unfold betaDensity
  positivity

theorem betaTail_nonneg (n j : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ betaTail n j η := by
  apply intervalIntegral.integral_nonneg hη1
  intro t ht
  exact betaDensity_nonneg n j (hη0.trans ht.1) ht.2

/-- The regularised incomplete beta integral used in the manuscript, with the
same complete integral as the survival denominator. -/
def regularizedBeta (n j : ℕ) (η : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..η, betaDensity n j t) / betaIntegral n j

end CVQKD.Gaussian


