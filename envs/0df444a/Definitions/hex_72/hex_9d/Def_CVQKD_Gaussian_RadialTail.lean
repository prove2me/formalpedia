-- Prove2me | Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
-- name    : CVQKD_Gaussian_RadialTail
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:04:36.436109+00:00
-- url     : https://prove2.me/theorems/729dd383-5076-5ef4-ac61-8061d13c9171
-- title:
--   CVQKD definitions for Gaussian / RadialTail
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Gaussian.RadialTail` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # The p=q=2 scalar radial-tail theorem The integrand is the literal degree probability times the radial density in Section 3 of the manuscript. Integrability, singular endpoint cancellation, finite-sum integration, the union bound and exact beta normalization are proved. The result includes the literal half-open omitted domain and the exact original prefactor. No coherent-state resolution or operator theorem is assumed here. Specifically, it provides `aN`, `aN_nonneg`, `continuous_radialMajorant`, `degreeCoefficient`, `degreeProbability`, `measurable_radialSectorDensity`, `omittedRegion`, `radialDensity`, `radialMajorant`, `radialOmittedIntegral`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian de Finetti scalar tail bounds, regularized beta integrals, and coherent-state mixtures layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Gaussian.RadialTail` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/RadialTail.lean#L22-L288

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Binomial

/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace CVQKD.Gaussian

/-- The literal constant a_n in the manuscript; all subtractions here are real. -/
def aN (n : ℕ) : ℝ := ((n : ℝ) - 1) * ((n : ℝ) - 2)^2 * ((n : ℝ) - 3)
def degreeCoefficient (n j : ℕ) : ℝ := ((n + j - 1).choose j : ℝ)
/-- Equation (pk), with the original negative-binomial coefficients. -/
def degreeProbability (n k : ℕ) (x y : ℝ) : ℝ :=
  (1-x)^n * (1-y)^n * ∑ j ∈ Finset.range (k+1),
    degreeCoefficient n j * degreeCoefficient n (k-j) * x^j * y^(k-j)
/-- Equation (radial), not a renormalised probability density. -/
def radialDensity (n : ℕ) (x y : ℝ) : ℝ :=
  aN n * (x-y)^2 / (2 * (1-x)^4 * (1-y)^4)
def radialSectorDensity (n k : ℕ) (z : ℝ × ℝ) : ℝ :=
  degreeProbability n k z.1 z.2 * radialDensity n z.1 z.2
def unitSquare : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
/-- Exactly the omitted part of the unit square, without double counting. -/
def omittedRegion (η : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ unitSquare | η < z.1 ∨ η < z.2}
def radialTail (n k : ℕ) (η : ℝ) : ℝ :=
  ∫ z in omittedRegion η, radialSectorDensity n k z ∂(volume.prod volume)

def radialMajorant (n k : ℕ) (z : ℝ × ℝ) : ℝ :=
  aN n / 2 * ∑ j ∈ Finset.range (k+1),
    degreeCoefficient n j * degreeCoefficient n (k-j) *
      betaDensity n j z.1 * betaDensity n (k-j) z.2

theorem aN_nonneg {n : ℕ} (hn : 4 ≤ n) : 0 ≤ aN n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold aN
  exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)

@[fun_prop] theorem continuous_radialMajorant (n k : ℕ) :
    Continuous (radialMajorant n k) := by
  unfold radialMajorant
  fun_prop

@[fun_prop] theorem measurable_radialSectorDensity (n k : ℕ) :
    Measurable (radialSectorDensity n k) := by
  unfold radialSectorDensity degreeProbability radialDensity
  fun_prop

/-- The manuscript's literal [0,1)^2\[0,η]^2 omitted-domain integral. -/
def radialOmittedIntegral (n k : ℕ) (η : ℝ) : ℝ :=
  ∫ z in (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) \ (Icc 0 η ×ˢ Icc 0 η),
    radialSectorDensity n k z ∂(volume.prod volume)

end CVQKD.Gaussian


