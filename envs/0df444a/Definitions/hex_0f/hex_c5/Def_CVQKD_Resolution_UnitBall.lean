-- Prove2me | Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
-- name    : CVQKD_Resolution_UnitBall
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:36.223382+00:00
-- url     : https://prove2.me/theorems/0fc576e1-921b-5180-8222-e7848f45165e
-- title:
--   CVQKD definitions for Resolution / UnitBall
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.UnitBall` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact ordinary-Lebesgue integration on the two-complex-dimensional unit ball. The unit-ball weight (1-‖z‖²)^m is integrable for every natural m, with literal mass π²/((m+1)(m+2)). All nonconstant centered holomorphic monomials vanish; finite polynomial induction gives the weighted mean-value identity. Coordinate measure preservation is proved explicitly. No matrix-ball reproducing identity or projected coherent resolution is assumed here. Specifically, it provides `TwoComplex`, `twoComplexProdIsometry`, `twoComplexProdIsometry_apply`, `twoComplex_ball_volume`, `twoComplex_real_finrank`, `twoComplex_volume_preserving_coordinates`, `twoComplex_volume_preserving_pair` (7 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.UnitBall` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/UnitBall.lean#L21-L54

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.Topology.Algebra.MvPolynomial

/-! Exact ordinary-Lebesgue integration on the two-complex-dimensional unit ball.
The unit-ball weight (1-‖z‖²)^m is integrable for every natural m, with literal
mass π²/((m+1)(m+2)). All nonconstant centered holomorphic monomials vanish;
finite polynomial induction gives the weighted mean-value identity.
Coordinate measure preservation is proved explicitly. No matrix-ball
reproducing identity or projected coherent resolution is assumed here. -/

noncomputable section
open MeasureTheory Set Metric
open scoped BigOperators
namespace CVQKD.Resolution
abbrev TwoComplex := EuclideanSpace ℂ (Fin 2)

@[simp] theorem twoComplex_real_finrank : Module.finrank ℝ TwoComplex = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ TwoComplex]
  norm_num

def twoComplexProdIsometry : TwoComplex ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℂ)).trans
    ((LinearEquiv.finTwoArrow ℝ ℂ).trans (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).symm)
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, LinearEquiv.finTwoArrow]

@[simp] theorem twoComplexProdIsometry_apply (z : TwoComplex) :
    twoComplexProdIsometry z = WithLp.toLp 2 (z 0, z 1) := rfl

theorem twoComplex_volume_preserving_pair :
    MeasurePreserving (fun z : TwoComplex => (z 0, z 1)) := by
  exact (WithLp.volume_preserving_ofLp ℂ ℂ).comp twoComplexProdIsometry.measurePreserving

theorem twoComplex_volume_preserving_coordinates :
    MeasurePreserving (fun z : TwoComplex => (fun i => z i)) := by
  have h := (volume_preserving_finTwoArrow ℂ).symm.comp
    twoComplex_volume_preserving_pair
  convert! h using 1
  funext z i
  fin_cases i <;> rfl

theorem twoComplex_ball_volume :
    (volume : Measure TwoComplex).real (ball 0 1) = Real.pi^2 / 2 := by
  rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  norm_num
  positivity

end CVQKD.Resolution


