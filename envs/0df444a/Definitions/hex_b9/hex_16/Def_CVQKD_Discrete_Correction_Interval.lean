-- Prove2me | Definitions.hex_b9.hex_16.Def_CVQKD_Discrete_Correction_Interval
-- name    : CVQKD_Discrete_Correction_Interval
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:40:16.674292+00:00
-- url     : https://prove2.me/theorems/b9166f08-1d01-52ed-94ea-9910e533e7d1
-- title:
--   CVQKD definitions for Discrete / Correction / Interval
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Correction.Interval` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `opticalSlope`, `slope_pos` (2 declarations in total).
--
--   Mathematically, these definitions belong to the enclosing-interval endpoint bounds converting interval tests into exact covariance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Correction.Interval` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Interval.lean#L19-L26

import Definitions.hex_bc.hex_86.Def_CVQKD_Discrete_Correction_Derivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def opticalSlope (u x : ℝ) := (1-u)*(1-u^x) / (u^x-u)

theorem slope_pos {x u : ℝ} (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) (hu' : u < 1) :
    0 < opticalSlope u x := by
  have hh := Real.rpow_lt_rpow_of_exponent_gt hu hu' hx'
  rw [Real.rpow_one] at hh
  exact div_pos (mul_pos (sub_pos.mpr hu') (sub_pos.mpr (Real.rpow_lt_one hu.le hu' hx)))
    (sub_pos.mpr hh)

end CVQKD.Discrete


