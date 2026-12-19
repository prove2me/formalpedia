-- Prove2me | Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
-- name    : CVQKD_Discrete_Covariance_Moment
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:44.173513+00:00
-- url     : https://prove2.me/theorems/f6ecf1f8-a8bf-5d4d-8ba8-d05fad1c0be6
-- title:
--   CVQKD definitions for Discrete / Covariance / Moment
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Moment` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `columnMoment`, `columnMoment_nonneg` (2 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Moment` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Moment.lean#L19-L28

import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns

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

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

def columnMoment (R x : ℝ) (p : I → ℝ) (v : I → H) (q : J → ℝ) (w : J → H)
    (i : I) (j : J) : ℝ :=
  (q j / (R*p i))^x * (‖inner ℂ (w j) (v i)‖^2 / p i)

omit [CompleteSpace H] in
theorem columnMoment_nonneg {R : ℝ} (hR : 0 < R) (x : ℝ) (p : I → ℝ) (v : I → H)
    (q : J → ℝ) (w : J → H) {i : I} {j : J} (hp : 0 ≤ p i) (hq : 0 ≤ q j) :
    0 ≤ columnMoment R x p v q w i j := by
  unfold columnMoment
  positivity

end CVQKD.Discrete


