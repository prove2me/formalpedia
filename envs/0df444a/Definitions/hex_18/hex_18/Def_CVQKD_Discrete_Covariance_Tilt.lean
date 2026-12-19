-- Prove2me | Definitions.hex_18.hex_18.Def_CVQKD_Discrete_Covariance_Tilt
-- name    : CVQKD_Discrete_Covariance_Tilt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:31:52.587867+00:00
-- url     : https://prove2.me/theorems/1818480a-158b-52c2-a130-d9324bb33270
-- title:
--   CVQKD definitions for Discrete / Covariance / Tilt
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Tilt` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `tiltCenter`, `tiltOffset`, `tilt_valid` (3 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Tilt` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Tilt.lean#L19-L27

import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect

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

def tiltCenter (r : ℝ) (m : ℂ) : ℂ := ↑(r⁻¹ - 1) * m

def tiltOffset (r : ℝ) (m : ℂ) : ℝ := (r⁻¹ - 1) * ‖m‖^2

theorem tilt_valid {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) :
    ValidTilt r⁻¹ (tiltCenter r m) := by
  rcases h1.eq_or_lt with rfl|h'
  · exact Or.inr (by simp [tiltCenter])
  exact Or.inl (one_lt_inv₀ h |>.mpr h')

end CVQKD.Discrete


