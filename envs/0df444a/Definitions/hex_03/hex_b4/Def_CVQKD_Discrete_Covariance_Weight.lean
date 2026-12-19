-- Prove2me | Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
-- name    : CVQKD_Discrete_Covariance_Weight
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:33:22.442108+00:00
-- url     : https://prove2.me/theorems/03b4bb1a-3a1b-5530-aee2-688cf7eb8a9c
-- title:
--   CVQKD definitions for Discrete / Covariance / Weight
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Weight` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `oneCost`, `scalar_normalize`, `weightedKernel` (3 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Weight` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Weight.lean#L35-L49

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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

def oneCost (Λ : ParameterMatrix) (x : ℝ) (y : Outcome 1) (k : ℕ × ℕ) (j : ℕ) :=
  columnMoment 1 x (unconditionalWeight Λ) (unconditionalEveColumn Λ)
    (thermalWeight (conditionalRatio Λ)) (oneCopyEveColumn Λ y) k j

def weightedKernel (Λ : ParameterMatrix) (x : ℝ) (z : ℂ) (y : Outcome 1) (k : ℕ × ℕ) :=
  (unconditionalWeight Λ k)^(1-x) *
    ‖inner ℂ (squeezedColumn Λ k) (twoModeCoherent (z,conj (y 0)))‖^2

theorem scalar_normalize {p x : ℝ} (hp : 0 ≤ p) (hx : x < 1) :
    p^(-x) / p * p^2 = p^(1-x) := by
  rcases hp.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow (sub_pos.mpr hx).ne']
    simp
  rw [sub_eq_add_neg,Real.rpow_add he,Real.rpow_one]
  field_simp

end CVQKD.Discrete


