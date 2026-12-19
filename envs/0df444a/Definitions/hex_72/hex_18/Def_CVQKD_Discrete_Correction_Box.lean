-- Prove2me | Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
-- name    : CVQKD_Discrete_Correction_Box
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:40:39.346249+00:00
-- url     : https://prove2.me/theorems/72187761-1b0d-505a-9304-57322e8690cb
-- title:
--   CVQKD definitions for Discrete / Correction / Box
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Correction.Box` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `IntervalTest`, `intervalFactor` (2 declarations in total).
--
--   Mathematically, these definitions belong to the enclosing-interval endpoint bounds converting interval tests into exact covariance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Correction.Box` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Box.lean#L20-L47

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_b9.hex_16.Def_CVQKD_Discrete_Correction_Interval
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

def intervalFactor (Λ : ParameterMatrix) (x u v : ℝ) :=
  marginalPower 1 Λ (1-x) * thermalPower (conditionalRatio Λ) (1+x) /
    (1+opticalSlope u x*coldDrop v x)

def IntervalTest (n : ℕ) (η R δ : ℝ) (G : Set ParameterMatrix) : Prop :=
  ∀ Λ ∈ truncatedDomain η, Λ ∈ G → ∃ x u v : ℝ,
    0 < x ∧ x < 1 ∧ 0 < u ∧ u < 1 ∧
    unconditionalFirstRatio Λ ≤ u ∧ unconditionalSecondRatio Λ ≤ u ∧
    0 ≤ v ∧ v ≤ conditionalRatio Λ ∧ R^(-x) * (intervalFactor Λ x u v)^n ≤ δ

end CVQKD.Discrete


