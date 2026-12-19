-- Prove2me | Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
-- name    : CVQKD_Discrete_Assembly_Pointwise
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:43.57893+00:00
-- url     : https://prove2.me/theorems/38afcefd-88cf-5b05-80c3-25a291d6f75d
-- title:
--   CVQKD definitions for Discrete / Assembly / Pointwise
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Assembly.Pointwise` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `prefactor`, `prefactor_nonnegative` (2 declarations in total).
--
--   Mathematically, these definitions belong to the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Assembly.Pointwise` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Pointwise.lean#L22-L28

import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression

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

def prefactor (n : ℕ) (L : Levels m →L[ℂ] Levels m) (R : ℝ) :=
  Real.pi^n * filterConstant n L R

theorem prefactor_nonnegative (L : Levels m →L[ℂ] Levels m) {R : ℝ} (hR : 0 < R) :
    0 ≤ prefactor n L R := by
  unfold prefactor filterConstant frameConstant
  positivity

end CVQKD.Discrete


