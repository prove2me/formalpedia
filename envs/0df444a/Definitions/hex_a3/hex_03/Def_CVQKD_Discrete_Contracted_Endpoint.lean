-- Prove2me | Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
-- name    : CVQKD_Discrete_Contracted_Endpoint
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:43.856403+00:00
-- url     : https://prove2.me/theorems/a303e981-c5a2-5b4e-b708-556a98894651
-- title:
--   CVQKD definitions for Discrete / Contracted / Endpoint
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Contracted.Endpoint` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `radialFactor` (1 declaration in total).
--
--   Mathematically, these definitions belong to the radial-copy contraction operators, radial budgets, and contracted trace-distance bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Contracted.Endpoint` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Contracted/Endpoint.lean#L22-L23

import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_f5.hex_fc.Def_CVQKD_Discrete_Projection_Witness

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

variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

def radialFactor (n K q : ℕ) (η R : ℝ) (L : Levels m →L[ℂ] Levels m) :=
  radialBudget n K q η * filterConstant n L R

end CVQKD.Discrete


