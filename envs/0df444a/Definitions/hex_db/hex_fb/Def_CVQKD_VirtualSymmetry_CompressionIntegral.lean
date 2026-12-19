-- Prove2me | Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral
-- name    : CVQKD_VirtualSymmetry_CompressionIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:49.557188+00:00
-- url     : https://prove2.me/theorems/dbfbb1c1-d2d7-5e74-9411-5d53e61f1bb0
-- title:
--   CVQKD definitions for VirtualSymmetry / CompressionIntegral
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.CompressionIntegral` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Positive density integration for the actual fixed-copy compression. All operator integrals below are identified in the complete ambient bounded operators. The source trace class is never assumed complete. Specifically, it provides `ambientSandwichCLM`, `ambientSandwichCLM_apply` (2 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and passive symplectic/unitary invariance layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.CompressionIntegral` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/CompressionIntegral.lean#L19-L25

import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression

/-! Positive density integration for the actual fixed-copy compression.
All operator integrals below are identified in the complete ambient bounded
operators. The source trace class is never assumed complete. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal
open MeasureTheory TopologicalSpace

namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Sandwiching is continuous on the ambient bounded-operator space. -/
def ambientSandwichCLM (A : H →L[ℂ] G) :
    (H →L[ℂ] H) →L[ℝ] (G →L[ℂ] G) :=
  (((compL ℂ G H G).flip A.adjoint).comp (compL ℂ H H G A)).restrictScalars ℝ

@[simp] theorem ambientSandwichCLM_apply (A : H →L[ℂ] G) (T : H →L[ℂ] H) :
    ambientSandwichCLM A T = sandwich A T := rfl

end CVQKD.TraceClass.HermitianTC


