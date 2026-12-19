-- Prove2me | Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
-- name    : CVQKD_Components_OneModeDisplacedThermal
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:32.546204+00:00
-- url     : https://prove2.me/theorems/2a2f960b-6ed3-5b6b-848a-f9a3f9d2776c
-- title:
--   CVQKD definitions for Components / OneModeDisplacedThermal
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneModeDisplacedThermal` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The full off-diagonal kernel and eigenvectors of the constructed displaced thermal operator. Identification with the actual conditional state is separate. Specifically, it provides `displacedThermalKernel`, `displacedThermalOperator` (2 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneModeDisplacedThermal` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneModeDisplacedThermal.lean#L11-L34

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! The full off-diagonal kernel and eigenvectors of the constructed displaced
thermal operator. Identification with the actual conditional state is separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def displacedThermalOperator (r : ℝ) (m : ℂ) : HermitianTC (Space (Fin 1)) :=
  sandwichMap (displacement m).toLinearIsometry.toContinuousLinearMap (thermalOperator r)

def displacedThermalKernel (r : ℝ) (m z w : ℂ) : ℂ :=
  ((1 - r : ℝ) : ℂ) * Complex.exp (
    -((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 + (r : ℂ) * conj z * w +
      ((1 - r : ℝ) : ℂ) * (conj z * m + conj m * w) -
      ((1 - r : ℝ) : ℂ) * ((‖m‖ ^ 2 : ℝ) : ℂ))

end CVQKD.Components


