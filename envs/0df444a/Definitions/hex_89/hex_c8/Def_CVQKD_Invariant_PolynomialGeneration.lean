-- Prove2me | Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
-- name    : CVQKD_Invariant_PolynomialGeneration
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:32.780188+00:00
-- url     : https://prove2.me/theorems/89c86d64-3d7e-5453-b202-9cca090c47df
-- title:
--   CVQKD definitions for Invariant / PolynomialGeneration
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.PolynomialGeneration` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `orbitChartPolynomial` (1 declaration in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.PolynomialGeneration` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/PolynomialGeneration.lean#L9-L12

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_33.hex_bc.Def_CVQKD_Invariant_OrbitChart

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

/-- Nonzero chart witness: the first c-minor times the contraction determinant. -/
def orbitChartPolynomial (n : ℕ) (hn : 2 ≤ n) : MvPolynomial (PhysicalModes n) ℂ :=
  Matrix.det (fun i j : Fin 2 => X (Sum.inl (rowSplit n hn (Sum.inl i), j))) *
    Matrix.det (fun i j : Fin 2 => pairPolynomial n i j)

end CVQKD.Invariant


