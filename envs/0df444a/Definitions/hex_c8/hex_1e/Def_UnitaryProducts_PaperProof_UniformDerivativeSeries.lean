-- Prove2me | Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
-- name    : UnitaryProducts_PaperProof_UniformDerivativeSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:32:42.101649+00:00
-- url     : https://prove2.me/theorems/c81e0488-e14b-5af3-aca1-881b7e771366
-- title:
--   Uniform Derivative Series
-- statement:
--   Definitions and structural lemmas for Uniform Derivative Series, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformDerivativeSeries.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


