-- Prove2me | Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
-- name    : UnitaryProducts_Matrix_ExponentialEigenvectors
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:05:44.902287+00:00
-- url     : https://prove2.me/theorems/0b6e9e01-1373-5e6e-bd20-25b2de6e97bf
-- title:
--   Exponential Eigenvectors
-- statement:
--   Definitions and structural lemmas for Exponential Eigenvectors, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Matrix/ExponentialEigenvectors.lean

module
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open scoped Matrix
open NormedSpace Complex Set Real
namespace UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


