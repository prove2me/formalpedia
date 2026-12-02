-- Prove2me | Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
-- name    : UnitaryProducts_Corrector_SeriesIdentity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:14:15.052601+00:00
-- url     : https://prove2.me/theorems/f7a47034-38dc-51e2-95d5-040ea69b7a1d
-- title:
--   Series Identity
-- statement:
--   Definitions and structural lemmas for Series Identity, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeriesIdentity.lean

module
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set UnitaryProducts.Corrector MeasureTheory Real
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


