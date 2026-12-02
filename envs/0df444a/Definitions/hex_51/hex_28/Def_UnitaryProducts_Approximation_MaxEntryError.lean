-- Prove2me | Definitions.hex_51.hex_28.Def_UnitaryProducts_Approximation_MaxEntryError
-- name    : UnitaryProducts_Approximation_MaxEntryError
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:15:44.17075+00:00
-- url     : https://prove2.me/theorems/512865fd-960e-551a-960a-bda8cd2403db
-- title:
--   Max Entry Error
-- statement:
--   Definitions and structural lemmas for Max Entry Error, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MaxEntryError.lean

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_4a.hex_84.Def_UnitaryProducts_Approximation_EntryError
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set WithLp
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


