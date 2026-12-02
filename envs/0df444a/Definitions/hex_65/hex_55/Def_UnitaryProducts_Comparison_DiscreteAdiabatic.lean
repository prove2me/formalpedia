-- Prove2me | Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
-- name    : UnitaryProducts_Comparison_DiscreteAdiabatic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:10:38.773537+00:00
-- url     : https://prove2.me/theorems/65553ce2-26e6-5940-a1d8-6aeb650857c4
-- title:
--   Discrete Adiabatic
-- statement:
--   Definitions and structural lemmas for Discrete Adiabatic, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/DiscreteAdiabatic.lean

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Complex Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


