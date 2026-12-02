-- Prove2me | Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
-- name    : UnitaryProducts_Corrector_PowerSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:14:58.927742+00:00
-- url     : https://prove2.me/theorems/9b9020b2-65ab-55e4-bcf7-ca13343caefc
-- title:
--   Power Series
-- statement:
--   Definitions and structural lemmas for Power Series, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PowerSeries.lean

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
namespace UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
end UnitaryProducts.Corrector
namespace UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


