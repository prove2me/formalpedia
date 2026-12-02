-- Prove2me | Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
-- name    : UnitaryProducts_Comparison_EndpointComparison
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:18:10.010101+00:00
-- url     : https://prove2.me/theorems/0934d027-441d-5efd-b927-314f67ef7c82
-- title:
--   Endpoint Comparison
-- statement:
--   Definitions and structural lemmas for Endpoint Comparison, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointComparison.lean

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory Real
noncomputable section
namespace UnitaryProducts.Dressed
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Dressed


