-- Prove2me | Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
-- name    : UnitaryProducts_Evolution_Regulated
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:06:28.18197+00:00
-- url     : https://prove2.me/theorems/4c8a1d4d-e67d-559b-bc4a-17b7f1fcbb83
-- title:
--   Regulated
-- statement:
--   Definitions and structural lemmas for Regulated, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Regulated.lean

module
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def Regulated (H : ℝ → 𝕄) (a b : ℝ) : Prop :=
  (∀ t ∈ Ico a b, ∃ L, Tendsto H (𝓝[>] t) (𝓝 L)) ∧
    (∀ t ∈ Ioc a b, ∃ L, Tendsto H (𝓝[<] t) (𝓝 L))
end UnitaryProducts


