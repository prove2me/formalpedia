-- Prove2me | Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
-- name    : UnitaryProducts_Approximation_LevelPartitions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:05:55.382387+00:00
-- url     : https://prove2.me/theorems/3b08c488-2ed9-510f-96f8-d6f7ef343447
-- title:
--   Level Partitions
-- statement:
--   Definitions and structural lemmas for Level Partitions, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/LevelPartitions.lean

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
structure Gauge (H : ℝ → 𝕄) (φ : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The gauge is nondecreasing on `[a, b]`. -/
  mono : MonotoneOn φ (Icc a b)
  /-- Increments of `H` are dominated by increments of the gauge. -/
  dominates : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖H t - H s‖ ≤ φ t - φ s
end UnitaryProducts


