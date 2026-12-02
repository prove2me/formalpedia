-- Prove2me | Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
-- name    : UnitaryProducts_Approximation_VariationGauge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:06:22.36952+00:00
-- url     : https://prove2.me/theorems/da9a3a74-19c4-51ce-b375-c868f169ef97
-- title:
--   Variation Gauge
-- statement:
--   Definitions and structural lemmas for Variation Gauge, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationGauge.lean

module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open Set
open scoped Matrix.Norms.L2Operator NNReal ENNReal
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def variationGauge (H : ℝ → 𝕄) (a t : ℝ) : ℝ :=
  (eVariationOn H (Icc a t)).toReal
end UnitaryProducts


