-- Prove2me | Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
-- name    : SeveralComplexVariables_PolydiscTaylor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:18:47.129892+00:00
-- url     : https://prove2.me/theorems/29a04a3d-3e0a-43a9-8c59-3d8ac6e5e763
-- title:
--   Polydisc Taylor
-- statement:
--   Definitions and structural lemmas for Polydisc Taylor, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
namespace SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
def holomorphicTaylorSeries (f : (Fin d → ℂ) → ℂ) (c : Fin d → ℂ) : MvPowerSeries (Fin d) ℂ :=
  fun m => (∏ i, (m i).factorial : ℂ)⁻¹ * multiIndexDeriv m f c
end SeveralComplexVariables
end


