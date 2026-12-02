-- Prove2me | Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
-- name    : UnitaryProducts_Evolution_ExplicitSchedule
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:07:17.27803+00:00
-- url     : https://prove2.me/theorems/6a9cc686-057b-5a92-9520-ad3cb547547f
-- title:
--   Explicit Schedule
-- statement:
--   Definitions and structural lemmas for Explicit Schedule, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def inverseLevelTime (φ : ℝ → ℝ) (T : ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then 0 else if n ≤ j then T else
    sInf {x ∈ Icc 0 T | (j : ℝ) * (φ T - φ 0) / n ≤ φ x - φ 0}
noncomputable def scheduleDuration (t : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if j < n then t (j + 1) - t j else 0
noncomputable def heldProduct (Θ : 𝕄 → 𝕄) (H : ℝ → 𝕄) (n : ℕ) (t : ℕ → ℝ) : 𝕄 :=
  pieceProduct (scheduleDuration t n) (fun j ↦ Θ (H ((t j + t (j + 1)) / 2))) n
end UnitaryProducts


