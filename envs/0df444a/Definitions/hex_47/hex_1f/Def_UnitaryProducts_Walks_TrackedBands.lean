-- Prove2me | Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
-- name    : UnitaryProducts_Walks_TrackedBands
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:25:55.448951+00:00
-- url     : https://prove2.me/theorems/471fa735-4053-553f-a4d5-3c935bf4bcb0
-- title:
--   Tracked Bands
-- statement:
--   Definitions and structural lemmas for Tracked Bands, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/TrackedBands.lean

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def trackedCircularBand (W : ℝ → 𝕄) (α β g : ℝ → ℝ) : Prop :=
  ContinuousOn α (Icc (0:ℝ) 1) ∧ ContinuousOn β (Icc (0:ℝ) 1) ∧
  ContinuousOn g (Icc (0:ℝ) 1) ∧
  ∀ s ∈ Icc (0:ℝ) 1,
    0<g s ∧ α s<β s ∧ β s<α s+2*π ∧
    Complex.exp (-I*(α s:ℂ)) ∉ spectrum ℂ (W s) ∧
    Complex.exp (-I*(β s:ℂ)) ∉ spectrum ℂ (W s) ∧
    (∃ θ ∈ Ioo (α s) (β s), Complex.exp (-I*(θ:ℂ)) ∈ spectrum ℂ (W s)) ∧
    (∃ θ ∈ Ioo (β s) (α s+2*π), Complex.exp (-I*(θ:ℂ)) ∈ spectrum ℂ (W s)) ∧
    ∀ x y, x ∈ Ioo (α s) (β s) → y ∈ Ioo (β s) (α s+2*π) →
      Complex.exp (-I*(x:ℂ)) ∈ spectrum ℂ (W s) →
      Complex.exp (-I*(y:ℂ)) ∈ spectrum ℂ (W s) →
      g s ≤ min (y-x) (2*π-(y-x))
end UnitaryProducts.Paper


