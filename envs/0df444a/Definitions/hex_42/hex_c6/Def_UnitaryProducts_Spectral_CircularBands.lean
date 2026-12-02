-- Prove2me | Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
-- name    : UnitaryProducts_Spectral_CircularBands
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:26:52.8547+00:00
-- url     : https://prove2.me/theorems/42c64095-3f91-5c9e-bd78-b29edb50ce76
-- title:
--   Circular Bands
-- statement:
--   Definitions and structural lemmas for Circular Bands, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/CircularBands.lean

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_15.hex_65.Def_UnitaryProducts_Spectral_SampledWidth
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def circularGap (U : 𝕄) (α β : ℝ) : ℝ :=
  sInf {g : ℝ | ∃ x y : ℝ, x ∈ Ioo α β ∧ y ∈ Ioo β (α+2*π) ∧
    Complex.exp (-I*(x:ℂ)) ∈ spectrum ℂ U ∧ Complex.exp (-I*(y:ℂ)) ∈ spectrum ℂ U ∧
    g = min (y-x) (2*π-(y-x))}
def angularDistance (θ φ : ℝ) : ℝ := |toIcoMod Real.two_pi_pos (-π) (θ-φ)|
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
def arcEigenvalueCount (U : 𝕄) (α β : ℝ) : ℕ := by
  classical
  exact (U.charpoly.roots.filter (fun z ↦ ∃ θ ∈ Ioo α β, z = Complex.exp (-I*(θ:ℂ)))).card
end UnitaryProducts.Paper


