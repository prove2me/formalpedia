-- Prove2me | Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
-- name    : UnitaryProducts_Paper_SpectralWindow
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:27:25.709267+00:00
-- url     : https://prove2.me/theorems/7883adae-391e-53e5-8891-b1af60dbe5f4
-- title:
--   Spectral Window
-- statement:
--   Definitions and structural lemmas for Spectral Window, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/SpectralWindow.lean

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Complex Real Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def spectralWindowSet (circular : Bool) (a b : ℝ) : Set ℂ :=
  (fun θ : ℝ ↦ if circular then Complex.exp (-I * (θ : ℂ)) else (θ : ℂ)) '' Ioo a b
def spectralWindowBand (circular : Bool) (A : 𝕄) (a b : ℝ) : Prop :=
  (if circular then star A * A = 1 else A.IsHermitian) ∧
  (spectrum ℂ A ∩ spectralWindowSet circular a b).Nonempty ∧
  (spectrum ℂ A \ spectralWindowSet circular a b).Nonempty ∧
  (if circular then Complex.exp (-I * (a : ℂ)) else (a : ℂ)) ∉ spectrum ℂ A ∧
  (if circular then Complex.exp (-I * (b : ℂ)) else (b : ℂ)) ∉ spectrum ℂ A
def spectralWindowProjector (circular : Bool) (A : 𝕄) (a b : ℝ) : 𝕄 :=
  let E : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    ⨆ z ∈ spectralWindowSet circular a b,
      Module.End.eigenspace ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A).toLinearMap z
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm E.starProjection
def spectralWindowGap (circular : Bool) (A : 𝕄) (a b : ℝ) : ℝ :=
  if circular then
    sInf {r : ℝ | ∃ θ φ : ℝ,
      Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ A ∩ spectralWindowSet true a b ∧
      Complex.exp (-I * (φ : ℂ)) ∈ spectrum ℂ A \ spectralWindowSet true a b ∧
      r = angularDistance θ φ}
  else
    sInf {r : ℝ | ∃ x y : ℝ,
      (x : ℂ) ∈ spectrum ℂ A ∩ spectralWindowSet false a b ∧
      (y : ℂ) ∈ spectrum ℂ A \ spectralWindowSet false a b ∧ r = |x-y|}
def spectralWindowCount (circular : Bool) (A : 𝕄) (a b : ℝ) : ℕ := by
  classical
  exact (A.charpoly.roots.filter (fun z ↦ z ∈ spectralWindowSet circular a b)).card
def spectralWindowFamily (circular : Bool) (A : ℝ → 𝕄) (a b : ℝ → ℝ) : Prop :=
  ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, spectralWindowBand circular (A s) (a s) (b s)
def spectralWindowData (circular : Bool) :
    (𝕄 → ℝ → ℝ → Prop) × (𝕄 → ℝ → ℝ → 𝕄) × (𝕄 → ℝ → ℝ → ℝ) ×
    ((ℝ → 𝕄) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) ×
    ((ℝ → 𝕄) → (ℝ → ℝ) → (ℝ → ℝ) → ℕ → Prop) ×
    ((ℝ → 𝕄) → (ℝ → ℝ) → (ℝ → ℝ) → 𝕄 × 𝕄) :=
  (spectralWindowBand circular, spectralWindowProjector circular,
    spectralWindowGap circular, spectralWindowFamily circular,
    fun A a b m ↦ spectralWindowFamily circular A a b ∧
      ∀ s ∈ Icc (0 : ℝ) 1, spectralWindowCount circular (A s) (a s) (b s) = m,
    fun A a b ↦ (spectralWindowProjector circular (A 0) (a 0) (b 0),
      spectralWindowProjector circular (A 1) (a 1) (b 1)))
end UnitaryProducts.Paper


