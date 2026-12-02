-- Prove2me | Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
-- name    : UnitaryProducts_Corrector_PeriodicCharacterization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:17:08.533173+00:00
-- url     : https://prove2.me/theorems/df78bae4-29ac-59e6-843f-57bda60dc1d3
-- title:
--   Periodic Characterization
-- statement:
--   Definitions and structural lemmas for Periodic Characterization, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
def exponentialOperators (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄) :
    (𝕄 → 𝕄) × (ℝ → ℝ) × 𝕄 × (ℝ → 𝕄) :=
  let V : 𝕄 := hΩ.eigenvectorUnitary
  let Ybar : 𝕄 := V * Matrix.of (fun p q ↦
    ((∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-(hΩ.eigenvalues p - hΩ.eigenvalues q)^2) : ℝ) : ℂ) *
      (star V * D * V) p q) * star V
  (fun E ↦ I • (Ω * E - E * Ω),
   (fun x ↦ ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-x^2)), Ybar,
   fun τ ↦ UnitaryProducts.Dressed.frameExtension Ω D Ybar (τ + 1 / 2))
def periodicCorrectorData (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄) :
    (ℝ → ℝ) × 𝕄 × (ℝ → 𝕄) :=
  (exponentialOperators Ω hΩ D).2
namespace UnitStepsProse
end UnitStepsProse
end UnitaryProducts.Paper
namespace UnitaryProducts.PaperProof
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
end UnitaryProducts.PaperProof


