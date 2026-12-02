-- Prove2me | Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
-- name    : UnitaryProducts_PaperProof_UniformCells
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:33:39.347207+00:00
-- url     : https://prove2.me/theorems/031da6a1-641e-53a8-b503-acffce622e25
-- title:
--   Uniform Cells
-- statement:
--   Definitions and structural lemmas for Uniform Cells, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Theorems.hex_f8.hex_98.Thm_UnitaryProducts_PaperProof_all_grid_mem
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul

set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local instance uniformMeasurableSpace : MeasurableSpace 𝕄 := borel 𝕄
local instance uniformBorelSpace : BorelSpace 𝕄 := ⟨rfl⟩
def AllSampleWidth (T : ℝ) (N : ℕ) (H : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) (w : ℝ) : Prop :=
  ∀ (r : ℤ) (hr : 0 ≤ r ∧ r ≤ (N : ℤ)), ∀ p q,
    let hΩ := Separation.isHermitian_real_smul (hH _ (all_grid_mem hr)) (T / N)
    |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w
def allSampleCorrectorFamily (T : ℝ) (N : ℕ) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) (r : ℤ) : ℝ → 𝕄 :=
  if hr : 0 ≤ r ∧ r ≤ (N : ℤ) then
    (periodicCorrectorData ((T / N) • H ((r : ℝ) / N))
      (Separation.isHermitian_real_smul (hH _ (all_grid_mem hr)) (T / N))
      ((T / (N : ℝ) ^ 2) • Hd ((r : ℝ) / N))).2.2
  else fun _ ↦ 0
def uniformCorrectionPiece (T : ℝ) (N : ℕ) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) (j : ℤ) (s : ℝ) : 𝕄 :=
  allSampleCorrectorFamily T N H Hd hH j ((N : ℝ) * s - j)
def uniformPieceResidual (T : ℝ) (N : ℕ) (H : ℝ → 𝕄) (Y : ℤ → ℝ → 𝕄)
    (s : ℝ) : 𝕄 :=
  globalResidual T N H (Y (clock (N * s))) s
def unitPhysicalResidual (T : ℕ) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) (t : ℝ) : 𝕄 :=
  (1 / T : ℝ) • uniformPieceResidual T T H
    (uniformCorrectionPiece T T H Hd hH) (t / T)
end UnitaryProducts.PaperProof


