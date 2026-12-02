-- Prove2me | Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
-- name    : UnitaryProducts_Paper_Preliminaries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:18:36.805012+00:00
-- url     : https://prove2.me/theorems/609ec101-2ec9-5916-8400-b4621eba81aa
-- title:
--   Preliminaries
-- statement:
--   Definitions and structural lemmas for Preliminaries, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Preliminaries.lean

module
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Mathlib
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_96.hex_6a.Def_UnitaryProducts_Spectral_ProjectorDistance
public import Definitions.hex_c3.hex_49.Def_UnitaryProducts_Evolution_EnergyRescale
public import Definitions.hex_6f.hex_69.Def_UnitaryProducts_Evolution_UnitaryGenerators
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
noncomputable section
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def piecewiseData (G : ℝ → 𝕄) (a b : ℝ) :
    Prop × ((ℕ → ℝ) → (ℕ → 𝕄) → ℕ → 𝕄) :=
  (∃ (n : ℕ) (t : ℕ → ℝ) (A : ℕ → 𝕄),
    0 < n ∧ t 0 = a ∧ t n = b ∧ StrictMonoOn t (Iic n) ∧
      ∀ j < n, ∀ s ∈ Ioo (t j) (t (j+1)), G s = A j,
   fun t A n ↦ UnitaryProducts.pieceProduct (fun j ↦ t (j+1) - t j) A n)
def stepProducts (H : ℝ → 𝕄) (T : ℝ) (N : ℕ) :
    (ℕ → (ℕ → ℝ) → 𝕄) × 𝕄 × (ℝ → ℝ) :=
  (fun n t ↦ UnitaryProducts.heldProduct id H n t,
   UnitaryProducts.pieceProduct (fun _ ↦ 1) (fun j ↦ (T/N) • H (j/N)) N,
   fun t ↦ (⌊t + 1/2⌋ : ℤ))
def IsRegulated (H : ℝ → 𝕄) (a b : ℝ) : Prop := UnitaryProducts.Regulated H a b
def IsEvolution (H U : ℝ → 𝕄) (a b : ℝ) : Prop :=
  ContinuousOn U (Icc a b) ∧ U a = 1 ∧
    (∀ t ∈ Icc a b, star (U t) * U t = 1) ∧
    ∃ S : Set ℝ, S.Countable ∧ ∀ t ∈ Icc a b, t ∉ S →
      HasDerivWithinAt U (-I • (H t * U t)) (Icc a b) t
end
end UnitaryProducts.Paper


