-- Prove2me | solution 1 for UnitaryProducts.PaperProof.lem_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:30.173644+00:00
-- url     : https://prove2.me/submissions/ea7a19ce-cd02-4d70-ad45-3ed2ebe7d30b

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_00.hex_ff.Thm_UnitaryProducts_PaperProof_cell_series_solution
public import Theorems.hex_3f.hex_0d.Thm_UnitaryProducts_Paper_hasSpectralWidth_iff
public import Theorems.hex_5e.hex_61.Thm_UnitaryProducts_Paper_paperFrameOp_eq_series


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwidth : HasSpectralWidth Ω w) (D : 𝕄) :
    let Φ := paperFrameOp Ω D
    let c₀ := cellConstant w
    ∃ Y : ℝ → 𝕄,
      ContDiffOn ℝ 1 Y (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ) ∧
      Y (-1 / 2) = Φ ∧ Y (1 / 2) = Φ ∧
      ‖Y 0‖ ≤ c₀ * ‖D‖ ∧
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖Y τ‖ ≤ ‖Y 0‖ + τ ^ 2 * ‖D‖ / 2) := by
  have hwidth := (hasSpectralWidth_iff hΩ).1 hwidth
  rw [paperFrameOp_eq_series hΩ hw hwidth D]
  exact cell_series_solution hw₀ hw hΩ hwidth D
end UnitaryProducts.PaperProof
