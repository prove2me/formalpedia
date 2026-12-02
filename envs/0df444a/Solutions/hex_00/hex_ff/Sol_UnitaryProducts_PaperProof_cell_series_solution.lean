-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_series_solution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:32.63255+00:00
-- url     : https://prove2.me/submissions/764f140f-b7b4-403d-8eca-cd6c0531d423

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_f3.hex_38.Thm_UnitaryProducts_PaperProof_cell_center_multiplier_bound
public import Theorems.hex_d4.hex_45.Thm_UnitaryProducts_PaperProof_closedCell_endpoints
public import Theorems.hex_b4.hex_9f.Thm_UnitaryProducts_PaperProof_closedCell_eq_integralCell
public import Theorems.hex_90.hex_b0.Thm_UnitaryProducts_PaperProof_integralCell_hasDerivAt
public import Theorems.hex_f1.hex_d9.Thm_UnitaryProducts_PaperProof_integralCell_norm
public import Theorems.hex_c9.hex_aa.Thm_UnitaryProducts_PaperProof_integralCell_spec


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
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    let Φ := frameOp Ω D
    let c₀ := cellConstant w
    ∃ Y : ℝ → 𝕄,
      ContDiffOn ℝ 1 Y (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ) ∧
      Y (-1 / 2) = Φ ∧ Y (1 / 2) = Φ ∧
      ‖Y 0‖ ≤ c₀ * ‖D‖ ∧
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖Y τ‖ ≤ ‖Y 0‖ + τ ^ 2 * ‖D‖ / 2) := by
  intro Φ c₀
  let Y := closedCell Ω hΩ D
  have heq : Y = integralCell Ω D := funext (closedCell_eq_integralCell hw hΩ hwidth D)
  have hY : ∀ τ, HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ := by
    rw [heq]
    exact integralCell_hasDerivAt Ω D
  have hC1 : ContDiff ℝ 1 Y := heq ▸ (integralCell_spec hw hΩ hwidth D).1
  refine ⟨Y, hC1.contDiffOn, fun τ _ ↦ hY τ,
    (closedCell_endpoints hw hΩ hwidth D).1,
    (closedCell_endpoints hw hΩ hwidth D).2, ?_⟩
  constructor
  · have hc := cell_center_multiplier_bound hw₀ hw hΩ hwidth D
    change ‖closedCell Ω hΩ D 0‖ ≤ cellConstant w * ‖D‖
    rw [hc.1, ← hc.2.2]
    exact hc.2.1
  · intro τ _
    rw [heq]
    exact integralCell_norm hΩ D τ
end UnitaryProducts.PaperProof
