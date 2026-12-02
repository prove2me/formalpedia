-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_residual_moments
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:00.290215+00:00
-- url     : https://prove2.me/submissions/39d3dd54-ddf0-4ddf-8e5f-7e425aa1e581

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_cd.hex_1a.Thm_UnitaryProducts_PaperProof_uniform_even_integral

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    (∫ t in (-(1/2) : ℝ)..(1/2), t ^ 2) = 1/12 ∧
    (∫ t in (-(1/2) : ℝ)..(1/2), |t|) = 1/4 ∧
    (∫ t in (-(1/2) : ℝ)..(1/2), |t| ^ 3) = 1/32 := by
  have ha (f : ℝ → ℝ) : (∫ t in (0 : ℝ)..(1/2), f |t|) =
      ∫ t in (0 : ℝ)..(1/2), f t :=
    intervalIntegral.integral_congr fun t ht ↦ congrArg f
      (abs_of_nonneg ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)) ▸ ht).1)
  refine ⟨by norm_num [integral_pow], ?_, ?_⟩
  · rw [uniform_even_integral (by fun_prop) (fun t ↦ abs_neg t), ha (fun t ↦ t)]
    norm_num [integral_id]
  · rw [uniform_even_integral (by fun_prop) (fun t ↦ by rw [abs_neg]), ha (· ^ 3)]
    norm_num [integral_pow]
end UnitaryProducts.PaperProof
