-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_residual_profile_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:56.215937+00:00
-- url     : https://prove2.me/submissions/b26309bf-db2d-4425-8972-63d5af99e05a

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
public import Theorems.hex_1d.hex_c1.Thm_UnitaryProducts_PaperProof_uniform_residual_moments
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution (M c₀ q : ℝ) :
    (∫ t in (-(1/2) : ℝ)..(1/2), M*t^2/2 + |t| *(c₀+t^2/2)*q) =
      M/24 + (c₀/4+1/64)*q := by
  have he : (fun t : ℝ ↦ M*t^2/2 + |t| *(c₀+t^2/2)*q) =
      (fun t ↦ (M/2)*t^2 + (c₀*q)*|t| + (q/2)*|t| ^3) := by
    funext t
    rw [← sq_abs t]
    ring
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [he, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      uniform_residual_moments.1, uniform_residual_moments.2.1, uniform_residual_moments.2.2]
  ring
end UnitaryProducts.PaperProof
