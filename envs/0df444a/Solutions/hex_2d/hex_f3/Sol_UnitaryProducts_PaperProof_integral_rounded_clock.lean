-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integral_rounded_clock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:17.550163+00:00
-- url     : https://prove2.me/submissions/afeaacb0-6aa8-43d9-86b2-2fb07a664d12

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_43.hex_c9.Thm_UnitaryProducts_PaperProof_signed_clock_error_periodic
public import Theorems.hex_ce.hex_44.Thm_UnitaryProducts_PaperProof_signed_clock_error_integrable
public import Theorems.hex_f3.hex_a5.Thm_UnitaryProducts_PaperProof_signed_clock_error_mean_zero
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
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (T : ℕ) :
    (∫ x in (0 : ℝ)..(T : ℝ), (UnitStepsProse.clock x : ℝ)) = (T : ℝ) ^ 2 / 2 := by
  have hp := signed_clock_error_periodic.intervalIntegral_add_zsmul_eq (T : ℤ) 0
    signed_clock_error_integrable
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one,
    signed_clock_error_mean_zero, mul_zero] at hp
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 T :=
    continuous_id.intervalIntegrable 0 T
  have hclock := (signed_clock_error_integrable 0 T).add hid
  have he : (fun x : ℝ ↦ ((UnitStepsProse.clock x : ℝ) - x) + x) =
      fun x ↦ (UnitStepsProse.clock x : ℝ) := by funext x; ring
  rw [he] at hclock
  rw [intervalIntegral.integral_sub hclock hid, integral_id] at hp
  norm_num at hp
  linarith
end UnitaryProducts.PaperProof
