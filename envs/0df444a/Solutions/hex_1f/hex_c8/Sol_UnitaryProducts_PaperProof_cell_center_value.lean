-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_center_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:30:21.850153+00:00
-- url     : https://prove2.me/submissions/efe2c199-c3d2-46dd-82e5-f62ae299adaa

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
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
namespace UnitaryProducts.PaperProof
theorem _root_.solution (x : ℝ) (a : ℂ) :
    closedCellMultiplier 0 x * a = -(cellConstant x : ℂ) * a := by
  by_cases hx : x = 0
  · subst x
    norm_num [closedCellMultiplier, cellConstant]
  · rw [closedCellMultiplier, if_neg hx, cellConstant, if_neg hx]
    push_cast
    simp only [mul_zero, zero_mul, neg_zero, Complex.exp_zero, sub_zero]
    ring
end UnitaryProducts.PaperProof
