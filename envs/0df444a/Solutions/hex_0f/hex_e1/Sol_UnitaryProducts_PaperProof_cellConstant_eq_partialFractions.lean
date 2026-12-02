-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cellConstant_eq_partialFractions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:30:06.670328+00:00
-- url     : https://prove2.me/submissions/649aee6f-f4f0-4bf5-858e-95f78d133dc8

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_eb.hex_29.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameMult
public import Theorems.hex_e8.hex_93.Thm_UnitaryProducts_Corrector_centerCoeff_power_eq_difference
public import Theorems.hex_90.hex_2a.Thm_UnitaryProducts_Corrector_centerCoeff_power_eq_partialFractions
public import Theorems.hex_92.hex_cc.Thm_UnitaryProducts_Corrector_frameMult_eq_frameCoeff_series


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
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    cellConstant x = ∑' m : ℕ, (-1 : ℝ) ^ m *
      (2 / (4 * π ^ 2 * (m + 1 : ℝ) ^ 2 - x ^ 2)) := by
  have hxhalf : |x / 2| < 2 * π := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg x, pi_pos]
  rw [cellConstant_eq_frameMult hx, frameMult_eq_frameCoeff_series hx,
    frameMult_eq_frameCoeff_series hxhalf, ← centerCoeff_power_eq_difference hx,
    centerCoeff_power_eq_partialFractions hx]
  apply tsum_congr
  intro m
  congr 2
  ring
end UnitaryProducts.PaperProof
