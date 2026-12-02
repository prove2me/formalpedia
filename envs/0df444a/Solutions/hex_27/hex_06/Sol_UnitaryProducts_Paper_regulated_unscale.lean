-- Prove2me | solution 1 for UnitaryProducts.Paper.regulated_unscale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:53:09.829678+00:00
-- url     : https://prove2.me/submissions/f3df7af6-bd31-483c-813b-4ea18f499aa5

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Theorems.hex_a5.hex_02.Thm_UnitaryProducts_Paper_regulated_comp_mul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {G : ℝ → 𝕄} {T : ℝ} (hT : 0 < T) (h : IsRegulated G 0 T) :
    IsRegulated (fun s ↦ G (T * s)) 0 1 := by
  simpa only [zero_div, div_self hT.ne'] using regulated_comp_mul hT h
end UnitaryProducts.Paper
