-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cube_odd_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:48.318195+00:00
-- url     : https://prove2.me/submissions/197da6a2-6d67-4a30-a81b-b835d6421ce9

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_18.hex_68.Thm_UnitaryProducts_PaperProof_cube_odd
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (w : ℝ) :
    (∫ v : ℝ in (-1 : ℝ)..1, v / Real.sqrt (radius w v) ^ 3) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (fun v : ℝ ↦ v / Real.sqrt (radius w v) ^ 3) (a := (-1 : ℝ)) (b := 1)
  have hodd (v : ℝ) : (-v) / Real.sqrt (radius w (-v)) ^ 3 =
      -(v / Real.sqrt (radius w v) ^ 3) := cube_odd w v
  simp only [hodd, intervalIntegral.integral_neg, neg_neg] at h
  linarith
end UnitaryProducts.PaperProof
