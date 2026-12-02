-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cube_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:59.928371+00:00
-- url     : https://prove2.me/submissions/b27ebc68-750a-407b-aa61-9effea18a224

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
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
    Function.Odd (fun v : ℝ ↦ v / Real.sqrt (radius w v) ^ 3) := by
  intro v
  simp only [radius, neg_sq, neg_div]
end UnitaryProducts.PaperProof
