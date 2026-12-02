-- Prove2me | solution 1 for UnitaryProducts.WalkCut.complexFrameMult_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:40:02.960852+00:00
-- url     : https://prove2.me/submissions/b5b2b113-3984-4c2c-a3b6-438251625d1f

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Complex Set Filter MeasureTheory Topology
open scoped Real
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.WalkCut
namespace UnitaryProducts.WalkCut
theorem _root_.solution (x : ℝ) : complexFrameMult x = (frameMult x : ℂ) := by
  by_cases hx : x = 0
  · simp [complexFrameMult, frameMult, hx]
  · simp [complexFrameMult, frameMult, hx, Complex.ofReal_cot]
end UnitaryProducts.WalkCut
