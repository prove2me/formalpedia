-- Prove2me | solution 2 for GlobalTheory.FrameIndep.sgnMat_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:21.520812+00:00
-- url     : https://prove2.me/submissions/8366c9ee-c2b5-4350-b001-78c9e581ed51

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
theorem solution (r p : ℕ) : (sgnMat r p)ᵀ = sgnMat r p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
