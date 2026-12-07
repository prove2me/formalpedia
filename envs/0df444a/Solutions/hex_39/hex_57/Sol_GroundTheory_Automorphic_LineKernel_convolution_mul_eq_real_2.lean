-- Prove2me | solution 2 for GroundTheory.Automorphic.LineKernel.convolution_mul_eq_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:51.442403+00:00
-- url     : https://prove2.me/submissions/0f6b4aaa-a265-4cdf-8271-c2a77551b79c

import Mathlib
import Definitions.hex_90.hex_68.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineStage
import Definitions.hex_85.hex_41.Def_GroundTheory_AutomorphicForms_DixmierMalliavinLineBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Real Function ContinuousLinearMap
open scoped ContDiff Convolution Pointwise FourierTransform
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.LineKernel
theorem solution (f g : ℝ → ℂ) : (f ⋆[mul ℂ ℂ] g) = (f ⋆[mul ℝ ℂ] g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
