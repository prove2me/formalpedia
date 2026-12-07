-- Prove2me | solution 2 for GlobalTheory.HeckeTwo.HDecay.sq_add_sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:59:23.702014+00:00
-- url     : https://prove2.me/submissions/d0408ada-5cdf-4242-89b6-94ee5c252604

import Mathlib
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_fa.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckePhiFourierTransformRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Complex MeasureTheory
open scoped ContDiff FourierTransform
open GlobalTheory GlobalTheory.HeckeTwo GlobalTheory.HeckeTwo.HDecay
variable (σ : ℂ) (y : ℝ)
variable {y}
theorem solution (hy : y ≠ 0) (t : ℝ) : 0 < t ^ 2 + y ^ 2 := by 
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos
