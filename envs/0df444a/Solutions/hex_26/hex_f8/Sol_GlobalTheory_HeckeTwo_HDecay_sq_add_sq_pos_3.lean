-- Prove2me | solution 3 for GlobalTheory.HeckeTwo.HDecay.sq_add_sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:45:05.655354+00:00
-- url     : https://prove2.me/submissions/c78f34e9-d707-4a19-bb74-01b5c7d6aedd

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
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
