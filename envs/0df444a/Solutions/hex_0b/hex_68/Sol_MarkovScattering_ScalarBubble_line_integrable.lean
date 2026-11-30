-- Prove2me | solution 1 for MarkovScattering.ScalarBubble.line_integrable
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:23:35.57534+00:00
-- url     : https://prove2.me/submissions/f5b1f7a2-7ca2-4e62-894e-cd95df849885

import Definitions.hex_d3.hex_ed.Def_MarkovScattering_ScalarBubbleIntegral

set_option autoImplicit false
open MeasureTheory Filter Topology MarkovScattering.ScalarBubble
noncomputable section

private theorem den_pos {a : ℝ} (ha : 0 < a) (k : ℝ) : 0 < a^2+k^2 := by
  positivity

private theorem rescale {a : ℝ} (ha : 0 < a) (k : ℝ) :
    line a k = (2/a) * (1+(k/a)^2)⁻¹ := by
  unfold line
  field_simp [ha.ne', (den_pos ha k).ne']

theorem solution {a : ℝ} (ha : 0 < a) : Integrable (line a) := by
  change Integrable (fun k => line a k)
  simpa only [rescale ha] using
    (integrable_inv_one_add_sq.comp_div ha.ne').const_mul (2/a)
