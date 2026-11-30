-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_quarter_le_2b97ce35c5df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:53.184142+00:00
-- url     : https://prove2.me/submissions/55c76576-5a5a-437e-aec1-9d4627ca782a

import Mathlib
import Definitions.hex_a4.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShareBound
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Definitions.hex_d4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution {rh wn cw : ℝ} (hcw : 0 < cw) (hwn : 0 ≤ wn)
    (h : cw * Real.exp (-(rh / 2)) ≤ wn ^ 2) : Real.exp (-(rh / 4)) ≤ wn / Real.sqrt cw := by
  have hsc : 0 < Real.sqrt cw := Real.sqrt_pos.2 hcw
  rw [le_div_iff₀ hsc]
  have h1 : (Real.exp (-(rh / 4)) * Real.sqrt cw) ^ 2 = cw * Real.exp (-(rh / 2)) := by
    rw [mul_pow, Real.sq_sqrt hcw.le, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have h2 : 0 ≤ Real.exp (-(rh / 4)) * Real.sqrt cw := by positivity
  nlinarith [h1, h, sq_nonneg (Real.exp (-(rh / 4)) * Real.sqrt cw - wn)]
end GroundTheory.Heights₂.Heights.EffectiveHS
