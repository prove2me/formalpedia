-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.C.abs_mul_two_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:57:51.971549+00:00
-- url     : https://prove2.me/submissions/386c34f3-d90a-48b7-8951-fd22fc792935

import Definitions.hex_b0.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtCutA
import Definitions.hex_a9.hex_f8.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtCutB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.L2DbarEstimates.C
theorem _root_.solution {p x c X : ℝ} (hp : |p| ≤ c) (hx : |x| ≤ X) : |p * (2 * x)| ≤ c * (2 * X) := by
  have hx2 : 2 * |x| ≤ 2 * X := by linarith
  calc |p * (2 * x)| = |p| * (2 * |x|) := by rw [abs_mul, abs_mul, abs_two]
    _ ≤ c * (2 * X) := mul_le_mul hp hx2 (by positivity) ((abs_nonneg p).trans hp)
end ReciprocityTheory.L2DbarEstimates.C
