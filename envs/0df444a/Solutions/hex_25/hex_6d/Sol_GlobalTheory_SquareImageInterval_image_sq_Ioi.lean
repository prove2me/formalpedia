-- Prove2me | solution 1 for GlobalTheory.SquareImageInterval.image_sq_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:52.891514+00:00
-- url     : https://prove2.me/submissions/67d6e927-7505-4e5c-a524-8cd1031f76d8

import Mathlib
import Definitions.hex_a9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImageSqIoi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SquareImageInterval
open MeasureTheory
namespace GlobalTheory.SquareImageInterval
theorem _root_.solution : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact pow_pos (Set.mem_Ioi.1 hr) 2
  · intro hy
    exact ⟨√y, Real.sqrt_pos.2 hy, Real.sq_sqrt (le_of_lt hy)⟩
end GlobalTheory.SquareImageInterval
