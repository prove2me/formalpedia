-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:49:56.956389+00:00
-- url     : https://prove2.me/submissions/8be116ad-84c4-4003-8abb-18ee456315b5

import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_42.hex_25.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c0
import Theorems.hex_ba.hex_bb.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c1
import Theorems.hex_b1.hex_f5.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c2
import Theorems.hex_d3.hex_27.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c3
import Theorems.hex_43.hex_1a.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c4
import Theorems.hex_2f.hex_0f.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c5
import Theorems.hex_44.hex_d6.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c6
import Theorems.hex_8e.hex_b3.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c7
import Theorems.hex_1b.hex_6b.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c8
import Theorems.hex_63.hex_15.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c9
import Theorems.hex_f0.hex_a9.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c10
import Theorems.hex_fa.hex_0e.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7_c11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover

def topHoles_m4D7 : List Region :=
  [[(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 8, true⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)],
  [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 8, false⟩), (⟨1, 8, false⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)],
  [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨1, 8, true⟩, ⟨1, 4, false⟩), (⟨1, 8, false⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨4, 33, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)],
  [(⟨0, 1, true⟩, ⟨17, 95, false⟩), (⟨1, 8, true⟩, ⟨1, 4, false⟩), (⟨1, 8, false⟩, ⟨1, 4, false⟩), (⟨4, 33, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)],
  [(⟨17, 95, true⟩, ⟨1, 4, false⟩), (⟨1, 8, true⟩, ⟨55, 348, false⟩), (⟨1, 8, false⟩, ⟨1, 4, false⟩), (⟨4, 33, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)],
  [(⟨17, 95, true⟩, ⟨1, 4, false⟩), (⟨55, 348, true⟩, ⟨1, 4, false⟩), (⟨1, 8, false⟩, ⟨1, 4, false⟩), (⟨4, 33, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)],
  [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨3, 20, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨40, 459, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨2, 27, false⟩), (⟨0, 1, true⟩, ⟨1, 14, true⟩)],
  [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨3, 20, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨3, 22, true⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨40, 459, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨2, 27, false⟩), (⟨0, 1, true⟩, ⟨1, 14, true⟩)],
  [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨3, 20, true⟩, ⟨1, 4, false⟩), (⟨3, 22, false⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨2, 15, false⟩), (⟨40, 459, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨2, 27, false⟩), (⟨0, 1, true⟩, ⟨1, 14, true⟩)],
  [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨3, 20, true⟩, ⟨1, 4, false⟩), (⟨3, 22, false⟩, ⟨1, 4, false⟩), (⟨2, 15, true⟩, ⟨1, 4, false⟩), (⟨40, 459, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨2, 27, false⟩), (⟨0, 1, true⟩, ⟨1, 14, true⟩)],
  [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨40, 459, true⟩, ⟨1, 4, false⟩), (⟨2, 27, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 14, true⟩)],
  [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨40, 459, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨1, 14, false⟩, ⟨1, 4, false⟩)]]

end PinwheelDensity.ExactRange.Cover

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 17, 20, false⟩
    [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)] := by
  refine chunk_sound _ (.leaf [16] []) (by decide +kernel) topHoles_m4D7 ?_
    (.split 4 40 459 false (.split 2 1 8 true (.hole 0) (.split 1 1 8 false (.hole 1) (.split 3 4 33 false (.hole 2) (.split 0 17 95 false (.hole 3) (.split 1 55 348 false (.hole 4) (.hole 5)))))) (.split 6 1 14 true (.split 5 2 27 false (.split 1 3 20 false (.hole 6) (.split 2 3 22 true (.hole 7) (.split 3 2 15 false (.hole 8) (.hole 9)))) (.hole 10)) (.hole 11)))
    _ (by decide +kernel)
  intro H hH
  simp only [topHoles_m4D7, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cover_m4D7_c0, cover_m4D7_c1, cover_m4D7_c2, cover_m4D7_c3, cover_m4D7_c4, cover_m4D7_c5, cover_m4D7_c6, cover_m4D7_c7, cover_m4D7_c8, cover_m4D7_c9, cover_m4D7_c10, cover_m4D7_c11]
