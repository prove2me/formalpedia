-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_parse_frame_image_facts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T13:48:00.489639+00:00
-- url     : https://prove2.me/submissions/3234b48c-a69e-4b90-a45f-eb7639f0c77d

import Definitions.hex_86.hex_9f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameImageFacts

open DynApproxIdx.Main
open NativeGoodPreparedParseFrameImageFacts NativeParseLevelsNoLetter
open NativeParseLevels NativeMeasuredSplice

theorem solution :
    NativeGoodPreparedParseFrameImageFacts.Spec := by
  intro ops arenas D H top U rows xs dones decs names s image hH
  rcases image with ⟨⟨⟨directory, sourceFloor, levels⟩, family⟩, noLetter⟩
  have zeroLevel := levels 0 hH
  rcases zeroLevel with ⟨zeroEnough, zeroTop, zeroLimit, rest⟩
  refine ⟨?_, ?_⟩
  · rw [← zeroLimit]
    exact zeroTop
  · intro l hl
    exact (levels l hl).1
