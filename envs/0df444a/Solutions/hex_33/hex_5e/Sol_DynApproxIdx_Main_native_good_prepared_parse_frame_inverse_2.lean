-- Prove2me | solution 2 for DynApproxIdx.Main.native_good_prepared_parse_frame_inverse
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T04:27:41.226761+00:00
-- url     : https://prove2.me/submissions/3340d8d7-49ed-4b5c-971f-fbcad11940cb

import Definitions.hex_51.hex_55.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameInverse

open DynApproxIdx.Main
open NativeGoodPreparedParseFrameInverse NativeGoodCanonicalTextImage
open NativeRejectedLive NativeEnterRejectedMode

theorem solution : NativeGoodPreparedParseFrameInverse.Spec := by
  intro w sc M X E N C ts m fw parseU hgap
  have hinv := fw.live.scale.2.1
  dsimp [NativeEnterRejectedMode.descriptor] at hinv
  omega
