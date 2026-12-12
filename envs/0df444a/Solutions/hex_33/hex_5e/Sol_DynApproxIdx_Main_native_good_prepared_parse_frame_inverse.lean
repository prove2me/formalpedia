-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_parse_frame_inverse
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T13:48:45.05463+00:00
-- url     : https://prove2.me/submissions/e0595242-a1e7-4f51-9233-c23ba421d1dc

import Definitions.hex_51.hex_55.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameInverse
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedParseFrameInverse
open DynApproxIdx.Main.NativeGoodCanonicalTextImage
open DynApproxIdx.Main.NativeRejectedLive
open DynApproxIdx.Main.NativeEnterRejectedMode

theorem solution : NativeGoodPreparedParseFrameInverse.Spec := by
  intro w sc M X E N C ts m fw parseU hgap
  have hinv := fw.live.scale.2.1
  dsimp [NativeEnterRejectedMode.descriptor] at hinv
  omega
