-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_parse_frame_fallback
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T13:56:08.276873+00:00
-- url     : https://prove2.me/submissions/f3f3ecf5-fe7b-4838-9183-c6928ef0c2da

import Definitions.hex_d7.hex_20.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameFallback
import Theorems.hex_19.hex_c2.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_standard_application
import Theorems.hex_33.hex_5e.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_inverse

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedParseFrameFallback
open DynApproxIdx.Main.NativeGoodPreparedParseFrameStandardApplication
open DynApproxIdx.Main.NativeGoodPreparedParseFrameInverse
open DynApproxIdx.Main.NativeGoodCanonicalTextImage
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativeEnterRejectedMode
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.FixedScaleController (PassRow)
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodPreparedParseFrameFallback.Spec := by
  intro w sc M X E N C ts m fw R jobs U H ops arenas D parseTop rows xs dones decs names
    s d0 d high i t L L' e T words image hH prepared hstd hU htop hgap
  have hrb : 66 * U + 32 ≤ fw.inv :=
    native_good_prepared_parse_frame_inverse w sc M X E N C ts m fw U hgap
  exact native_good_prepared_parse_frame_standard_application R fw.B jobs U H ops arenas
    D parseTop rows xs dones decs names s d0 d high fw.top fw.U
    (NativeEnterRejectedMode.width fw.U) (NativeEnterRejectedMode.middle fw.U)
    (NativeEnterRejectedMode.middle fw.U) (NativeEnterRejectedMode.descriptor fw.U)
    fw.inv i t L L' e T words image hH prepared hstd hU htop hgap hrb rfl rfl rfl rfl
