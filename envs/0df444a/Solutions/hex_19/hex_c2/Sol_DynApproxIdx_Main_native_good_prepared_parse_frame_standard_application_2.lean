-- Prove2me | solution 2 for DynApproxIdx.Main.native_good_prepared_parse_frame_standard_application
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T04:29:28.000398+00:00
-- url     : https://prove2.me/submissions/54113efc-351d-422f-9c1f-7cefaa817905

import Definitions.hex_67.hex_8f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandardApplication
import Theorems.hex_b8.hex_06.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_standard
import Theorems.hex_b0.hex_a1.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame

open DynApproxIdx.Main
open NativeGoodPreparedParseFrameStandardApplication
open NativeGoodPreparedParseFrameStandard NativeGoodPreparedParseFrame NativeParseLevelsNoLetter NativeParseLevels
open NativeStartEditDirectory NativeMeasuredSplice NativeNumericFormation
open NativeEnterRejectedMode NativeLetterIngress
open RangeTree.RAM

theorem solution : NativeGoodPreparedParseFrameStandardApplication.Spec := by
  intro R B jobs U H ops arenas D parseTop rows xs dones decs names s d0 d high
    top fwU wb bo bn row rb i t L L' e T words image hH prepared hstd hU htop hgap hrb
    hwb hbo hbn hrow
  have hD : 160 ≤ D := image.1.1.directory
  have imageCopy := image
  rcases image with ⟨⟨⟨_, _, levels⟩, _⟩, _⟩
  have zeroLevel := levels 0 hH
  rcases zeroLevel with ⟨_, zeroTop, zeroLimit, _⟩
  have hParseTop : parseTop ≤ U := by
    rw [← zeroLimit]
    exact zeroTop
  have enough : ∀ l, l < H → Enough (arenaAt ops arenas l) := by
    intro l hl
    exact (levels l hl).1
  have safe := native_good_prepared_parse_frame_standard R B jobs U H ops D parseTop top
    fwU wb bo bn row rb i e words arenas d0 hstd enough hD hU hParseTop htop hgap hrb
    hwb hbo hbn hrow
  exact native_good_prepared_parse_frame ops arenas D H parseTop U rows xs dones decs names
    s d0 d high R B top wb bo bn row rb i t L e T words L' imageCopy prepared safe
