-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_first_edit_parse_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:40:01.137286+00:00
-- url     : https://prove2.me/submissions/0d28f7aa-2f51-449d-a165-0da2646e27d0

import Definitions.hex_dd.hex_9d.Def_DynApproxIdx_Main_NativeGoodFirstEditParseImage
import Theorems.hex_79.hex_ca.Thm_DynApproxIdx_Main_native_good_parse_image_ingress_frame
import Theorems.hex_b0.hex_a1.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame

open DynApproxIdx.Main
open NativeGoodFirstEditParseImage NativeGoodParseImageIngressFrame NativeGoodPreparedParseFrame
open NativeParseLevelsNoLetter NativeParseLevels NativeMeasuredSplice
open DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open RangeTree.RAM

theorem solution : NativeGoodFirstEditParseImage.Spec := by
  intro R U inv ops arenas D H parseTop rows xs dones decs names imageState setupState rawState finalState high
    B top wb bo bn row rb i t L e T words L' image hU setup prepared safe
  have afterSetup := native_good_parse_image_ingress_frame R U inv ops arenas D H parseTop
    rows xs dones decs names imageState setupState image hU high setup
  exact native_good_prepared_parse_frame ops arenas D H parseTop U rows xs dones decs names
    setupState rawState finalState high R B top wb bo bn row rb i t L e T words L' afterSetup
    prepared safe
