-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_standard_prepared_buffers_preserve_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T17:48:11.332621+00:00
-- url     : https://prove2.me/submissions/2c3fe423-6f5f-43fb-9f28-1253f714e0c4

import Definitions.hex_ff.hex_3b.Def_DynApproxIdx_Main_NativeGoodStandardPreparedBuffersPreserveImage
import Theorems.hex_ab.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_buffers_preserve_no_letter_image
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodStandardPreparedBuffersPreserveImage DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeParseLevelsInit DynApproxIdx.Main.NativeGoodPreparedBuffersPreserveNoLetterImage
open DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NativePrepareEditPatchBuffers
open DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.DualPatchFringes

theorem solution : DynApproxIdx.Main.NativeGoodStandardPreparedBuffersPreserveImage.Spec := by
  intro R B jobs U H ops arenas harenas D top rows xs dones decs names s d op i bo bn before after w side
  intro image hhigh hD hU htop hbo hbn hresult
  have hcomp : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      U ≤ base (arenaAt ops arenas l).C q + k ∧
      base (arenaAt ops arenas l).C q + k < scratch U + 26 := by
    intro l hl q hq k hk
    rcases image.1.1.levels l hl with ⟨_, _, hlimit, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hqU : q < U := by simpa [hlimit] using hq
    exact native_standard_companions_below_edit_scratch R B jobs U H ops arenas harenas hU l hl q hqU k hk
  exact native_good_prepared_buffers_preserve_no_letter_image ops arenas D H top U rows xs dones decs names
    s d op i bo bn before after w side image hhigh hD hU htop hcomp hbo hbn hresult

