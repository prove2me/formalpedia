-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_image_header_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:15:58.776251+00:00
-- url     : https://prove2.me/submissions/35b3d60d-27ea-44d7-8919-3b1915d0746f

import Definitions.hex_9e.hex_ce.Def_DynApproxIdx_Main_NativeGoodParseImageHeaderFrame
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodParseImageHeaderFrame
open DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsFrame
open DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.FixedScaleController (header)
open RangeTree.RAM

theorem solution : NativeGoodParseImageHeaderFrame.Spec := by
  intro ops arenas D H top U rows xs dones decs names s image hU high
  rcases image with ⟨sound, noLetter⟩
  have hD : 160 ≤ D := sound.1.directory
  have low (c : ℕ) (hcD : D ≤ c) (hctop : c < top) :
      (s.put (header + 7) U).mem c = s.mem c := by
    have haddr : c ≠ header + 7 := by
      unfold FixedScaleController.header
      omega
    simp [NatState.put, haddr]
  have comp (l : ℕ) (hl : l < H) (q : ℕ) (hq : q < (arenaAt ops arenas l).limit)
      (k : ℕ) (hk : k < 32) :
      (s.put (header + 7) U).mem (base (arenaAt ops arenas l).C q + k) =
        s.mem (base (arenaAt ops arenas l).C q + k) := by
    obtain ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩ := sound.1.levels l hl
    have cLow : U ≤ (arenaAt ops arenas l).C := by
      exact lim ▸ enough.2.2.1
    have haddr : base (arenaAt ops arenas l).C q + k ≠ header + 7 := by
      unfold base FixedScaleController.header
      omega
    simp [NatState.put, haddr]
  have parse := native_parse_levels_frame ops arenas D H top U rows xs dones decs names s
    (s.put (header + 7) U) sound.1 high low comp
  refine ⟨⟨parse, sound.2⟩, ?_⟩
  intro j hj
  simpa using noLetter j hj
