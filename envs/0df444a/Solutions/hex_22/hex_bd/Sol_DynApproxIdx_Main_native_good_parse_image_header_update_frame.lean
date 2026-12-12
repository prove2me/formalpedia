-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_image_header_update_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T16:01:24.824246+00:00
-- url     : https://prove2.me/submissions/7138b683-f8df-4948-89af-ba164b2d8cc1

import Definitions.hex_aa.hex_ab.Def_DynApproxIdx_Main_NativeGoodParseImageHeaderUpdateFrame
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame

open DynApproxIdx.Main
open NativeGoodParseImageHeaderUpdateFrame NativeGoodParseImageMemoryFrame
open NativeParseLevelsNoLetter NativeParseLevels NativeMeasuredSplice
open DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow header)
open RangeTree.RAM

theorem solution : NativeGoodParseImageHeaderUpdateFrame.Spec := by
  intro ops arenas D H top U rows xs dones decs names s x image hU high
  have low (c : ℕ) (hcD : D ≤ c) (hctop : c < top) :
      (s.put (header + 7) x).mem c = s.mem c := by
    have hD : 160 ≤ D := image.1.1.directory
    have haddr : c ≠ header + 7 := by unfold header; omega
    simp [NatState.put, haddr]
  have comp (l : ℕ) (hl : l < H) (q : ℕ) (hq : q < (arenaAt ops arenas l).limit)
      (k : ℕ) (hk : k < 32) :
      (s.put (header + 7) x).mem (base (arenaAt ops arenas l).C q + k) =
        s.mem (base (arenaAt ops arenas l).C q + k) := by
    obtain ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩ := image.1.1.levels l hl
    have cLow : U ≤ (arenaAt ops arenas l).C := by exact lim ▸ enough.2.2.1
    have haddr : base (arenaAt ops arenas l).C q + k ≠ header + 7 := by
      unfold base header
      omega
    simp [NatState.put, haddr]
  exact native_good_parse_image_memory_frame ops arenas D H top U rows xs dones decs names s
    (s.put (header + 7) x) image high low comp
