-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_paired_image_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T06:18:56.41887+00:00
-- url     : https://prove2.me/submissions/23955956-625f-438c-880f-794d3f4d4401

import Definitions.hex_0c.hex_25.Def_DynApproxIdx_Main_NativeGoodPairedImage
import Theorems.hex_24.hex_8f.Thm_DynApproxIdx_Main_native_good_fallback_image
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPairedImage
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevelsFrame
open DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeGoodFallbackImage
open DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.DirectoryParseRepair
open DynApproxIdx.Main.MeasuredSpliceCompanion

theorem solution : NativeGoodPairedImage.StableSpec := by
  intro w sc M X E N C D H U ops arenas es ts coins a b pair agree
  rcases pair with ⟨fallback, top, rows, xs, dones, decs, names, parsed, high⟩
  have fbStable := (native_good_fallback_image sc M X E N C w).1
  have fallback' := fbStable es ts coins a b fallback agree
  rcases parsed with ⟨⟨physical, family⟩, nonletter⟩
  have parsedBase : ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state a) :=
    ⟨⟨physical, family⟩, nonletter⟩
  have hD160 : 160 ≤ D := physical.directory
  let s : RangeTree.RAM.NatState := state a
  let d : RangeTree.RAM.NatState := state b
  have low : ∀ c, D ≤ c → c < top → d.mem c = s.mem c := by
    intro c hD hc
    have h := agree c (by omega) (by norm_num [FixedScaleController.header]; omega)
    simpa [s, d, state] using congrArg BitVec.toNat h
  have hDsrc : D ≤ DirectoryParseRepair.minSource D H := by
    unfold DirectoryParseRepair.minSource
    omega
  have htopFloor : D ≤ top := le_trans hDsrc physical.sourceFloor
  have comp : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      d.mem (base (arenaAt ops arenas l).C q+k) = s.mem (base (arenaAt ops arenas l).C q+k) := by
    intro l hl q hq k hk
    have lev := physical.levels l hl
    rcases lev.1 with ⟨_, lim128, limC, _⟩
    have topLimit : top ≤ (arenaAt ops arenas l).limit := lev.2.1
    have cell160 : 160 ≤ base (arenaAt ops arenas l).C q+k := by
      unfold base
      have c160 : 160 ≤ (arenaAt ops arenas l).C := by omega
      omega
    have h := agree (base (arenaAt ops arenas l).C q+k) (by omega)
      (by norm_num [FixedScaleController.header]; omega)
    simpa [s, d, state] using congrArg BitVec.toNat h
  have parsed' := native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names s d
    parsedBase high low comp
  exact ⟨fallback', top, rows, xs, dones, decs, names, parsed', high⟩
