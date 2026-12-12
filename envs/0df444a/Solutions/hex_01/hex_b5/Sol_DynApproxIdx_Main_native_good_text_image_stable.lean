-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_text_image_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:32:16.846089+00:00
-- url     : https://prove2.me/submissions/9fa5d63b-d474-4f59-9913-4fb36ce084c6

import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Theorems.hex_24.hex_8f.Thm_DynApproxIdx_Main_native_good_fallback_image
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeGoodFallbackImage
open DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsFrame DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeFallbackImage DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair MeasuredSpliceCompanion

theorem solution : DynApproxIdx.Main.NativeGoodTextImage.StableSpec := by
  intro w sc M X E N C D H U ops arenas es ts coins a b image stable
  rcases image with ⟨paired, top, rows, xs, dones, decs, names, parsed, high, represents⟩
  rcases paired with ⟨fallback, top0, rows0, xs0, dones0, decs0, names0, parsed0, high0⟩
  have fbStable := (native_good_fallback_image sc M X E N C w).1
  have memAgree : ∀ j, 128 ≤ j → j ≠ FixedScaleController.header+2 → b.mem j = a.mem j := by
    intro j hj _
    exact stable.1 j hj
  have fallback' := fbStable es ts coins a.mem b.mem fallback memAgree
  rcases parsed with ⟨⟨physical, family⟩, nonletter⟩
  have parsedBase : ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state a.mem) :=
    ⟨⟨physical, family⟩, nonletter⟩
  have hD160 : 160 ≤ D := physical.directory
  let s : RangeTree.RAM.NatState := state a.mem
  let d : RangeTree.RAM.NatState := state b.mem
  have low : ∀ c, D ≤ c → c < top → d.mem c = s.mem c := by
    intro c hD hc
    have hc160 : 160 ≤ c := le_trans hD160 hD
    have h := stable.1 c (by omega)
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
    have cell128 : 128 ≤ base (arenaAt ops arenas l).C q+k := by
      unfold base
      omega
    have h := stable.1 (base (arenaAt ops arenas l).C q+k) cell128
    simpa [s, d, state] using congrArg BitVec.toNat h
  have parsed' := native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names s d
    parsedBase high low comp
  have paired' : NativeGoodPairedImage.Image w sc M X E N C D H U ops arenas es ts coins b.mem :=
    ⟨fallback', top, rows, xs, dones, decs, names, parsed', high⟩
  exact ⟨paired', top, rows, xs, dones, decs, names, parsed', high, represents⟩

