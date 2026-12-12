-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_image_dual_fringe_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T18:55:32.736895+00:00
-- url     : https://prove2.me/submissions/da06f713-d9dd-41ae-b667-5c5d38038526

import Definitions.hex_f5.hex_91.Def_DynApproxIdx_Main_NativeGoodParseImageDualFringeFrame
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch

open DynApproxIdx.Main
open NativeGoodParseImageDualFringeFrame NativeGoodParseImageMemoryFrame
open NativeParseLevelsNoLetter NativeParseLevels NativeParseLevelsInit
open NativeNumericFormation NativeMeasuredSplice NativeStandardCompanionsBelowEditScratch
open MeasuredSpliceCompanion DirectoryParseRepair DualPatchFringes
open FixedScaleController (PassRow)
open RangeTree.RAM

theorem solution :
    NativeGoodParseImageDualFringeFrame.Spec := by
  intro R B jobs ops arenas D H top U rows xs dones decs names s d image high harenas hU htop
  intro op i bo bn x dec name before after width side hbo hbn output
  change 69 * U + 67 ≤ bo - 3 at hbo
  change 69 * U + 67 ≤ bn - 3 at hbn
  have hdir : ∀ c, D ≤ c → c < top → d.mem c = s.mem c := by
    intro c hD hc
    have hDlow : 160 ≤ D := image.1.1.directory
    have hsmall : c < 69 * U + 26 := by
      calc
        c < top := hc
        _ ≤ U := htop
        _ ≤ 69 * U + 26 := by omega
    have hcell : 160 ≤ c := le_trans hDlow hD
    have hkept : kept U bo bn before.length after.length c := by
      simp only [kept, oldSpan, newSpan, active, scratch]
      refine ⟨by omega, Or.inr (by omega), Or.inl hsmall, Or.inl (by omega), ?_, ?_⟩
      · intro h
        omega
      · intro h
        omega
    exact output.2.2.2.2.2 c hkept
  have hcompanions : ∀ l, l < H → ∀ q, q < (arenaAt ops arenas l).limit → ∀ k, k < 32 →
      d.mem (base (arenaAt ops arenas l).C q + k) =
        s.mem (base (arenaAt ops arenas l).C q + k) := by
    intro l hl q hq k hk
    rcases image.1.1.levels l hl with ⟨enough, _, hlimit, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hqU : q < U := by rw [← hlimit]; exact hq
    have hc := native_standard_companions_below_edit_scratch R B jobs U H ops arenas
      harenas hU l hl q hqU k hk
    have hsmall : base (arenaAt ops arenas l).C q + k < 69 * U + 26 := by
      simpa [scratch] using hc.2
    have hkept : kept U bo bn before.length after.length (base (arenaAt ops arenas l).C q + k) := by
      simp only [kept, oldSpan, newSpan, active, scratch]
      refine ⟨by omega, Or.inr (by omega), Or.inl hsmall, Or.inl (by omega), ?_, ?_⟩
      · intro h
        omega
      · intro h
        omega
    exact output.2.2.2.2.2 _ hkept
  exact native_good_parse_image_memory_frame ops arenas D H top U rows xs dones decs names s d
    image high hdir hcompanions

