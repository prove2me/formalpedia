-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_distinct_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:11:17.545939+00:00
-- url     : https://prove2.me/submissions/84535663-6557-4935-b558-7c9b181e021f

import Definitions.hex_6f.hex_96.Def_DynApproxIdx_Main_NativeGoodCanonicalDistinctWindow
import Theorems.hex_67.hex_4c.Thm_DynApproxIdx_Main_native_good_distinct_patch_windows

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalDistinctWindow
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeGoodDistinctPatchWindows
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleController (PassRow)

theorem solution : NativeGoodCanonicalDistinctWindow.Spec := by
  intro ops ts L parseNames e i mid parseU R B top wb row rb t T s u d words L'
    hmid hR hsep hsum hzero prepared window
  have routed := DynApproxIdx.Main.native_good_distinct_patch_windows R B top wb mid row rb i parseU t L e T
    s u d words L' hmid hR hsep hsum hzero prepared
  rcases routed with ⟨bo, bn, hloc, hbandOld, hbandNew, hsepOld, hsepNew,
    hrawOld, hrawNew, hdisjoint⟩
  rcases window with ⟨texts, name', stable, canonical, named, oldWords, newWords⟩
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
  have hnamed : name' char = u.mem 56 := named
  have oldWords' : wordsAt d.mem bo
      (source (NativePatchRelay.spelling L') (fun _ => false)
        (List.map name' (List.replicate e.oldLength char))) := by
    simpa [NativeStartEditDirectory.before, hnamed] using hrawOld
  have newWords' : wordsAt d.mem bn
      (source (NativePatchRelay.spelling L') (fun _ => false)
        (List.map name' (List.replicate e.newLength char))) := by
    simpa [NativeStartEditDirectory.after, hnamed] using hrawNew
  refine ⟨bo, bn, hloc, ?_⟩
  exact ⟨texts, name', stable, canonical, hnamed, oldWords', newWords'⟩
