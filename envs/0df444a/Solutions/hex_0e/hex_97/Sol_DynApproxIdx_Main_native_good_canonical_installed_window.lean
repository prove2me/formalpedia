-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_installed_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:30:05.20879+00:00
-- url     : https://prove2.me/submissions/d46576af-ab94-4503-9083-fa292edb7d1f

import Definitions.hex_b4.hex_a0.Def_DynApproxIdx_Main_NativeGoodCanonicalInstalledWindow
import Theorems.hex_0d.hex_0b.Thm_DynApproxIdx_Main_native_good_canonical_distinct_window
import Theorems.hex_fc.hex_6f.Thm_DynApproxIdx_Main_native_good_distinct_pointer_install

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalInstalledWindow
open DynApproxIdx.Main.NativeGoodCanonicalDistinctWindow
open DynApproxIdx.Main.NativeGoodDistinctPointerInstall
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.FixedScaleController (PassRow)
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodCanonicalInstalledWindow.Spec := by
  intro ops ts L parseNames e i mid parseU R B top wb row rb t T s u d words L'
    hparse hmid hR hsep hsum hzero prepared window
  have shifted := native_good_canonical_distinct_window ops ts L parseNames e i mid parseU R B
    top wb row rb t T s u d words L' hmid hR hsep hsum hzero prepared window
  rcases shifted with ⟨bo, bn, hloc, window'⟩
  have hbo : 160 ≤ bo - 3 := by
    dsimp [DualPatchFringes.scratch] at hsep
    rcases hloc with ⟨hbo, hbn⟩ | ⟨hbo, hbn⟩ <;> omega
  have hbn : 160 ≤ bn - 3 := by
    dsimp [DualPatchFringes.scratch] at hsep
    rcases hloc with ⟨hbo, hbn⟩ | ⟨hbo, hbn⟩ <;> omega
  have hboR : bo < R := by
    rcases hloc with ⟨hbo, hbn⟩ | ⟨hbo, hbn⟩ <;> omega
  have hbnR : bn < R := by
    rcases hloc with ⟨hbo, hbn⟩ | ⟨hbo, hbn⟩ <;> omega
  obtain ⟨d', heval, hptrOld, hptrNew, window'', hframe⟩ :=
    native_good_distinct_pointer_install R ops ts L parseNames e i bo bn u d L'
      window' hbo hbn hboR hbnR
  exact ⟨bo, bn, d', hloc, heval, hptrOld, hptrNew, window'', hframe⟩
