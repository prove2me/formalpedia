-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_new_span_after_old
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:31:04.876576+00:00
-- url     : https://prove2.me/submissions/417c0480-b803-4ad0-8470-22ac86d19469

import Definitions.hex_c2.hex_78.Def_DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOld
import Theorems.hex_46.hex_9c.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor_shifted
import Theorems.hex_d2.hex_22.Thm_DynApproxIdx_Main_native_published_window_separation
import Theorems.hex_7c.hex_9d.Thm_DynApproxIdx_Main_native_prepared_new_window_separated_span

open DynApproxIdx.Main NativeGoodPreparedNewSpanAfterOld NativeGoodPreparedNewSourceFloorShifted
open NativePublishedWindowSeparation NativePreparedNewWindowSeparatedSpan
open NativeExecutePatchPair NativePatchWindowLoad DualPatchFringes NativeNumericFormation
open NativeRunBoundaries SignatureArena RangeTree.RAM DynBrooks

theorem solution : NativeGoodPreparedNewSpanAfterOld.Spec := by
  intro bits σ B top words start root parseU fallbackU e x y w side t L L' g before after
    hpub hframe hspan hdisjoint hxsrc hxlimit hysrc hylimit hxmid hymid hscale hparse hlow hup halloc hmid htop hstart
  rcases hpub with ⟨_, _, _, _, _, _, _, hsourceStart, _⟩
  have hsourceStart' : x.source ≤ start := by omega
  have hseparation := native_published_window_separation e x y start
    hxmid hymid hlow hup hdisjoint hxsrc hxlimit hysrc hylimit hsourceStart'
  have hspanSeparation : x.limit ≤ y.middle - 3 * e.lower.toList.length ∨
      y.middle + 3 * y.ids.length + 3 * e.upper.toList.length ≤ start := by
    rcases hseparation with hfirst | hsecond
    · rw [hysrc] at hfirst
      exact Or.inl hfirst
    · rw [hylimit] at hsecond
      exact Or.inr hsecond
  have hfloor := native_good_prepared_new_source_floor_shifted parseU fallbackU top words y.middle
    e.lower hscale hparse hlow halloc hmid
  exact native_prepared_new_window_separated_span top words start x.limit y.middle w side
    e.lower e.upper y.ids before after hframe hspan htop hstart hfloor.2.2
    hfloor.2.1 hspanSeparation
