-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_plan_new_window_geometry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:57:51.738504+00:00
-- url     : https://prove2.me/submissions/9f2dc580-fdfb-4b5a-8dc3-d8cd68f37fe2

import Definitions.hex_be.hex_1d.Def_DynApproxIdx_Main_NativeGoodScheduledPlanNewWindowGeometry
import Theorems.hex_82.hex_4c.Thm_DynApproxIdx_Main_native_good_plan_ready_new_window_geometry
import Theorems.hex_ed.hex_65.Thm_DynApproxIdx_Main_native_scheduled_narrow_fits_parse_scale

open DynApproxIdx.Main NativeGoodScheduledPlanNewWindowGeometry NativeGoodPlanReadyNewWindowGeometry
open NativeScheduledNarrowFitsParseScale NativeExecuteEditLayer NativeExecutePatchPair
open NativePatchWindowLoad NativeGoodFallbackPatchBankWindow NativeRunBoundaries
open DualPatchFringes SignatureArena NativeEnterRejectedMode FixedScaleController

theorem solution : NativeGoodScheduledPlanNewWindowGeometry.Spec := by
  intro bits b s power H rawNew σ B top words start fallbackU phase p w side before after
    hs hp hraw hH hphase hU hpass hbank hmiddle hrows hframe hspan hfallback hlower hupper
    halloc htop hstart
  let n := (NativeRunBoundaries.narrow p.edges.lower p.edges.upper p.after).length
  have hn : n ≤ rawNew+2*phase+2 := by
    simp [n, NativeRunBoundaries.narrow, NativeRunBoundaries.one]
    omega
  have hsize := native_scheduled_narrow_fits_parse_scale b s power H rawNew phase n
    hs hp hraw hH hphase hn
  have hparse : 2 ≤ arenaSize b power s := by
    have hpow : 1 ≤ (s+3)^power := Nat.one_le_pow power (s+3) (by omega)
    dsimp [arenaSize]
    nlinarith
  have hgeom := native_good_plan_ready_new_window_geometry σ B top words start
    (arenaSize b power s) fallbackU phase n p w side before after hU hpass hbank hmiddle
    hframe hspan rfl hfallback hparse hlower hsize halloc htop hstart
  exact hgeom
