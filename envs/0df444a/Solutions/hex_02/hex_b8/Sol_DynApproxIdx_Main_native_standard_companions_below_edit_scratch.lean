-- Prove2me | solution 1 for DynApproxIdx.Main.native_standard_companions_below_edit_scratch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T17:44:07.887835+00:00
-- url     : https://prove2.me/submissions/a48b8a52-5c18-4ffb-8635-6b36e92faf98

import Definitions.hex_34.hex_07.Def_DynApproxIdx_Main_NativeStandardCompanionsBelowEditScratch

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeParseLevelsInit DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation

theorem solution : DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch.Spec := by
  intro R B jobs U H ops arenas harenas hU l hl q hq k hk
  subst arenas
  cases hkind : NativeParseInfo.kind (ops l) <;>
    constructor <;>
    simp [arenaAt, hkind, NativeParseLevelsInit.arenas,
      MeasuredSpliceCompanion.base, DualPatchFringes.scratch] <;> omega

