-- Prove2me | solution 1 for DynApproxIdx.Main.native_paired_character_empty_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T00:27:28.83804+00:00
-- url     : https://prove2.me/submissions/9a50aa18-74d4-4dfe-88d4-527cec16d947

import Definitions.hex_79.hex_4e.Def_DynApproxIdx_Main_NativePairedCharacterEmptyCount
import Theorems.hex_8e.hex_34.Thm_DynApproxIdx_Main_native_paired_character_lifetime_count

open DynApproxIdx.Main
open DynApproxIdx.Main.NativePairedCharacterEmptyCount
open DynApproxIdx.Main.NativePairedCharacterLifetimeCount
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass

theorem solution : NativePairedCharacterEmptyCount.Spec := by
  intro s n t oldRows newRows hn ht0 hvalid hmid hstep hrows
  have h := native_paired_character_lifetime_count s n t oldRows newRows hn hvalid hmid hstep hrows
  have hzero : count (t 0) = 0 := by rw [ht0]; rfl
  omega
