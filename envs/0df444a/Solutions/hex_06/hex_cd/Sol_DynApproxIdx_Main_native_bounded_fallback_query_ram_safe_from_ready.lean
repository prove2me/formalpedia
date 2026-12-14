-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_ram_safe_from_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:24:39.335229+00:00
-- url     : https://prove2.me/submissions/c19e32af-a7cc-4e39-a46f-8526a03070dd

import Definitions.hex_ac.hex_aa.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafeFromReady
import Theorems.hex_ad.hex_fa.Thm_DynApproxIdx_Main_native_ready_rejected_query_snapshot_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch)
open DynApproxIdx.Main.NativeRawSearch (Args)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

theorem solution : DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafeFromReady.Spec := by
  intro R U B top inv root k frame x names P T tail κ s ready read
  refine ⟨read,?_⟩
  intro u args d16 d17 d37 d40 d48 d31 words highFrame
  exact DynApproxIdx.Main.native_ready_rejected_query_snapshot_frame R U B top inv root k x names P T tail κ s ready
    u args d16 d17 d37 d40 d48 d31 words highFrame
