-- Prove2me | solution 2 for DynApproxIdx.Main.native_bounded_fallback_query_ram_safe_from_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:25:18.405254+00:00
-- url     : https://prove2.me/submissions/facbb637-b7a9-4801-8123-07e0f9239cfa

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
