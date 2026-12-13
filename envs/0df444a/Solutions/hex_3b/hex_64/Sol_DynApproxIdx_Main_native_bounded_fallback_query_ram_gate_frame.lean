-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_ram_gate_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T22:39:01.826808+00:00
-- url     : https://prove2.me/submissions/44d4a10e-9af3-4cac-ade5-be473d0e30eb

import Definitions.hex_42.hex_70.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMGateFrame
import Theorems.hex_0f.hex_73.Thm_DynApproxIdx_Main_native_bounded_fallback_input_gate_frame

open DynApproxIdx.Main

theorem solution : NativeBoundedFallbackQueryRAMGateFrame.Spec := by
  intro R frame B top root inv a b tmp k x names P T tail κ s s' h hmem hin
  exact ⟨native_bounded_fallback_input_gate_frame R frame a b tmp root inv k T.length κ P tail s s' h.read hmem hin,
    h.snapshot⟩
