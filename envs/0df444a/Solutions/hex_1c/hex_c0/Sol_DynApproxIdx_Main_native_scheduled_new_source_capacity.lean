-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_new_source_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:20:34.939842+00:00
-- url     : https://prove2.me/submissions/aa88fefe-b658-4354-b3e8-1a585be709ee

import Definitions.hex_ba.hex_11.Def_DynApproxIdx_Main_NativeScheduledNewSourceCapacity

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecutePatchPair DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.NativeEnterRejectedMode DynApproxIdx.Main.NativeScheduledNewSourceCapacity

theorem solution : NativeScheduledNewSourceCapacity.Spec := by
  intro H fallbackU lower y capacity hcapacity hmiddle hsource j hj
  have hmid := hmiddle j hj
  have hcap := hcapacity j hj
  have hsrc := hsource j hj
  rw [hsrc]
  omega
