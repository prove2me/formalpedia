-- Prove2me | solution 2 for DynApproxIdx.Main.native_scheduled_new_source_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:20:35.250423+00:00
-- url     : https://prove2.me/submissions/dee51bb5-3744-4fc3-9361-2020cc8ad863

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
