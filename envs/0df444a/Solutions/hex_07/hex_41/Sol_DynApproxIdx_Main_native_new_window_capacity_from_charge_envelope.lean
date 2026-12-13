-- Prove2me | solution 1 for DynApproxIdx.Main.native_new_window_capacity_from_charge_envelope
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T23:21:47.024292+00:00
-- url     : https://prove2.me/submissions/d5551384-900f-452e-88b9-df98722d441f

import Definitions.hex_bb.hex_e9.Def_DynApproxIdx_Main_NativeNewWindowCapacityFromChargeEnvelope

open DynApproxIdx.Main
open NativeEnterRejectedMode NativeRunBoundaries NativeNewWindowCapacityFromChargeEnvelope

theorem solution : NativeNewWindowCapacityFromChargeEnvelope.Spec := by
  intro parseU fallbackU top words lower totalCharge individualCharge hscale hlower htop hcharge hindividual
  unfold middle
  omega
