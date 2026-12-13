-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_paired_arena_charge
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:10:38.709536+00:00
-- url     : https://prove2.me/submissions/00d6fa52-1aa9-42bc-aed6-642983ae2479

import Definitions.hex_75.hex_66.Def_DynApproxIdx_Main_NativeScheduledPairedArenaCharge
import Theorems.hex_01.hex_0f.Thm_DynApproxIdx_Main_native_scheduled_paired_window_charge_envelope
import Theorems.hex_be.hex_0d.Thm_DynApproxIdx_Main_native_scheduled_charge_fits_arena

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecutePatchPair DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.NativeNumericBatch DynApproxIdx.Main.NumericParsePass
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NativeScheduledPairedWindowChargeEnvelope
open DynApproxIdx.Main.NativeScheduledChargeFitsArena
open DynApproxIdx.Main.NativeScheduledPairedArenaCharge

theorem solution : NativeScheduledPairedArenaCharge.Spec := by
  intro bits b s power σ B top root H rawOld rawNew e x y w side t L c words start root' L' g d
    hs hbase hraw hH hp hold hnew hpub hNext hOldText hNewText hedge
  have hEnvelope := native_scheduled_paired_window_charge_envelope σ B top root H rawOld rawNew
    e x y w side t L c words start root' L' g d hold hnew hpub hNext hOldText hNewText hedge
  have hFits := native_scheduled_charge_fits_arena b s power H
    (OrderedNameTable.count (t 0)) rawOld rawNew hs hbase hraw hH hp
  exact hEnvelope.trans hFits
