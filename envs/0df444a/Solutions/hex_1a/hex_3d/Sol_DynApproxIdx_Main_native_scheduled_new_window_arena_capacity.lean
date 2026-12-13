-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_new_window_arena_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:16:11.192838+00:00
-- url     : https://prove2.me/submissions/fb8b2ca1-8d44-4d42-9d45-da23bddfffb5

import Definitions.hex_58.hex_2a.Def_DynApproxIdx_Main_NativeScheduledNewWindowArenaCapacity
import Theorems.hex_09.hex_38.Thm_DynApproxIdx_Main_native_scheduled_paired_arena_charge
import Theorems.hex_07.hex_41.Thm_DynApproxIdx_Main_native_new_window_capacity_from_charge_envelope

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecutePatchPair DynApproxIdx.Main.NativeRunBoundaries DynApproxIdx.Main.NativeNumericBatch DynApproxIdx.Main.NumericParsePass DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NativeScheduledPairedArenaCharge DynApproxIdx.Main.NativeNewWindowCapacityFromChargeEnvelope
open DynApproxIdx.Main.NativeScheduledNewWindowArenaCapacity

theorem solution : DynApproxIdx.Main.NativeScheduledNewWindowArenaCapacity.Spec := by
  intro bits b s power σ B top root H rawOld rawNew e x y w side t L c words start root' L' g d fallbackU lower
    hs hbase hraw hH hp hscale htop hlower hold hnew hpub hNext hOldText hNewText hedge j hj
  let total := Finset.sum (Finset.range H) (fun j =>
    wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j) +
    wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j))
  have htotal : total ≤ 68*DynApproxIdx.Main.FixedScaleController.arenaSize b power s := by
    exact native_scheduled_paired_arena_charge b s power σ B top root H rawOld rawNew
      e x y w side t L c words start root' L' g d hs hbase hraw hH hp hold hnew hpub hNext hOldText hNewText hedge
  have hmember : j ∈ Finset.range H := Finset.mem_range.mpr hj
  have hnonneg : ∀ i ∈ Finset.range H,
      0 ≤ wordCharge (count (t i)+(x i).size (e i))*(x i).size (e i) +
        wordCharge (count (pack (t i) ((x i).rows (e i) (side i))).2+(y i).size (e i))*(y i).size (e i) := by
    intro i hi
    exact Nat.zero_le _
  have hpair := Finset.single_le_sum hnonneg hmember
  have hnewTerm :
      wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) ≤
        wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j) +
          wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) := by omega
  have hindividual :
      wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) ≤ total := by
    exact hnewTerm.trans (by simpa [total] using hpair)
  have hlow : (lower j).toList.length ≤ 1 := by
    rw [hlower j hj]
    exact (hedge j hj).1
  have hbound := native_new_window_capacity_from_charge_envelope
    (DynApproxIdx.Main.FixedScaleController.arenaSize b power s) fallbackU top (words j) (lower j) total
    (wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j))
    hscale hlow
    (htop j hj) (by simpa [total] using htotal) hindividual
  have hlowerEq := hlower j hj
  simpa [hlowerEq] using hbound

