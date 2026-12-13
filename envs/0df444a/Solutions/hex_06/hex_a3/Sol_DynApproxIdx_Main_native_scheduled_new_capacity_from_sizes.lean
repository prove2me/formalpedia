-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_new_capacity_from_sizes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:05:04.61916+00:00
-- url     : https://prove2.me/submissions/414337ba-729e-40ce-9152-fff0d8d30bbb

import Definitions.hex_db.hex_7a.Def_DynApproxIdx_Main_NativeScheduledNewCapacityFromSizes
import Theorems.hex_4f.hex_5c.Thm_DynApproxIdx_Main_native_scheduled_paired_charge_envelope_from_sizes
import Theorems.hex_be.hex_0d.Thm_DynApproxIdx_Main_native_scheduled_charge_fits_arena
import Theorems.hex_07.hex_41.Thm_DynApproxIdx_Main_native_new_window_capacity_from_charge_envelope

open DynApproxIdx.Main
open NativeScheduledNewCapacityFromSizes NativeScheduledPairedChargeEnvelopeFromSizes
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass OrderedNameTable
open FixedScaleController NativeScheduledChargeFitsArena NativeNewWindowCapacityFromChargeEnvelope

theorem solution : NativeScheduledNewCapacityFromSizes.Spec := by
  intro bits b s power σ B top root H rawOld rawNew e x y w side t L c words start root' L' g d fallbackU lower
    hs hbase hraw hH hp hscale htop hlower hold hpub hNext hOldText hNewSize hedge
  let M := count (t 0)+H*(rawOld+2*H+2)+rawOld+rawNew+4*H+4
  let total := Finset.sum (Finset.range H) (fun j =>
    wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j)+
    wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j))
  have hEnvelope := native_scheduled_paired_charge_envelope_from_sizes σ B top root H M rawOld rawNew
    e x y w side t L c words start root' L' g d hold hpub hNext hOldText hNewSize hedge
  have hFits := native_scheduled_charge_fits_arena b s power H (count (t 0)) rawOld rawNew
    hs hbase hraw hH hp
  have htotal : total ≤ 68*arenaSize b power s := by
    dsimp [total, M] at *
    exact hEnvelope.trans hFits
  intro j hj
  let charge := wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)
  let f := fun i =>
    wordCharge (count (t i)+(x i).size (e i))*(x i).size (e i)+
    wordCharge (count (pack (t i) ((x i).rows (e i) (side i))).2+(y i).size (e i))*(y i).size (e i)
  have hjmem : j ∈ Finset.range H := Finset.mem_range.mpr hj
  have hsum : f j ≤ Finset.sum (Finset.range H) f :=
    Finset.single_le_sum (f := f) (fun i hi => Nat.zero_le (f i)) hjmem
  have hterm : charge ≤ f j := by
    dsimp [charge, f]
    omega
  have hcharge : charge ≤ total := by
    calc
      charge ≤ f j := hterm
      _ ≤ Finset.sum (Finset.range H) f := hsum
      _ = total := by rfl
  have hlow := hedge j hj
  have hlow' : (lower j).toList.length ≤ 1 := by
    rw [hlower j hj]
    exact hlow.1
  exact native_new_window_capacity_from_charge_envelope (arenaSize b power s) fallbackU
    top (words j) (lower j) total charge hscale hlow'
    (htop j hj) htotal hcharge

