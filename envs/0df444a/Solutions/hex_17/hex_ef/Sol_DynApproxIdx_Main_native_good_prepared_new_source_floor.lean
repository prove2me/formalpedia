-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_new_source_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:16:50.664412+00:00
-- url     : https://prove2.me/submissions/72790dae-a888-45be-bd82-e3f9fa4965d7

import Definitions.hex_0d.hex_8c.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloor
import Theorems.hex_78.hex_a6.Thm_DynApproxIdx_Main_native_good_prepared_buffer_separation

open DynApproxIdx.Main NativeGoodPreparedNewSourceFloor NativeGoodPreparedBufferSeparation
open DualPatchFringes NativeEnterRejectedMode NativeRunBoundaries

theorem solution : NativeGoodPreparedNewSourceFloor.Spec := by
  intro parseU fallbackU top words lower hscale hparse hlower htop
  have hbuffer := native_good_prepared_buffer_separation parseU fallbackU hscale
  have hbase : DualPatchFringes.scratch parseU + 67 ≤ sourceBase fallbackU lower := by
    dsimp [sourceBase]
    have hlen : 3 * lower.toList.length ≤ 3 := Nat.mul_le_mul_left 3 hlower
    have hbuffer' : DualPatchFringes.scratch parseU + 67 ≤
        NativeEnterRejectedMode.middle fallbackU - 3 := by
      exact hbuffer.1
    simp [NativeEnterRejectedMode.middle] at hbuffer'
    omega
  have hparseU : parseU + 1 ≤ DualPatchFringes.scratch parseU + 67 := by
    simp [DualPatchFringes.scratch]
    omega
  have htop' : top + words ≤ sourceBase fallbackU lower :=
    le_trans htop (le_trans (Nat.le_of_succ_le hparseU) hbase)
  have h157 : 157 < DualPatchFringes.scratch parseU + 67 := by
    simp [DualPatchFringes.scratch]
    omega
  exact ⟨hbase, htop', lt_of_lt_of_le h157 hbase⟩
