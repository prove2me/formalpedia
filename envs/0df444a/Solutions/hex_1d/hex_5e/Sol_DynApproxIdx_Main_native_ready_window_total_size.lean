-- Prove2me | solution 1 for DynApproxIdx.Main.native_ready_window_total_size
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T23:13:57.533953+00:00
-- url     : https://prove2.me/submissions/941d948e-3294-4fe1-bf47-33e8cdd0362d

import Definitions.hex_d0.hex_e1.Def_DynApproxIdx_Main_NativeReadyWindowTotalSize
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size

open DynApproxIdx.Main
open NativeExecutePatchPair NativeReadyWindowSize NativeReadyWindowTotalSize

theorem solution : NativeReadyWindowTotalSize.Spec := by
  intro bits σ B top root H e x y w side t L c rawOld rawNew hold hnew hOldText hNewText hedge
  calc
    Finset.sum (Finset.range H) (fun j => (x j).size (e j) + (y j).size (e j)) ≤
        Finset.sum (Finset.range H) (fun _ => rawOld + rawNew + 4*H + 4) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < H := Finset.mem_range.mp hj
      have hOld := native_ready_window_size σ B top root .old (e j) (x j)
        (w j) (side j) (t j) (L j) (c j) (hold j hjlt)
      have hNew := native_ready_window_size σ B top root .new (e j) (y j)
        (w j) (side j) (t j) (L j) (c j) (hnew j hjlt)
      have hOldText' := hOldText j hjlt
      have hNewText' := hNewText j hjlt
      rcases hedge j hjlt with ⟨hlower, hupper⟩
      omega
    _ = H * (rawOld + rawNew + 4*H + 4) := by simp
