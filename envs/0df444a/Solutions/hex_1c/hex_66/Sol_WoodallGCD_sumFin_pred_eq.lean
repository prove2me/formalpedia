-- Prove2me | solution 1 for WoodallGCD.sumFin_pred_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:49:26.150601+00:00
-- url     : https://prove2.me/submissions/c6fa471e-8c4b-4390-b337-8f4098b84854

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_b7.hex_f4.Thm_WoodallGCD_sumFin_shift_helper

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 1) (t : Nat → Int) :
    sumFin τ (fun i => t ((i + τ - 1) % τ)) = sumFin τ t := by
  cases τ with
  | zero => omega
  | succ m =>
    have h := sumFin_shift_helper (m + 1) (by omega) t m (by omega)
    simp only [Nat.add_sub_cancel] at h
    calc
      sumFin (m + 1) (fun i => t ((i + (m + 1) - 1) % (m + 1)))
        = t m + sumFin m t := h
      _ = sumFin m t + t m := by omega
      _ = sumFin (m + 1) t := rfl
