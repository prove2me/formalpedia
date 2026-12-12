-- Prove2me | solution 2 for StrongBMVStabilitySharp.sum_diag_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:46:05.115882+00:00
-- url     : https://prove2.me/submissions/3ee876a3-fc9d-4701-a2f2-317a8b999a10

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_88.hex_19.Thm_StrongBMVStabilitySharp_sumInt_add
import Theorems.hex_1b.hex_91.Thm_StrongBMVStabilitySharp_sumInt_congr
import Theorems.hex_b8.hex_da.Thm_StrongBMVStabilitySharp_sumInt_succ_front

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (d : Nat) (f : Nat → Int) :
    sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => f j))
      = sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * f j) := by
  induction d with
  | zero => simp [sumInt]
  | succ d ih =>
    rw [sumInt_succ_front]
    have hhead : d + 1 - 0 + 1 = d + 2 := by omega
    rw [hhead]
    have htail : sumInt (d + 1) (fun i => sumInt (d + 1 - (i + 1) + 1) (fun j => f j))
               = sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => f j)) := by
      apply sumInt_congr; intro i _; congr 1; omega
    rw [htail, ih]
    change (sumInt (d + 1) f + f (d + 1)) + sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * f j)
         = sumInt (d + 1) (fun j => ((d + 1 + 1 - j : Nat) : Int) * f j) + ((d + 1 + 1 - (d + 1) : Nat) : Int) * f (d + 1)
    have hsplit : sumInt (d + 1) (fun j => ((d + 1 + 1 - j : Nat) : Int) * f j)
                = sumInt (d + 1) (fun j => f j + ((d + 1 - j : Nat) : Int) * f j) := by
      apply sumInt_congr; intro j hj
      have h1 : ((d + 1 + 1 - j : Nat) : Int) = 1 + ((d + 1 - j : Nat) : Int) := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    rw [hsplit, sumInt_add]
    have hlast : ((d + 1 + 1 - (d + 1) : Nat) : Int) = 1 := by omega
    rw [hlast, Int.one_mul]
    omega
