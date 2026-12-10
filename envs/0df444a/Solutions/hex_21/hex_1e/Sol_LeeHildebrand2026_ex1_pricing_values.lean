-- Prove2me | solution 1 for LeeHildebrand2026.ex1_pricing_values
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:24:25.488132+00:00
-- url     : https://prove2.me/submissions/3bff59d4-41e1-40ca-adaa-60f84bcd467b

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution :
    rowPay (fun j i => ex1B i j) 1 ![0, 1/2, 0, 1/2] = 3/2 ∧
    rowPay (fun j i => ex1B i j) 2 ![0, 1/2, 0, 1/2] = 1 ∧
    rowPay (fun j i => ex1B i j) 3 ![0, 1/2, 0, 1/2] = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rowPay, ex1B, Fin.sum_univ_four] <;> norm_num


