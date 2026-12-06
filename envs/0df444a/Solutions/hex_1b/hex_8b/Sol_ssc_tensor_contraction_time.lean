-- Prove2me | solution 1 for ssc_tensor_contraction_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:33:54.438518+00:00
-- url     : https://prove2.me/submissions/db8ec5eb-0b64-4f5a-9d86-6860bc8bc13e

import Definitions.hex_69.hex_63.Def_SscTensor
import Theorems.hex_5e.hex_6a.Thm_ssc_d1_full_time
import Theorems.hex_cd.hex_7a.Thm_ssc_tensor_from_d1

theorem solution (A : ℕ) (_hA : 0 < A) : Ssc.TensorSolver A := by
  exact ssc_tensor_from_d1 A (fun b hb {_} M=>ssc_d1_full_time (A+1) 1 b (A+1) (Nat.succ_pos _) Nat.zero_lt_one hb M)
