-- Prove2me | solution 1 for SeidelMatrixCore.quad15Y_mod3_triple
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:08:24.939426+00:00
-- url     : https://prove2.me/submissions/d75d7f98-2433-4a7c-9e8b-04288d89a81b

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1
import Theorems.hex_85.hex_46.Thm_SeidelMatrixCore_quad15Y_succ_succ

open SeidelMatrixCore

theorem solution (m : Nat) :
    quad15Y m % 3 = (m % 3 : Int) ∧
    quad15Y (m + 1) % 3 = ((m + 1) % 3 : Int) := by
  induction m with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    rw [quad15Y_succ_succ]
    omega
