-- Prove2me | solution 1 for LiebMarcus.thm_fock_mult_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:40:20.092925+00:00
-- url     : https://prove2.me/submissions/26533bc2-d395-45a3-ac11-1ab5f62cde0b

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (α d k : Nat) (h : α ≤ d) :
    risingProd α k ≤ risingProd d k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    simp only [risingProd]
    exact Nat.mul_le_mul ih (by omega)
