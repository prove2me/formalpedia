-- Prove2me | solution 1 for QuantumKExtendibility.gram_block_gershgorin_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:29:40.582135+00:00
-- url     : https://prove2.me/submissions/26833770-7462-4ee4-8453-946a66fe8fc8

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0
import Theorems.hex_81.hex_74.Thm_QuantumKExtendibility_list_cauchy_schwarz_sq

open QuantumKExtendibility

theorem solution (P0 D : Int) (hP0 : 0 ≤ P0) (vs : List Int) :
    D * listSumSq vs + P0 * (listSum vs * listSum vs - listSumSq vs) ≤
      (((vs.length : Int) - 1) * P0 + D) * listSumSq vs := by
  have hcs := list_cauchy_schwarz_sq vs
  have hmul : P0 * (listSum vs * listSum vs - listSumSq vs) ≤
      P0 * ((vs.length : Int) * listSumSq vs - listSumSq vs) := by
    exact Int.mul_le_mul_of_nonneg_left (by omega) hP0
  have hrhs : (((vs.length : Int) - 1) * P0 + D) * listSumSq vs =
      D * listSumSq vs + P0 * ((vs.length : Int) * listSumSq vs - listSumSq vs) := by
    have h1 : ((vs.length : Int) - 1) * P0 = (vs.length : Int) * P0 - P0 := by
      rw [Int.sub_mul, Int.one_mul]
    rw [h1, Int.add_mul, Int.sub_mul, Int.mul_sub]
    have h2 : (vs.length : Int) * P0 * listSumSq vs = P0 * ((vs.length : Int) * listSumSq vs) := by ac_rfl
    rw [h2]
    omega
  rw [hrhs]
  omega
