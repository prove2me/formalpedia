-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s33
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T03:02:15.723181+00:00
-- url     : https://prove2.me/submissions/1a2fed32-757a-4726-b70a-357bbb9879b2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a4.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0801
import Theorems.hex_c0.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0802
import Theorems.hex_3c.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0803
import Theorems.hex_bc.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0804
import Theorems.hex_04.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0805
import Theorems.hex_a8.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0806
import Theorems.hex_a5.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0807
import Theorems.hex_e9.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0808
import Theorems.hex_cb.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0809
import Theorems.hex_68.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0810
import Theorems.hex_49.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0811
import Theorems.hex_f9.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0812
import Theorems.hex_3c.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0813
import Theorems.hex_ef.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0814
import Theorems.hex_fc.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0815
import Theorems.hex_bd.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0816
import Theorems.hex_97.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0817
import Theorems.hex_ad.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0818
import Theorems.hex_3b.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0819
import Theorems.hex_7c.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0820
import Theorems.hex_61.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0821
import Theorems.hex_bf.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0822
import Theorems.hex_39.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0823
import Theorems.hex_3b.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0824
import Theorems.hex_5e.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0825

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s33` (blocks [52176000, 52176500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52176000 <= b) (hhi : b < 52176500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52176260 with h12 | h12
  · rcases Nat.lt_or_ge b 52176140 with h6 | h6
    · rcases Nat.lt_or_ge b 52176080 with h3 | h3
      · rcases Nat.lt_or_ge b 52176040 with h1 | h1
        · rcases Nat.lt_or_ge b 52176020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0801 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0802 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52176060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0803 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0804 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52176120 with h5 | h5
        · rcases Nat.lt_or_ge b 52176100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0805 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0806 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0807 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52176200 with h9 | h9
      · rcases Nat.lt_or_ge b 52176180 with h8 | h8
        · rcases Nat.lt_or_ge b 52176160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0808 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0809 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0810 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52176240 with h11 | h11
        · rcases Nat.lt_or_ge b 52176220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0811 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0812 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0813 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52176380 with h18 | h18
    · rcases Nat.lt_or_ge b 52176320 with h15 | h15
      · rcases Nat.lt_or_ge b 52176300 with h14 | h14
        · rcases Nat.lt_or_ge b 52176280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0814 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0815 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0816 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52176360 with h17 | h17
        · rcases Nat.lt_or_ge b 52176340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0817 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0818 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0819 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52176440 with h21 | h21
      · rcases Nat.lt_or_ge b 52176420 with h20 | h20
        · rcases Nat.lt_or_ge b 52176400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0820 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0821 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0822 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52176480 with h23 | h23
        · rcases Nat.lt_or_ge b 52176460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0823 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0824 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0825 b hb (by omega) (by omega)
