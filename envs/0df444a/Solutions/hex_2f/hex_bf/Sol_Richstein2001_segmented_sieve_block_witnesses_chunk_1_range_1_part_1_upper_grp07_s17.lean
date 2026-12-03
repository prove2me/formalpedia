-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_s17
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-03T06:23:09.496717+00:00
-- url     : https://prove2.me/submissions/8e2d2840-d406-4e7d-9e11-ed58ad9c9398

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d1.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0801
import Theorems.hex_5e.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0802
import Theorems.hex_48.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0803
import Theorems.hex_14.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0804
import Theorems.hex_87.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0805
import Theorems.hex_c2.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0806
import Theorems.hex_e8.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0807
import Theorems.hex_bb.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0808
import Theorems.hex_8c.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0809
import Theorems.hex_fd.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0810
import Theorems.hex_80.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0811
import Theorems.hex_f9.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0812
import Theorems.hex_d3.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0813
import Theorems.hex_16.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0814
import Theorems.hex_24.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0815
import Theorems.hex_be.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0816
import Theorems.hex_c9.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0817
import Theorems.hex_21.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0818
import Theorems.hex_9c.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0819
import Theorems.hex_bb.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0820
import Theorems.hex_ef.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0821
import Theorems.hex_d4.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0822
import Theorems.hex_73.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0823
import Theorems.hex_2e.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0824
import Theorems.hex_51.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0825
import Theorems.hex_84.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0826
import Theorems.hex_30.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0827
import Theorems.hex_fa.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0828
import Theorems.hex_2c.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0829
import Theorems.hex_be.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0830
import Theorems.hex_79.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0831
import Theorems.hex_be.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0832
import Theorems.hex_7e.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0833
import Theorems.hex_5c.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0834
import Theorems.hex_a2.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0835
import Theorems.hex_d1.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0836
import Theorems.hex_9a.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0837
import Theorems.hex_49.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0838
import Theorems.hex_20.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0839
import Theorems.hex_f0.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0840
import Theorems.hex_41.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0841
import Theorems.hex_18.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0842
import Theorems.hex_40.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0843
import Theorems.hex_b6.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0844
import Theorems.hex_8c.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0845
import Theorems.hex_64.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0846
import Theorems.hex_bb.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0847
import Theorems.hex_8e.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0848
import Theorems.hex_e8.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0849
import Theorems.hex_bc.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_s17` (blocks [50315000, 50315500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50315000 <= b) (hhi : b < 50315500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50315250 with h24 | h24
  · rcases Nat.lt_or_ge b 50315130 with h12 | h12
    · rcases Nat.lt_or_ge b 50315070 with h6 | h6
      · rcases Nat.lt_or_ge b 50315040 with h3 | h3
        · rcases Nat.lt_or_ge b 50315020 with h1 | h1
          · rcases Nat.lt_or_ge b 50315010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0801 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0802 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50315030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0803 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0804 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50315060 with h5 | h5
          · rcases Nat.lt_or_ge b 50315050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0805 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0806 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0807 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50315100 with h9 | h9
        · rcases Nat.lt_or_ge b 50315090 with h8 | h8
          · rcases Nat.lt_or_ge b 50315080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0808 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0809 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0810 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50315120 with h11 | h11
          · rcases Nat.lt_or_ge b 50315110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0811 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0812 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0813 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50315190 with h18 | h18
      · rcases Nat.lt_or_ge b 50315160 with h15 | h15
        · rcases Nat.lt_or_ge b 50315150 with h14 | h14
          · rcases Nat.lt_or_ge b 50315140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0814 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0815 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0816 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50315180 with h17 | h17
          · rcases Nat.lt_or_ge b 50315170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0817 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0818 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0819 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50315220 with h21 | h21
        · rcases Nat.lt_or_ge b 50315210 with h20 | h20
          · rcases Nat.lt_or_ge b 50315200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0820 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0821 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0822 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50315240 with h23 | h23
          · rcases Nat.lt_or_ge b 50315230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0823 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0824 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0825 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50315380 with h37 | h37
    · rcases Nat.lt_or_ge b 50315320 with h31 | h31
      · rcases Nat.lt_or_ge b 50315290 with h28 | h28
        · rcases Nat.lt_or_ge b 50315270 with h26 | h26
          · rcases Nat.lt_or_ge b 50315260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0826 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0827 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50315280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0828 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0829 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50315310 with h30 | h30
          · rcases Nat.lt_or_ge b 50315300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0830 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0831 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0832 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50315350 with h34 | h34
        · rcases Nat.lt_or_ge b 50315340 with h33 | h33
          · rcases Nat.lt_or_ge b 50315330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0833 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0834 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0835 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50315370 with h36 | h36
          · rcases Nat.lt_or_ge b 50315360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0836 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0837 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0838 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50315440 with h43 | h43
      · rcases Nat.lt_or_ge b 50315410 with h40 | h40
        · rcases Nat.lt_or_ge b 50315400 with h39 | h39
          · rcases Nat.lt_or_ge b 50315390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0839 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0840 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0841 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50315430 with h42 | h42
          · rcases Nat.lt_or_ge b 50315420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0842 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0843 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0844 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50315470 with h46 | h46
        · rcases Nat.lt_or_ge b 50315460 with h45 | h45
          · rcases Nat.lt_or_ge b 50315450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0845 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0846 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0847 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50315490 with h48 | h48
          · rcases Nat.lt_or_ge b 50315480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0848 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0849 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0850 b hb (by omega) (by omega)
