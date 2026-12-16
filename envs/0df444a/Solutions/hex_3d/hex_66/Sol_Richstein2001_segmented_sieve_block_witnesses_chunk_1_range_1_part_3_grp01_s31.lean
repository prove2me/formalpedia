-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_s31
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T16:58:03.993797+00:00
-- url     : https://prove2.me/submissions/0b25172b-10a5-42f3-8a6c-cb8d7a9d3a23

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5b.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0751
import Theorems.hex_c0.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0752
import Theorems.hex_7e.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0753
import Theorems.hex_b0.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0754
import Theorems.hex_db.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0755
import Theorems.hex_b8.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0756
import Theorems.hex_ec.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0757
import Theorems.hex_73.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0758
import Theorems.hex_e9.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0759
import Theorems.hex_96.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0760
import Theorems.hex_71.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0761
import Theorems.hex_2e.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0762
import Theorems.hex_b3.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0763
import Theorems.hex_40.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0764
import Theorems.hex_02.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0765
import Theorems.hex_b2.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0766
import Theorems.hex_c5.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0767
import Theorems.hex_30.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0768
import Theorems.hex_f2.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0769
import Theorems.hex_f7.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0770
import Theorems.hex_81.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0771
import Theorems.hex_ee.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0772
import Theorems.hex_55.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0773
import Theorems.hex_0f.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0774
import Theorems.hex_37.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0775

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_s31` (blocks [52015000, 52015500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52015000 <= b) (hhi : b < 52015500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52015260 with h12 | h12
  · rcases Nat.lt_or_ge b 52015140 with h6 | h6
    · rcases Nat.lt_or_ge b 52015080 with h3 | h3
      · rcases Nat.lt_or_ge b 52015040 with h1 | h1
        · rcases Nat.lt_or_ge b 52015020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0751 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0752 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52015060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0753 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0754 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52015120 with h5 | h5
        · rcases Nat.lt_or_ge b 52015100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0755 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0756 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0757 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52015200 with h9 | h9
      · rcases Nat.lt_or_ge b 52015180 with h8 | h8
        · rcases Nat.lt_or_ge b 52015160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0758 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0759 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0760 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52015240 with h11 | h11
        · rcases Nat.lt_or_ge b 52015220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0761 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0762 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0763 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52015380 with h18 | h18
    · rcases Nat.lt_or_ge b 52015320 with h15 | h15
      · rcases Nat.lt_or_ge b 52015300 with h14 | h14
        · rcases Nat.lt_or_ge b 52015280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0764 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0765 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0766 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52015360 with h17 | h17
        · rcases Nat.lt_or_ge b 52015340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0767 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0768 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0769 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52015440 with h21 | h21
      · rcases Nat.lt_or_ge b 52015420 with h20 | h20
        · rcases Nat.lt_or_ge b 52015400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0770 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0771 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0772 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52015480 with h23 | h23
        · rcases Nat.lt_or_ge b 52015460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0773 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0774 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k0775 b hb (by omega) (by omega)
