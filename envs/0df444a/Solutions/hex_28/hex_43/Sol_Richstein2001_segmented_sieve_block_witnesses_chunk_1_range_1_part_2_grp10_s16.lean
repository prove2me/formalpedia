-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_s16
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T00:08:22.512077+00:00
-- url     : https://prove2.me/submissions/c04c18e1-0a87-4e61-a9c7-9d39cf8d4a09

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_47.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0751
import Theorems.hex_60.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0752
import Theorems.hex_82.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0753
import Theorems.hex_ac.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0754
import Theorems.hex_ec.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0755
import Theorems.hex_03.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0756
import Theorems.hex_31.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0757
import Theorems.hex_f5.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0758
import Theorems.hex_f9.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0759
import Theorems.hex_ed.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0760
import Theorems.hex_74.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0761
import Theorems.hex_0d.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0762
import Theorems.hex_e5.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0763
import Theorems.hex_11.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0764
import Theorems.hex_93.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0765
import Theorems.hex_dc.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0766
import Theorems.hex_f3.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0767
import Theorems.hex_d0.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0768
import Theorems.hex_28.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0769
import Theorems.hex_f0.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0770
import Theorems.hex_c6.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0771
import Theorems.hex_13.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0772
import Theorems.hex_1a.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0773
import Theorems.hex_11.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0774
import Theorems.hex_9f.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0775
import Theorems.hex_bd.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0776
import Theorems.hex_e9.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0777
import Theorems.hex_8e.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0778
import Theorems.hex_74.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0779
import Theorems.hex_db.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0780
import Theorems.hex_f4.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0781
import Theorems.hex_10.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0782
import Theorems.hex_be.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0783
import Theorems.hex_34.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0784
import Theorems.hex_4b.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0785
import Theorems.hex_8a.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0786
import Theorems.hex_a1.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0787
import Theorems.hex_06.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0788
import Theorems.hex_27.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0789
import Theorems.hex_11.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0790
import Theorems.hex_76.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0791
import Theorems.hex_85.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0792
import Theorems.hex_e9.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0793
import Theorems.hex_60.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0794
import Theorems.hex_98.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0795
import Theorems.hex_c5.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0796
import Theorems.hex_df.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0797
import Theorems.hex_c2.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0798
import Theorems.hex_b8.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0799
import Theorems.hex_50.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0800

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_s16` (blocks [51367500, 51368000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51367500 <= b) (hhi : b < 51368000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51367750 with h24 | h24
  · rcases Nat.lt_or_ge b 51367630 with h12 | h12
    · rcases Nat.lt_or_ge b 51367570 with h6 | h6
      · rcases Nat.lt_or_ge b 51367540 with h3 | h3
        · rcases Nat.lt_or_ge b 51367520 with h1 | h1
          · rcases Nat.lt_or_ge b 51367510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0751 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0752 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51367530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0753 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0754 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51367560 with h5 | h5
          · rcases Nat.lt_or_ge b 51367550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0755 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0756 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0757 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51367600 with h9 | h9
        · rcases Nat.lt_or_ge b 51367590 with h8 | h8
          · rcases Nat.lt_or_ge b 51367580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0758 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0759 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0760 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51367620 with h11 | h11
          · rcases Nat.lt_or_ge b 51367610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0761 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0762 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0763 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51367690 with h18 | h18
      · rcases Nat.lt_or_ge b 51367660 with h15 | h15
        · rcases Nat.lt_or_ge b 51367650 with h14 | h14
          · rcases Nat.lt_or_ge b 51367640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0764 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0765 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0766 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51367680 with h17 | h17
          · rcases Nat.lt_or_ge b 51367670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0767 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0768 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0769 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51367720 with h21 | h21
        · rcases Nat.lt_or_ge b 51367710 with h20 | h20
          · rcases Nat.lt_or_ge b 51367700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0770 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0771 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0772 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51367740 with h23 | h23
          · rcases Nat.lt_or_ge b 51367730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0773 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0774 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0775 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51367880 with h37 | h37
    · rcases Nat.lt_or_ge b 51367820 with h31 | h31
      · rcases Nat.lt_or_ge b 51367790 with h28 | h28
        · rcases Nat.lt_or_ge b 51367770 with h26 | h26
          · rcases Nat.lt_or_ge b 51367760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0776 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0777 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51367780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0778 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0779 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51367810 with h30 | h30
          · rcases Nat.lt_or_ge b 51367800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0780 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0781 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0782 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51367850 with h34 | h34
        · rcases Nat.lt_or_ge b 51367840 with h33 | h33
          · rcases Nat.lt_or_ge b 51367830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0783 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0784 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0785 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51367870 with h36 | h36
          · rcases Nat.lt_or_ge b 51367860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0786 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0787 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0788 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51367940 with h43 | h43
      · rcases Nat.lt_or_ge b 51367910 with h40 | h40
        · rcases Nat.lt_or_ge b 51367900 with h39 | h39
          · rcases Nat.lt_or_ge b 51367890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0789 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0790 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0791 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51367930 with h42 | h42
          · rcases Nat.lt_or_ge b 51367920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0792 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0793 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0794 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51367970 with h46 | h46
        · rcases Nat.lt_or_ge b 51367960 with h45 | h45
          · rcases Nat.lt_or_ge b 51367950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0795 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0796 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0797 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51367990 with h48 | h48
          · rcases Nat.lt_or_ge b 51367980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0798 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0799 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k0800 b hb (by omega) (by omega)
