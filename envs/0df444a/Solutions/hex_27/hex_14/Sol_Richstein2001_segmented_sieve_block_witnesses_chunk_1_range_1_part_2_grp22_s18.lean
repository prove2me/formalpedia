-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s18
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T09:12:30.50024+00:00
-- url     : https://prove2.me/submissions/7c46fee4-e091-470f-a50b-5dee55d82f94

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9f.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0851
import Theorems.hex_6a.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0852
import Theorems.hex_dc.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0853
import Theorems.hex_45.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0854
import Theorems.hex_d0.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0855
import Theorems.hex_d3.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0856
import Theorems.hex_c1.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0857
import Theorems.hex_f8.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0858
import Theorems.hex_90.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0859
import Theorems.hex_ff.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0860
import Theorems.hex_0a.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0861
import Theorems.hex_30.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0862
import Theorems.hex_8f.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0863
import Theorems.hex_82.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0864
import Theorems.hex_e7.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0865
import Theorems.hex_82.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0866
import Theorems.hex_bb.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0867
import Theorems.hex_69.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0868
import Theorems.hex_d6.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0869
import Theorems.hex_76.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0870
import Theorems.hex_bd.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0871
import Theorems.hex_06.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0872
import Theorems.hex_97.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0873
import Theorems.hex_fe.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0874
import Theorems.hex_a9.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0875
import Theorems.hex_db.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0876
import Theorems.hex_fd.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0877
import Theorems.hex_6e.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0878
import Theorems.hex_15.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0879
import Theorems.hex_5a.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0880
import Theorems.hex_2a.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0881
import Theorems.hex_24.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0882
import Theorems.hex_49.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0883
import Theorems.hex_12.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0884
import Theorems.hex_19.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0885
import Theorems.hex_7d.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0886
import Theorems.hex_0d.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0887
import Theorems.hex_d8.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0888
import Theorems.hex_67.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0889
import Theorems.hex_4a.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0890
import Theorems.hex_95.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0891
import Theorems.hex_98.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0892
import Theorems.hex_87.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0893
import Theorems.hex_2a.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0894
import Theorems.hex_0a.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0895
import Theorems.hex_b0.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0896
import Theorems.hex_44.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0897
import Theorems.hex_6c.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0898
import Theorems.hex_de.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0899
import Theorems.hex_2c.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0900

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s18` (blocks [51848500, 51849000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51848500 <= b) (hhi : b < 51849000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51848750 with h24 | h24
  · rcases Nat.lt_or_ge b 51848630 with h12 | h12
    · rcases Nat.lt_or_ge b 51848570 with h6 | h6
      · rcases Nat.lt_or_ge b 51848540 with h3 | h3
        · rcases Nat.lt_or_ge b 51848520 with h1 | h1
          · rcases Nat.lt_or_ge b 51848510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0851 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0852 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51848530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0853 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0854 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51848560 with h5 | h5
          · rcases Nat.lt_or_ge b 51848550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0855 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0856 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0857 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51848600 with h9 | h9
        · rcases Nat.lt_or_ge b 51848590 with h8 | h8
          · rcases Nat.lt_or_ge b 51848580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0858 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0859 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0860 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51848620 with h11 | h11
          · rcases Nat.lt_or_ge b 51848610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0861 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0862 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0863 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51848690 with h18 | h18
      · rcases Nat.lt_or_ge b 51848660 with h15 | h15
        · rcases Nat.lt_or_ge b 51848650 with h14 | h14
          · rcases Nat.lt_or_ge b 51848640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0864 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0865 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0866 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51848680 with h17 | h17
          · rcases Nat.lt_or_ge b 51848670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0867 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0868 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0869 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51848720 with h21 | h21
        · rcases Nat.lt_or_ge b 51848710 with h20 | h20
          · rcases Nat.lt_or_ge b 51848700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0870 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0871 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0872 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51848740 with h23 | h23
          · rcases Nat.lt_or_ge b 51848730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0873 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0874 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0875 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51848880 with h37 | h37
    · rcases Nat.lt_or_ge b 51848820 with h31 | h31
      · rcases Nat.lt_or_ge b 51848790 with h28 | h28
        · rcases Nat.lt_or_ge b 51848770 with h26 | h26
          · rcases Nat.lt_or_ge b 51848760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0876 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0877 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51848780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0878 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0879 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51848810 with h30 | h30
          · rcases Nat.lt_or_ge b 51848800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0880 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0881 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0882 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51848850 with h34 | h34
        · rcases Nat.lt_or_ge b 51848840 with h33 | h33
          · rcases Nat.lt_or_ge b 51848830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0883 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0884 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0885 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51848870 with h36 | h36
          · rcases Nat.lt_or_ge b 51848860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0886 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0887 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0888 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51848940 with h43 | h43
      · rcases Nat.lt_or_ge b 51848910 with h40 | h40
        · rcases Nat.lt_or_ge b 51848900 with h39 | h39
          · rcases Nat.lt_or_ge b 51848890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0889 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0890 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0891 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51848930 with h42 | h42
          · rcases Nat.lt_or_ge b 51848920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0892 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0893 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0894 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51848970 with h46 | h46
        · rcases Nat.lt_or_ge b 51848960 with h45 | h45
          · rcases Nat.lt_or_ge b 51848950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0895 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0896 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0897 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51848990 with h48 | h48
          · rcases Nat.lt_or_ge b 51848980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0898 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0899 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0900 b hb (by omega) (by omega)
