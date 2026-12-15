-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_s18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:40:20.982708+00:00
-- url     : https://prove2.me/submissions/3be32fa8-8fd3-4fb0-bd8f-98edcd173697

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_16.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0851
import Theorems.hex_6b.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0852
import Theorems.hex_4b.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0853
import Theorems.hex_9a.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0854
import Theorems.hex_15.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0855
import Theorems.hex_58.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0856
import Theorems.hex_23.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0857
import Theorems.hex_81.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0858
import Theorems.hex_8e.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0859
import Theorems.hex_5b.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0860
import Theorems.hex_f7.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0861
import Theorems.hex_8a.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0862
import Theorems.hex_d4.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0863
import Theorems.hex_68.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0864
import Theorems.hex_fa.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0865
import Theorems.hex_93.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0866
import Theorems.hex_ca.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0867
import Theorems.hex_02.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0868
import Theorems.hex_e3.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0869
import Theorems.hex_42.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0870
import Theorems.hex_9a.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0871
import Theorems.hex_75.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0872
import Theorems.hex_5b.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0873
import Theorems.hex_22.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0874
import Theorems.hex_4e.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0875
import Theorems.hex_76.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0876
import Theorems.hex_00.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0877
import Theorems.hex_1b.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0878
import Theorems.hex_d9.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0879
import Theorems.hex_e9.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0880
import Theorems.hex_b8.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0881
import Theorems.hex_17.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0882
import Theorems.hex_17.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0883
import Theorems.hex_0a.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0884
import Theorems.hex_51.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0885
import Theorems.hex_e2.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0886
import Theorems.hex_0c.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0887
import Theorems.hex_ef.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0888
import Theorems.hex_cd.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0889
import Theorems.hex_70.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0890
import Theorems.hex_12.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0891
import Theorems.hex_aa.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0892
import Theorems.hex_fb.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0893
import Theorems.hex_df.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0894
import Theorems.hex_10.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0895
import Theorems.hex_0b.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0896
import Theorems.hex_38.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0897
import Theorems.hex_4b.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0898
import Theorems.hex_b3.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0899
import Theorems.hex_cc.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50761000 <= b) (hhi : b < 50761500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50761250 : b < 50761250 then
    if h_50761120 : b < 50761120 then
      if h_50761060 : b < 50761060 then
        if h_50761030 : b < 50761030 then
          if h_50761010 : b < 50761010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0851 b hb (by omega) (by omega)
          else
            if h_50761020 : b < 50761020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0853 b hb (by omega) (by omega)
        else
          if h_50761040 : b < 50761040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0854 b hb (by omega) (by omega)
          else
            if h_50761050 : b < 50761050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0856 b hb (by omega) (by omega)
      else
        if h_50761090 : b < 50761090 then
          if h_50761070 : b < 50761070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0857 b hb (by omega) (by omega)
          else
            if h_50761080 : b < 50761080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0859 b hb (by omega) (by omega)
        else
          if h_50761100 : b < 50761100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0860 b hb (by omega) (by omega)
          else
            if h_50761110 : b < 50761110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0862 b hb (by omega) (by omega)
    else
      if h_50761180 : b < 50761180 then
        if h_50761150 : b < 50761150 then
          if h_50761130 : b < 50761130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0863 b hb (by omega) (by omega)
          else
            if h_50761140 : b < 50761140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0865 b hb (by omega) (by omega)
        else
          if h_50761160 : b < 50761160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0866 b hb (by omega) (by omega)
          else
            if h_50761170 : b < 50761170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0868 b hb (by omega) (by omega)
      else
        if h_50761210 : b < 50761210 then
          if h_50761190 : b < 50761190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0869 b hb (by omega) (by omega)
          else
            if h_50761200 : b < 50761200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0871 b hb (by omega) (by omega)
        else
          if h_50761230 : b < 50761230 then
            if h_50761220 : b < 50761220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0873 b hb (by omega) (by omega)
          else
            if h_50761240 : b < 50761240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0875 b hb (by omega) (by omega)
  else
    if h_50761370 : b < 50761370 then
      if h_50761310 : b < 50761310 then
        if h_50761280 : b < 50761280 then
          if h_50761260 : b < 50761260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0876 b hb (by omega) (by omega)
          else
            if h_50761270 : b < 50761270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0878 b hb (by omega) (by omega)
        else
          if h_50761290 : b < 50761290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0879 b hb (by omega) (by omega)
          else
            if h_50761300 : b < 50761300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0881 b hb (by omega) (by omega)
      else
        if h_50761340 : b < 50761340 then
          if h_50761320 : b < 50761320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0882 b hb (by omega) (by omega)
          else
            if h_50761330 : b < 50761330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0884 b hb (by omega) (by omega)
        else
          if h_50761350 : b < 50761350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0885 b hb (by omega) (by omega)
          else
            if h_50761360 : b < 50761360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0887 b hb (by omega) (by omega)
    else
      if h_50761430 : b < 50761430 then
        if h_50761400 : b < 50761400 then
          if h_50761380 : b < 50761380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0888 b hb (by omega) (by omega)
          else
            if h_50761390 : b < 50761390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0890 b hb (by omega) (by omega)
        else
          if h_50761410 : b < 50761410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0891 b hb (by omega) (by omega)
          else
            if h_50761420 : b < 50761420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0893 b hb (by omega) (by omega)
      else
        if h_50761460 : b < 50761460 then
          if h_50761440 : b < 50761440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0894 b hb (by omega) (by omega)
          else
            if h_50761450 : b < 50761450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0896 b hb (by omega) (by omega)
        else
          if h_50761480 : b < 50761480 then
            if h_50761470 : b < 50761470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0898 b hb (by omega) (by omega)
          else
            if h_50761490 : b < 50761490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0900 b hb (by omega) (by omega)
