-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_s77
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:47:55.091127+00:00
-- url     : https://prove2.me/submissions/a5bea8d1-7462-473e-93e1-cb75e0e5209b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_3c.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3801
import Theorems.hex_c2.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3802
import Theorems.hex_09.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3803
import Theorems.hex_b1.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3804
import Theorems.hex_e2.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3805
import Theorems.hex_b6.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3806
import Theorems.hex_c4.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3807
import Theorems.hex_0c.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3808
import Theorems.hex_ed.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3809
import Theorems.hex_ad.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3810
import Theorems.hex_4d.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3811
import Theorems.hex_27.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3812
import Theorems.hex_50.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3813
import Theorems.hex_91.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3814
import Theorems.hex_a5.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3815
import Theorems.hex_20.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3816
import Theorems.hex_9d.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3817
import Theorems.hex_06.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3818
import Theorems.hex_3c.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3819
import Theorems.hex_4e.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3820
import Theorems.hex_db.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3821
import Theorems.hex_16.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3822
import Theorems.hex_e3.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3823
import Theorems.hex_c7.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3824
import Theorems.hex_ff.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3825
import Theorems.hex_b9.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3826
import Theorems.hex_6f.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3827
import Theorems.hex_8e.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3828
import Theorems.hex_ba.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3829
import Theorems.hex_a6.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3830
import Theorems.hex_5f.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3831
import Theorems.hex_05.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3832
import Theorems.hex_a2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3833
import Theorems.hex_99.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3834
import Theorems.hex_f7.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3835
import Theorems.hex_61.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3836
import Theorems.hex_5d.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3837
import Theorems.hex_13.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3838
import Theorems.hex_a3.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3839
import Theorems.hex_fc.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3840
import Theorems.hex_0d.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3841
import Theorems.hex_09.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3842
import Theorems.hex_d4.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3843
import Theorems.hex_fc.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3844
import Theorems.hex_89.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3845
import Theorems.hex_d1.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3846
import Theorems.hex_a0.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3847
import Theorems.hex_f9.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3848
import Theorems.hex_9e.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3849
import Theorems.hex_62.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51718000 <= b) (hhi : b < 51718500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51718250 : b < 51718250 then
    if h_51718120 : b < 51718120 then
      if h_51718060 : b < 51718060 then
        if h_51718030 : b < 51718030 then
          if h_51718010 : b < 51718010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3801 b hb (by omega) (by omega)
          else
            if h_51718020 : b < 51718020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3803 b hb (by omega) (by omega)
        else
          if h_51718040 : b < 51718040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3804 b hb (by omega) (by omega)
          else
            if h_51718050 : b < 51718050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3806 b hb (by omega) (by omega)
      else
        if h_51718090 : b < 51718090 then
          if h_51718070 : b < 51718070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3807 b hb (by omega) (by omega)
          else
            if h_51718080 : b < 51718080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3809 b hb (by omega) (by omega)
        else
          if h_51718100 : b < 51718100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3810 b hb (by omega) (by omega)
          else
            if h_51718110 : b < 51718110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3812 b hb (by omega) (by omega)
    else
      if h_51718180 : b < 51718180 then
        if h_51718150 : b < 51718150 then
          if h_51718130 : b < 51718130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3813 b hb (by omega) (by omega)
          else
            if h_51718140 : b < 51718140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3815 b hb (by omega) (by omega)
        else
          if h_51718160 : b < 51718160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3816 b hb (by omega) (by omega)
          else
            if h_51718170 : b < 51718170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3818 b hb (by omega) (by omega)
      else
        if h_51718210 : b < 51718210 then
          if h_51718190 : b < 51718190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3819 b hb (by omega) (by omega)
          else
            if h_51718200 : b < 51718200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3821 b hb (by omega) (by omega)
        else
          if h_51718230 : b < 51718230 then
            if h_51718220 : b < 51718220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3823 b hb (by omega) (by omega)
          else
            if h_51718240 : b < 51718240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3825 b hb (by omega) (by omega)
  else
    if h_51718370 : b < 51718370 then
      if h_51718310 : b < 51718310 then
        if h_51718280 : b < 51718280 then
          if h_51718260 : b < 51718260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3826 b hb (by omega) (by omega)
          else
            if h_51718270 : b < 51718270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3828 b hb (by omega) (by omega)
        else
          if h_51718290 : b < 51718290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3829 b hb (by omega) (by omega)
          else
            if h_51718300 : b < 51718300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3831 b hb (by omega) (by omega)
      else
        if h_51718340 : b < 51718340 then
          if h_51718320 : b < 51718320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3832 b hb (by omega) (by omega)
          else
            if h_51718330 : b < 51718330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3834 b hb (by omega) (by omega)
        else
          if h_51718350 : b < 51718350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3835 b hb (by omega) (by omega)
          else
            if h_51718360 : b < 51718360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3837 b hb (by omega) (by omega)
    else
      if h_51718430 : b < 51718430 then
        if h_51718400 : b < 51718400 then
          if h_51718380 : b < 51718380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3838 b hb (by omega) (by omega)
          else
            if h_51718390 : b < 51718390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3840 b hb (by omega) (by omega)
        else
          if h_51718410 : b < 51718410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3841 b hb (by omega) (by omega)
          else
            if h_51718420 : b < 51718420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3843 b hb (by omega) (by omega)
      else
        if h_51718460 : b < 51718460 then
          if h_51718440 : b < 51718440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3844 b hb (by omega) (by omega)
          else
            if h_51718450 : b < 51718450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3846 b hb (by omega) (by omega)
        else
          if h_51718480 : b < 51718480 then
            if h_51718470 : b < 51718470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3848 b hb (by omega) (by omega)
          else
            if h_51718490 : b < 51718490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3850 b hb (by omega) (by omega)
