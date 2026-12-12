-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s77
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-12T20:30:31.911328+00:00
-- url     : https://prove2.me/submissions/a15fb483-d7f7-4b75-973e-ece937ca71c4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a9.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3801
import Theorems.hex_9b.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3802
import Theorems.hex_8e.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3803
import Theorems.hex_1a.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3804
import Theorems.hex_95.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3805
import Theorems.hex_07.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3806
import Theorems.hex_1f.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3807
import Theorems.hex_90.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3808
import Theorems.hex_68.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3809
import Theorems.hex_18.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3810
import Theorems.hex_ee.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3811
import Theorems.hex_d9.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3812
import Theorems.hex_1b.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3813
import Theorems.hex_20.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3814
import Theorems.hex_fc.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3815
import Theorems.hex_e6.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3816
import Theorems.hex_f2.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3817
import Theorems.hex_dd.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3818
import Theorems.hex_dc.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3819
import Theorems.hex_7d.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3820
import Theorems.hex_47.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3821
import Theorems.hex_9a.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3822
import Theorems.hex_2e.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3823
import Theorems.hex_bd.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3824
import Theorems.hex_1b.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3825
import Theorems.hex_3e.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3826
import Theorems.hex_3c.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3827
import Theorems.hex_71.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3828
import Theorems.hex_07.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3829
import Theorems.hex_7b.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3830
import Theorems.hex_a7.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3831
import Theorems.hex_fe.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3832
import Theorems.hex_c0.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3833
import Theorems.hex_c1.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3834
import Theorems.hex_23.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3835
import Theorems.hex_cf.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3836
import Theorems.hex_73.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3837
import Theorems.hex_cf.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3838
import Theorems.hex_2d.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3839
import Theorems.hex_42.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3840
import Theorems.hex_0b.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3841
import Theorems.hex_de.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3842
import Theorems.hex_51.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3843
import Theorems.hex_db.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3844
import Theorems.hex_eb.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3845
import Theorems.hex_a6.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3846
import Theorems.hex_2f.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3847
import Theorems.hex_88.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3848
import Theorems.hex_c5.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3849
import Theorems.hex_58.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s77` (blocks [51318000, 51318500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51318000 <= b) (hhi : b < 51318500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51318250 with h24 | h24
  · rcases Nat.lt_or_ge b 51318130 with h12 | h12
    · rcases Nat.lt_or_ge b 51318070 with h6 | h6
      · rcases Nat.lt_or_ge b 51318040 with h3 | h3
        · rcases Nat.lt_or_ge b 51318020 with h1 | h1
          · rcases Nat.lt_or_ge b 51318010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3801 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3802 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51318030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3803 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3804 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51318060 with h5 | h5
          · rcases Nat.lt_or_ge b 51318050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3805 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3806 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3807 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51318100 with h9 | h9
        · rcases Nat.lt_or_ge b 51318090 with h8 | h8
          · rcases Nat.lt_or_ge b 51318080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3808 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3809 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3810 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51318120 with h11 | h11
          · rcases Nat.lt_or_ge b 51318110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3811 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3812 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3813 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51318190 with h18 | h18
      · rcases Nat.lt_or_ge b 51318160 with h15 | h15
        · rcases Nat.lt_or_ge b 51318150 with h14 | h14
          · rcases Nat.lt_or_ge b 51318140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3814 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3815 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3816 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51318180 with h17 | h17
          · rcases Nat.lt_or_ge b 51318170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3817 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3818 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3819 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51318220 with h21 | h21
        · rcases Nat.lt_or_ge b 51318210 with h20 | h20
          · rcases Nat.lt_or_ge b 51318200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3820 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3821 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3822 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51318240 with h23 | h23
          · rcases Nat.lt_or_ge b 51318230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3823 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3824 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3825 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51318380 with h37 | h37
    · rcases Nat.lt_or_ge b 51318320 with h31 | h31
      · rcases Nat.lt_or_ge b 51318290 with h28 | h28
        · rcases Nat.lt_or_ge b 51318270 with h26 | h26
          · rcases Nat.lt_or_ge b 51318260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3826 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3827 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51318280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3828 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3829 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51318310 with h30 | h30
          · rcases Nat.lt_or_ge b 51318300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3830 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3831 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3832 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51318350 with h34 | h34
        · rcases Nat.lt_or_ge b 51318340 with h33 | h33
          · rcases Nat.lt_or_ge b 51318330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3833 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3834 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3835 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51318370 with h36 | h36
          · rcases Nat.lt_or_ge b 51318360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3836 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3837 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3838 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51318440 with h43 | h43
      · rcases Nat.lt_or_ge b 51318410 with h40 | h40
        · rcases Nat.lt_or_ge b 51318400 with h39 | h39
          · rcases Nat.lt_or_ge b 51318390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3839 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3840 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3841 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51318430 with h42 | h42
          · rcases Nat.lt_or_ge b 51318420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3842 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3843 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3844 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51318470 with h46 | h46
        · rcases Nat.lt_or_ge b 51318460 with h45 | h45
          · rcases Nat.lt_or_ge b 51318450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3845 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3846 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3847 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51318490 with h48 | h48
          · rcases Nat.lt_or_ge b 51318480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3848 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3849 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k3850 b hb (by omega) (by omega)
