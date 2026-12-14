-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_s75
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T01:05:04.632198+00:00
-- url     : https://prove2.me/submissions/cd2ffe30-c224-4b57-9a04-9c68e54353dd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_71.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3701
import Theorems.hex_92.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3702
import Theorems.hex_b1.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3703
import Theorems.hex_6c.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3704
import Theorems.hex_d1.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3705
import Theorems.hex_b3.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3706
import Theorems.hex_26.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3707
import Theorems.hex_f3.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3708
import Theorems.hex_d7.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3709
import Theorems.hex_f7.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3710
import Theorems.hex_5f.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3711
import Theorems.hex_0b.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3712
import Theorems.hex_42.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3713
import Theorems.hex_a2.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3714
import Theorems.hex_e3.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3715
import Theorems.hex_ec.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3716
import Theorems.hex_0f.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3717
import Theorems.hex_61.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3718
import Theorems.hex_a6.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3719
import Theorems.hex_96.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3720
import Theorems.hex_21.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3721
import Theorems.hex_54.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3722
import Theorems.hex_7d.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3723
import Theorems.hex_27.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3724
import Theorems.hex_b0.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3725
import Theorems.hex_b0.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3726
import Theorems.hex_8d.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3727
import Theorems.hex_c6.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3728
import Theorems.hex_5f.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3729
import Theorems.hex_92.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3730
import Theorems.hex_c3.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3731
import Theorems.hex_a9.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3732
import Theorems.hex_df.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3733
import Theorems.hex_d1.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3734
import Theorems.hex_e0.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3735
import Theorems.hex_10.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3736
import Theorems.hex_54.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3737
import Theorems.hex_59.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3738
import Theorems.hex_d8.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3739
import Theorems.hex_83.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3740
import Theorems.hex_aa.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3741
import Theorems.hex_ae.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3742
import Theorems.hex_e5.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3743
import Theorems.hex_09.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3744
import Theorems.hex_b2.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3745
import Theorems.hex_16.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3746
import Theorems.hex_99.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3747
import Theorems.hex_3c.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3748
import Theorems.hex_69.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3749
import Theorems.hex_f1.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3750

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_s75` (blocks [51717000, 51717500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51717000 <= b) (hhi : b < 51717500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51717250 with h24 | h24
  · rcases Nat.lt_or_ge b 51717130 with h12 | h12
    · rcases Nat.lt_or_ge b 51717070 with h6 | h6
      · rcases Nat.lt_or_ge b 51717040 with h3 | h3
        · rcases Nat.lt_or_ge b 51717020 with h1 | h1
          · rcases Nat.lt_or_ge b 51717010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3701 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3702 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51717030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3703 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3704 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51717060 with h5 | h5
          · rcases Nat.lt_or_ge b 51717050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3705 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3706 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3707 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51717100 with h9 | h9
        · rcases Nat.lt_or_ge b 51717090 with h8 | h8
          · rcases Nat.lt_or_ge b 51717080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3708 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3709 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3710 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51717120 with h11 | h11
          · rcases Nat.lt_or_ge b 51717110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3711 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3712 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3713 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51717190 with h18 | h18
      · rcases Nat.lt_or_ge b 51717160 with h15 | h15
        · rcases Nat.lt_or_ge b 51717150 with h14 | h14
          · rcases Nat.lt_or_ge b 51717140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3714 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3715 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3716 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51717180 with h17 | h17
          · rcases Nat.lt_or_ge b 51717170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3717 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3718 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3719 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51717220 with h21 | h21
        · rcases Nat.lt_or_ge b 51717210 with h20 | h20
          · rcases Nat.lt_or_ge b 51717200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3720 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3721 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3722 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51717240 with h23 | h23
          · rcases Nat.lt_or_ge b 51717230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3723 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3724 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3725 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51717380 with h37 | h37
    · rcases Nat.lt_or_ge b 51717320 with h31 | h31
      · rcases Nat.lt_or_ge b 51717290 with h28 | h28
        · rcases Nat.lt_or_ge b 51717270 with h26 | h26
          · rcases Nat.lt_or_ge b 51717260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3726 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3727 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51717280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3728 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3729 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51717310 with h30 | h30
          · rcases Nat.lt_or_ge b 51717300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3730 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3731 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3732 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51717350 with h34 | h34
        · rcases Nat.lt_or_ge b 51717340 with h33 | h33
          · rcases Nat.lt_or_ge b 51717330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3733 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3734 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3735 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51717370 with h36 | h36
          · rcases Nat.lt_or_ge b 51717360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3736 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3737 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3738 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51717440 with h43 | h43
      · rcases Nat.lt_or_ge b 51717410 with h40 | h40
        · rcases Nat.lt_or_ge b 51717400 with h39 | h39
          · rcases Nat.lt_or_ge b 51717390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3739 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3740 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3741 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51717430 with h42 | h42
          · rcases Nat.lt_or_ge b 51717420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3742 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3743 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3744 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51717470 with h46 | h46
        · rcases Nat.lt_or_ge b 51717460 with h45 | h45
          · rcases Nat.lt_or_ge b 51717450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3745 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3746 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3747 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51717490 with h48 | h48
          · rcases Nat.lt_or_ge b 51717480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3748 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3749 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3750 b hb (by omega) (by omega)
