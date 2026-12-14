-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s55
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:04:52.150313+00:00
-- url     : https://prove2.me/submissions/4d14c661-eb5f-4341-bcea-aaea09699ba1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e6.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2701
import Theorems.hex_d1.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2702
import Theorems.hex_d9.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2703
import Theorems.hex_80.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2704
import Theorems.hex_1f.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2705
import Theorems.hex_5a.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2706
import Theorems.hex_7e.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2707
import Theorems.hex_19.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2708
import Theorems.hex_aa.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2709
import Theorems.hex_c2.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2710
import Theorems.hex_85.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2711
import Theorems.hex_a8.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2712
import Theorems.hex_a1.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2713
import Theorems.hex_f0.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2714
import Theorems.hex_3f.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2715
import Theorems.hex_fc.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2716
import Theorems.hex_46.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2717
import Theorems.hex_9d.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2718
import Theorems.hex_99.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2719
import Theorems.hex_7a.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2720
import Theorems.hex_82.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2721
import Theorems.hex_f3.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2722
import Theorems.hex_58.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2723
import Theorems.hex_89.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2724
import Theorems.hex_55.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2725
import Theorems.hex_49.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2726
import Theorems.hex_d5.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2727
import Theorems.hex_81.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2728
import Theorems.hex_b1.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2729
import Theorems.hex_8a.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2730
import Theorems.hex_79.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2731
import Theorems.hex_54.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2732
import Theorems.hex_c0.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2733
import Theorems.hex_f5.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2734
import Theorems.hex_e0.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2735
import Theorems.hex_52.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2736
import Theorems.hex_12.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2737
import Theorems.hex_56.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2738
import Theorems.hex_d7.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2739
import Theorems.hex_31.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2740
import Theorems.hex_3e.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2741
import Theorems.hex_e7.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2742
import Theorems.hex_ca.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2743
import Theorems.hex_1b.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2744
import Theorems.hex_6e.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2745
import Theorems.hex_a8.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2746
import Theorems.hex_1c.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2747
import Theorems.hex_2b.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2748
import Theorems.hex_9b.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2749
import Theorems.hex_9e.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51227000 <= b) (hhi : b < 51227500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51227250 : b < 51227250 then
    if h_51227120 : b < 51227120 then
      if h_51227060 : b < 51227060 then
        if h_51227030 : b < 51227030 then
          if h_51227010 : b < 51227010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2701 b hb (by omega) (by omega)
          else
            if h_51227020 : b < 51227020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2703 b hb (by omega) (by omega)
        else
          if h_51227040 : b < 51227040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2704 b hb (by omega) (by omega)
          else
            if h_51227050 : b < 51227050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2706 b hb (by omega) (by omega)
      else
        if h_51227090 : b < 51227090 then
          if h_51227070 : b < 51227070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2707 b hb (by omega) (by omega)
          else
            if h_51227080 : b < 51227080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2709 b hb (by omega) (by omega)
        else
          if h_51227100 : b < 51227100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2710 b hb (by omega) (by omega)
          else
            if h_51227110 : b < 51227110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2712 b hb (by omega) (by omega)
    else
      if h_51227180 : b < 51227180 then
        if h_51227150 : b < 51227150 then
          if h_51227130 : b < 51227130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2713 b hb (by omega) (by omega)
          else
            if h_51227140 : b < 51227140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2715 b hb (by omega) (by omega)
        else
          if h_51227160 : b < 51227160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2716 b hb (by omega) (by omega)
          else
            if h_51227170 : b < 51227170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2718 b hb (by omega) (by omega)
      else
        if h_51227210 : b < 51227210 then
          if h_51227190 : b < 51227190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2719 b hb (by omega) (by omega)
          else
            if h_51227200 : b < 51227200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2721 b hb (by omega) (by omega)
        else
          if h_51227230 : b < 51227230 then
            if h_51227220 : b < 51227220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2723 b hb (by omega) (by omega)
          else
            if h_51227240 : b < 51227240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2725 b hb (by omega) (by omega)
  else
    if h_51227370 : b < 51227370 then
      if h_51227310 : b < 51227310 then
        if h_51227280 : b < 51227280 then
          if h_51227260 : b < 51227260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2726 b hb (by omega) (by omega)
          else
            if h_51227270 : b < 51227270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2728 b hb (by omega) (by omega)
        else
          if h_51227290 : b < 51227290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2729 b hb (by omega) (by omega)
          else
            if h_51227300 : b < 51227300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2731 b hb (by omega) (by omega)
      else
        if h_51227340 : b < 51227340 then
          if h_51227320 : b < 51227320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2732 b hb (by omega) (by omega)
          else
            if h_51227330 : b < 51227330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2734 b hb (by omega) (by omega)
        else
          if h_51227350 : b < 51227350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2735 b hb (by omega) (by omega)
          else
            if h_51227360 : b < 51227360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2737 b hb (by omega) (by omega)
    else
      if h_51227430 : b < 51227430 then
        if h_51227400 : b < 51227400 then
          if h_51227380 : b < 51227380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2738 b hb (by omega) (by omega)
          else
            if h_51227390 : b < 51227390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2740 b hb (by omega) (by omega)
        else
          if h_51227410 : b < 51227410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2741 b hb (by omega) (by omega)
          else
            if h_51227420 : b < 51227420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2743 b hb (by omega) (by omega)
      else
        if h_51227460 : b < 51227460 then
          if h_51227440 : b < 51227440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2744 b hb (by omega) (by omega)
          else
            if h_51227450 : b < 51227450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2746 b hb (by omega) (by omega)
        else
          if h_51227480 : b < 51227480 then
            if h_51227470 : b < 51227470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2748 b hb (by omega) (by omega)
          else
            if h_51227490 : b < 51227490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2750 b hb (by omega) (by omega)
