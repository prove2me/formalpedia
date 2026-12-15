-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_s54
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:33:55.199042+00:00
-- url     : https://prove2.me/submissions/4ffc82e5-4947-432f-b6b2-6c70136825f4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ea.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2651
import Theorems.hex_93.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2652
import Theorems.hex_c5.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2653
import Theorems.hex_f3.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2654
import Theorems.hex_e0.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2655
import Theorems.hex_9c.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2656
import Theorems.hex_45.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2657
import Theorems.hex_08.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2658
import Theorems.hex_ac.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2659
import Theorems.hex_72.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2660
import Theorems.hex_29.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2661
import Theorems.hex_a5.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2662
import Theorems.hex_36.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2663
import Theorems.hex_71.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2664
import Theorems.hex_dd.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2665
import Theorems.hex_1e.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2666
import Theorems.hex_e6.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2667
import Theorems.hex_51.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2668
import Theorems.hex_4d.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2669
import Theorems.hex_03.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2670
import Theorems.hex_79.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2671
import Theorems.hex_c5.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2672
import Theorems.hex_f2.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2673
import Theorems.hex_35.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2674
import Theorems.hex_06.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2675
import Theorems.hex_b8.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2676
import Theorems.hex_5c.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2677
import Theorems.hex_70.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2678
import Theorems.hex_96.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2679
import Theorems.hex_34.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2680
import Theorems.hex_35.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2681
import Theorems.hex_84.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2682
import Theorems.hex_19.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2683
import Theorems.hex_1c.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2684
import Theorems.hex_59.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2685
import Theorems.hex_39.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2686
import Theorems.hex_40.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2687
import Theorems.hex_2d.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2688
import Theorems.hex_89.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2689
import Theorems.hex_b4.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2690
import Theorems.hex_24.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2691
import Theorems.hex_e6.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2692
import Theorems.hex_5a.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2693
import Theorems.hex_3a.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2694
import Theorems.hex_cf.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2695
import Theorems.hex_99.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2696
import Theorems.hex_f2.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2697
import Theorems.hex_f9.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2698
import Theorems.hex_8e.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2699
import Theorems.hex_78.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2700

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50729500 <= b) (hhi : b < 50730000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50729750 : b < 50729750 then
    if h_50729620 : b < 50729620 then
      if h_50729560 : b < 50729560 then
        if h_50729530 : b < 50729530 then
          if h_50729510 : b < 50729510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2651 b hb (by omega) (by omega)
          else
            if h_50729520 : b < 50729520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2652 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2653 b hb (by omega) (by omega)
        else
          if h_50729540 : b < 50729540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2654 b hb (by omega) (by omega)
          else
            if h_50729550 : b < 50729550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2655 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2656 b hb (by omega) (by omega)
      else
        if h_50729590 : b < 50729590 then
          if h_50729570 : b < 50729570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2657 b hb (by omega) (by omega)
          else
            if h_50729580 : b < 50729580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2658 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2659 b hb (by omega) (by omega)
        else
          if h_50729600 : b < 50729600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2660 b hb (by omega) (by omega)
          else
            if h_50729610 : b < 50729610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2661 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2662 b hb (by omega) (by omega)
    else
      if h_50729680 : b < 50729680 then
        if h_50729650 : b < 50729650 then
          if h_50729630 : b < 50729630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2663 b hb (by omega) (by omega)
          else
            if h_50729640 : b < 50729640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2664 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2665 b hb (by omega) (by omega)
        else
          if h_50729660 : b < 50729660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2666 b hb (by omega) (by omega)
          else
            if h_50729670 : b < 50729670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2667 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2668 b hb (by omega) (by omega)
      else
        if h_50729710 : b < 50729710 then
          if h_50729690 : b < 50729690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2669 b hb (by omega) (by omega)
          else
            if h_50729700 : b < 50729700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2670 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2671 b hb (by omega) (by omega)
        else
          if h_50729730 : b < 50729730 then
            if h_50729720 : b < 50729720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2672 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2673 b hb (by omega) (by omega)
          else
            if h_50729740 : b < 50729740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2674 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2675 b hb (by omega) (by omega)
  else
    if h_50729870 : b < 50729870 then
      if h_50729810 : b < 50729810 then
        if h_50729780 : b < 50729780 then
          if h_50729760 : b < 50729760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2676 b hb (by omega) (by omega)
          else
            if h_50729770 : b < 50729770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2677 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2678 b hb (by omega) (by omega)
        else
          if h_50729790 : b < 50729790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2679 b hb (by omega) (by omega)
          else
            if h_50729800 : b < 50729800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2680 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2681 b hb (by omega) (by omega)
      else
        if h_50729840 : b < 50729840 then
          if h_50729820 : b < 50729820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2682 b hb (by omega) (by omega)
          else
            if h_50729830 : b < 50729830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2683 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2684 b hb (by omega) (by omega)
        else
          if h_50729850 : b < 50729850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2685 b hb (by omega) (by omega)
          else
            if h_50729860 : b < 50729860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2686 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2687 b hb (by omega) (by omega)
    else
      if h_50729930 : b < 50729930 then
        if h_50729900 : b < 50729900 then
          if h_50729880 : b < 50729880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2688 b hb (by omega) (by omega)
          else
            if h_50729890 : b < 50729890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2689 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2690 b hb (by omega) (by omega)
        else
          if h_50729910 : b < 50729910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2691 b hb (by omega) (by omega)
          else
            if h_50729920 : b < 50729920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2692 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2693 b hb (by omega) (by omega)
      else
        if h_50729960 : b < 50729960 then
          if h_50729940 : b < 50729940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2694 b hb (by omega) (by omega)
          else
            if h_50729950 : b < 50729950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2695 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2696 b hb (by omega) (by omega)
        else
          if h_50729980 : b < 50729980 then
            if h_50729970 : b < 50729970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2697 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2698 b hb (by omega) (by omega)
          else
            if h_50729990 : b < 50729990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2699 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2700 b hb (by omega) (by omega)
