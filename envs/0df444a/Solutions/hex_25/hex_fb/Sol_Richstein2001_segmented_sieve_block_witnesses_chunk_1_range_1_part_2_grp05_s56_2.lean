-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s56
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:01:21.612261+00:00
-- url     : https://prove2.me/submissions/e983a7a6-a10c-4d80-9cc8-76e433b0e185

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_8a.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2751
import Theorems.hex_97.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2752
import Theorems.hex_38.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2753
import Theorems.hex_4b.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2754
import Theorems.hex_bd.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2755
import Theorems.hex_c8.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2756
import Theorems.hex_c3.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2757
import Theorems.hex_2b.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2758
import Theorems.hex_d5.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2759
import Theorems.hex_4c.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2760
import Theorems.hex_57.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2761
import Theorems.hex_d2.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2762
import Theorems.hex_35.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2763
import Theorems.hex_1d.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2764
import Theorems.hex_f1.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2765
import Theorems.hex_b4.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2766
import Theorems.hex_34.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2767
import Theorems.hex_e5.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2768
import Theorems.hex_f2.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2769
import Theorems.hex_04.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2770
import Theorems.hex_03.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2771
import Theorems.hex_4d.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2772
import Theorems.hex_ca.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2773
import Theorems.hex_60.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2774
import Theorems.hex_c2.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2775
import Theorems.hex_b6.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2776
import Theorems.hex_92.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2777
import Theorems.hex_e1.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2778
import Theorems.hex_6c.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2779
import Theorems.hex_5e.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2780
import Theorems.hex_96.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2781
import Theorems.hex_e6.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2782
import Theorems.hex_ec.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2783
import Theorems.hex_b7.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2784
import Theorems.hex_e7.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2785
import Theorems.hex_a9.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2786
import Theorems.hex_a3.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2787
import Theorems.hex_06.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2788
import Theorems.hex_fd.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2789
import Theorems.hex_4b.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2790
import Theorems.hex_40.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2791
import Theorems.hex_22.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2792
import Theorems.hex_82.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2793
import Theorems.hex_46.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2794
import Theorems.hex_2b.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2795
import Theorems.hex_1e.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2796
import Theorems.hex_2f.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2797
import Theorems.hex_32.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2798
import Theorems.hex_9c.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2799
import Theorems.hex_93.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51187500 <= b) (hhi : b < 51188000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51187750 : b < 51187750 then
    if h_51187620 : b < 51187620 then
      if h_51187560 : b < 51187560 then
        if h_51187530 : b < 51187530 then
          if h_51187510 : b < 51187510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2751 b hb (by omega) (by omega)
          else
            if h_51187520 : b < 51187520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2753 b hb (by omega) (by omega)
        else
          if h_51187540 : b < 51187540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2754 b hb (by omega) (by omega)
          else
            if h_51187550 : b < 51187550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2756 b hb (by omega) (by omega)
      else
        if h_51187590 : b < 51187590 then
          if h_51187570 : b < 51187570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2757 b hb (by omega) (by omega)
          else
            if h_51187580 : b < 51187580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2759 b hb (by omega) (by omega)
        else
          if h_51187600 : b < 51187600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2760 b hb (by omega) (by omega)
          else
            if h_51187610 : b < 51187610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2762 b hb (by omega) (by omega)
    else
      if h_51187680 : b < 51187680 then
        if h_51187650 : b < 51187650 then
          if h_51187630 : b < 51187630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2763 b hb (by omega) (by omega)
          else
            if h_51187640 : b < 51187640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2765 b hb (by omega) (by omega)
        else
          if h_51187660 : b < 51187660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2766 b hb (by omega) (by omega)
          else
            if h_51187670 : b < 51187670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2768 b hb (by omega) (by omega)
      else
        if h_51187710 : b < 51187710 then
          if h_51187690 : b < 51187690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2769 b hb (by omega) (by omega)
          else
            if h_51187700 : b < 51187700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2771 b hb (by omega) (by omega)
        else
          if h_51187730 : b < 51187730 then
            if h_51187720 : b < 51187720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2773 b hb (by omega) (by omega)
          else
            if h_51187740 : b < 51187740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2775 b hb (by omega) (by omega)
  else
    if h_51187870 : b < 51187870 then
      if h_51187810 : b < 51187810 then
        if h_51187780 : b < 51187780 then
          if h_51187760 : b < 51187760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2776 b hb (by omega) (by omega)
          else
            if h_51187770 : b < 51187770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2778 b hb (by omega) (by omega)
        else
          if h_51187790 : b < 51187790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2779 b hb (by omega) (by omega)
          else
            if h_51187800 : b < 51187800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2781 b hb (by omega) (by omega)
      else
        if h_51187840 : b < 51187840 then
          if h_51187820 : b < 51187820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2782 b hb (by omega) (by omega)
          else
            if h_51187830 : b < 51187830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2784 b hb (by omega) (by omega)
        else
          if h_51187850 : b < 51187850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2785 b hb (by omega) (by omega)
          else
            if h_51187860 : b < 51187860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2787 b hb (by omega) (by omega)
    else
      if h_51187930 : b < 51187930 then
        if h_51187900 : b < 51187900 then
          if h_51187880 : b < 51187880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2788 b hb (by omega) (by omega)
          else
            if h_51187890 : b < 51187890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2790 b hb (by omega) (by omega)
        else
          if h_51187910 : b < 51187910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2791 b hb (by omega) (by omega)
          else
            if h_51187920 : b < 51187920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2793 b hb (by omega) (by omega)
      else
        if h_51187960 : b < 51187960 then
          if h_51187940 : b < 51187940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2794 b hb (by omega) (by omega)
          else
            if h_51187950 : b < 51187950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2796 b hb (by omega) (by omega)
        else
          if h_51187980 : b < 51187980 then
            if h_51187970 : b < 51187970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2798 b hb (by omega) (by omega)
          else
            if h_51187990 : b < 51187990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k2800 b hb (by omega) (by omega)
