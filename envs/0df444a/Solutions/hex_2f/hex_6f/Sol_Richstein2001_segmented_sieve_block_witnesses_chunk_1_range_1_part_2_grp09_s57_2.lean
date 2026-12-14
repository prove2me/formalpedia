-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s57
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:14:23.613787+00:00
-- url     : https://prove2.me/submissions/0883f6f3-62b6-4a59-9937-3dc14553f95e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d8.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2801
import Theorems.hex_63.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2802
import Theorems.hex_a1.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2803
import Theorems.hex_27.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2804
import Theorems.hex_c0.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2805
import Theorems.hex_06.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2806
import Theorems.hex_75.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2807
import Theorems.hex_de.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2808
import Theorems.hex_ca.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2809
import Theorems.hex_a8.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2810
import Theorems.hex_84.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2811
import Theorems.hex_52.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2812
import Theorems.hex_b7.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2813
import Theorems.hex_4f.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2814
import Theorems.hex_90.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2815
import Theorems.hex_ef.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2816
import Theorems.hex_75.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2817
import Theorems.hex_5e.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2818
import Theorems.hex_44.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2819
import Theorems.hex_a3.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2820
import Theorems.hex_a5.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2821
import Theorems.hex_83.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2822
import Theorems.hex_e3.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2823
import Theorems.hex_71.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2824
import Theorems.hex_eb.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2825
import Theorems.hex_4f.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2826
import Theorems.hex_ba.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2827
import Theorems.hex_b4.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2828
import Theorems.hex_29.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2829
import Theorems.hex_38.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2830
import Theorems.hex_72.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2831
import Theorems.hex_c2.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2832
import Theorems.hex_81.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2833
import Theorems.hex_17.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2834
import Theorems.hex_8f.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2835
import Theorems.hex_5c.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2836
import Theorems.hex_5a.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2837
import Theorems.hex_45.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2838
import Theorems.hex_cb.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2839
import Theorems.hex_89.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2840
import Theorems.hex_2f.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2841
import Theorems.hex_c2.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2842
import Theorems.hex_8f.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2843
import Theorems.hex_31.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2844
import Theorems.hex_c9.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2845
import Theorems.hex_22.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2846
import Theorems.hex_d2.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2847
import Theorems.hex_53.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2848
import Theorems.hex_56.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2849
import Theorems.hex_6d.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51348000 <= b) (hhi : b < 51348500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51348250 : b < 51348250 then
    if h_51348120 : b < 51348120 then
      if h_51348060 : b < 51348060 then
        if h_51348030 : b < 51348030 then
          if h_51348010 : b < 51348010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2801 b hb (by omega) (by omega)
          else
            if h_51348020 : b < 51348020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2803 b hb (by omega) (by omega)
        else
          if h_51348040 : b < 51348040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2804 b hb (by omega) (by omega)
          else
            if h_51348050 : b < 51348050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2806 b hb (by omega) (by omega)
      else
        if h_51348090 : b < 51348090 then
          if h_51348070 : b < 51348070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2807 b hb (by omega) (by omega)
          else
            if h_51348080 : b < 51348080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2809 b hb (by omega) (by omega)
        else
          if h_51348100 : b < 51348100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2810 b hb (by omega) (by omega)
          else
            if h_51348110 : b < 51348110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2812 b hb (by omega) (by omega)
    else
      if h_51348180 : b < 51348180 then
        if h_51348150 : b < 51348150 then
          if h_51348130 : b < 51348130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2813 b hb (by omega) (by omega)
          else
            if h_51348140 : b < 51348140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2815 b hb (by omega) (by omega)
        else
          if h_51348160 : b < 51348160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2816 b hb (by omega) (by omega)
          else
            if h_51348170 : b < 51348170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2818 b hb (by omega) (by omega)
      else
        if h_51348210 : b < 51348210 then
          if h_51348190 : b < 51348190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2819 b hb (by omega) (by omega)
          else
            if h_51348200 : b < 51348200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2821 b hb (by omega) (by omega)
        else
          if h_51348230 : b < 51348230 then
            if h_51348220 : b < 51348220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2823 b hb (by omega) (by omega)
          else
            if h_51348240 : b < 51348240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2825 b hb (by omega) (by omega)
  else
    if h_51348370 : b < 51348370 then
      if h_51348310 : b < 51348310 then
        if h_51348280 : b < 51348280 then
          if h_51348260 : b < 51348260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2826 b hb (by omega) (by omega)
          else
            if h_51348270 : b < 51348270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2828 b hb (by omega) (by omega)
        else
          if h_51348290 : b < 51348290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2829 b hb (by omega) (by omega)
          else
            if h_51348300 : b < 51348300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2831 b hb (by omega) (by omega)
      else
        if h_51348340 : b < 51348340 then
          if h_51348320 : b < 51348320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2832 b hb (by omega) (by omega)
          else
            if h_51348330 : b < 51348330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2834 b hb (by omega) (by omega)
        else
          if h_51348350 : b < 51348350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2835 b hb (by omega) (by omega)
          else
            if h_51348360 : b < 51348360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2837 b hb (by omega) (by omega)
    else
      if h_51348430 : b < 51348430 then
        if h_51348400 : b < 51348400 then
          if h_51348380 : b < 51348380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2838 b hb (by omega) (by omega)
          else
            if h_51348390 : b < 51348390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2840 b hb (by omega) (by omega)
        else
          if h_51348410 : b < 51348410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2841 b hb (by omega) (by omega)
          else
            if h_51348420 : b < 51348420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2843 b hb (by omega) (by omega)
      else
        if h_51348460 : b < 51348460 then
          if h_51348440 : b < 51348440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2844 b hb (by omega) (by omega)
          else
            if h_51348450 : b < 51348450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2846 b hb (by omega) (by omega)
        else
          if h_51348480 : b < 51348480 then
            if h_51348470 : b < 51348470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2848 b hb (by omega) (by omega)
          else
            if h_51348490 : b < 51348490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2850 b hb (by omega) (by omega)
