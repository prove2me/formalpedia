-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_s76
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:17:28.332481+00:00
-- url     : https://prove2.me/submissions/5f705b1e-a008-4ef8-a33c-f203e7c15203

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d9.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3751
import Theorems.hex_5f.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3752
import Theorems.hex_63.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3753
import Theorems.hex_ff.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3754
import Theorems.hex_84.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3755
import Theorems.hex_48.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3756
import Theorems.hex_33.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3757
import Theorems.hex_73.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3758
import Theorems.hex_6d.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3759
import Theorems.hex_7a.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3760
import Theorems.hex_1c.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3761
import Theorems.hex_ab.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3762
import Theorems.hex_02.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3763
import Theorems.hex_97.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3764
import Theorems.hex_ed.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3765
import Theorems.hex_c1.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3766
import Theorems.hex_c0.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3767
import Theorems.hex_e7.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3768
import Theorems.hex_c4.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3769
import Theorems.hex_1f.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3770
import Theorems.hex_cf.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3771
import Theorems.hex_b0.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3772
import Theorems.hex_22.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3773
import Theorems.hex_fc.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3774
import Theorems.hex_78.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3775
import Theorems.hex_bf.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3776
import Theorems.hex_ee.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3777
import Theorems.hex_6b.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3778
import Theorems.hex_57.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3779
import Theorems.hex_73.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3780
import Theorems.hex_84.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3781
import Theorems.hex_ae.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3782
import Theorems.hex_58.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3783
import Theorems.hex_e2.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3784
import Theorems.hex_d6.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3785
import Theorems.hex_88.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3786
import Theorems.hex_f6.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3787
import Theorems.hex_f4.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3788
import Theorems.hex_85.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3789
import Theorems.hex_4d.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3790
import Theorems.hex_57.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3791
import Theorems.hex_ca.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3792
import Theorems.hex_01.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3793
import Theorems.hex_22.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3794
import Theorems.hex_5e.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3795
import Theorems.hex_37.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3796
import Theorems.hex_bd.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3797
import Theorems.hex_b0.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3798
import Theorems.hex_c9.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3799
import Theorems.hex_db.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51397500 <= b) (hhi : b < 51398000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51397750 : b < 51397750 then
    if h_51397620 : b < 51397620 then
      if h_51397560 : b < 51397560 then
        if h_51397530 : b < 51397530 then
          if h_51397510 : b < 51397510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3751 b hb (by omega) (by omega)
          else
            if h_51397520 : b < 51397520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3753 b hb (by omega) (by omega)
        else
          if h_51397540 : b < 51397540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3754 b hb (by omega) (by omega)
          else
            if h_51397550 : b < 51397550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3756 b hb (by omega) (by omega)
      else
        if h_51397590 : b < 51397590 then
          if h_51397570 : b < 51397570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3757 b hb (by omega) (by omega)
          else
            if h_51397580 : b < 51397580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3759 b hb (by omega) (by omega)
        else
          if h_51397600 : b < 51397600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3760 b hb (by omega) (by omega)
          else
            if h_51397610 : b < 51397610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3762 b hb (by omega) (by omega)
    else
      if h_51397680 : b < 51397680 then
        if h_51397650 : b < 51397650 then
          if h_51397630 : b < 51397630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3763 b hb (by omega) (by omega)
          else
            if h_51397640 : b < 51397640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3765 b hb (by omega) (by omega)
        else
          if h_51397660 : b < 51397660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3766 b hb (by omega) (by omega)
          else
            if h_51397670 : b < 51397670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3768 b hb (by omega) (by omega)
      else
        if h_51397710 : b < 51397710 then
          if h_51397690 : b < 51397690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3769 b hb (by omega) (by omega)
          else
            if h_51397700 : b < 51397700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3771 b hb (by omega) (by omega)
        else
          if h_51397730 : b < 51397730 then
            if h_51397720 : b < 51397720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3773 b hb (by omega) (by omega)
          else
            if h_51397740 : b < 51397740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3775 b hb (by omega) (by omega)
  else
    if h_51397870 : b < 51397870 then
      if h_51397810 : b < 51397810 then
        if h_51397780 : b < 51397780 then
          if h_51397760 : b < 51397760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3776 b hb (by omega) (by omega)
          else
            if h_51397770 : b < 51397770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3778 b hb (by omega) (by omega)
        else
          if h_51397790 : b < 51397790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3779 b hb (by omega) (by omega)
          else
            if h_51397800 : b < 51397800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3781 b hb (by omega) (by omega)
      else
        if h_51397840 : b < 51397840 then
          if h_51397820 : b < 51397820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3782 b hb (by omega) (by omega)
          else
            if h_51397830 : b < 51397830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3784 b hb (by omega) (by omega)
        else
          if h_51397850 : b < 51397850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3785 b hb (by omega) (by omega)
          else
            if h_51397860 : b < 51397860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3787 b hb (by omega) (by omega)
    else
      if h_51397930 : b < 51397930 then
        if h_51397900 : b < 51397900 then
          if h_51397880 : b < 51397880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3788 b hb (by omega) (by omega)
          else
            if h_51397890 : b < 51397890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3790 b hb (by omega) (by omega)
        else
          if h_51397910 : b < 51397910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3791 b hb (by omega) (by omega)
          else
            if h_51397920 : b < 51397920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3793 b hb (by omega) (by omega)
      else
        if h_51397960 : b < 51397960 then
          if h_51397940 : b < 51397940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3794 b hb (by omega) (by omega)
          else
            if h_51397950 : b < 51397950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3796 b hb (by omega) (by omega)
        else
          if h_51397980 : b < 51397980 then
            if h_51397970 : b < 51397970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3798 b hb (by omega) (by omega)
          else
            if h_51397990 : b < 51397990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3800 b hb (by omega) (by omega)
