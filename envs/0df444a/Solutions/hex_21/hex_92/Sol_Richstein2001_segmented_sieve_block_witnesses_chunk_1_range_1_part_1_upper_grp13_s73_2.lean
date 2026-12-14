-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_s73
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:27:41.612715+00:00
-- url     : https://prove2.me/submissions/e24f061e-10e7-4771-a2f9-69895d71f4cd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f7.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3601
import Theorems.hex_a8.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3602
import Theorems.hex_4f.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3603
import Theorems.hex_a5.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3604
import Theorems.hex_37.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3605
import Theorems.hex_65.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3606
import Theorems.hex_d0.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3607
import Theorems.hex_fc.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3608
import Theorems.hex_09.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3609
import Theorems.hex_76.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3610
import Theorems.hex_3f.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3611
import Theorems.hex_18.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3612
import Theorems.hex_c7.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3613
import Theorems.hex_f8.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3614
import Theorems.hex_d2.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3615
import Theorems.hex_91.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3616
import Theorems.hex_46.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3617
import Theorems.hex_6b.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3618
import Theorems.hex_12.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3619
import Theorems.hex_a5.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3620
import Theorems.hex_0b.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3621
import Theorems.hex_d5.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3622
import Theorems.hex_bd.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3623
import Theorems.hex_93.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3624
import Theorems.hex_d0.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3625
import Theorems.hex_12.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3626
import Theorems.hex_f1.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3627
import Theorems.hex_6b.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3628
import Theorems.hex_3b.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3629
import Theorems.hex_e5.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3630
import Theorems.hex_ac.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3631
import Theorems.hex_80.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3632
import Theorems.hex_f6.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3633
import Theorems.hex_d4.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3634
import Theorems.hex_cb.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3635
import Theorems.hex_d5.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3636
import Theorems.hex_7c.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3637
import Theorems.hex_c3.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3638
import Theorems.hex_c5.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3639
import Theorems.hex_6d.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3640
import Theorems.hex_09.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3641
import Theorems.hex_3d.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3642
import Theorems.hex_9a.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3643
import Theorems.hex_fa.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3644
import Theorems.hex_4f.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3645
import Theorems.hex_b6.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3646
import Theorems.hex_cb.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3647
import Theorems.hex_f0.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3648
import Theorems.hex_fc.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3649
import Theorems.hex_ad.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3650

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50640000 <= b) (hhi : b < 50640500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50640250 : b < 50640250 then
    if h_50640120 : b < 50640120 then
      if h_50640060 : b < 50640060 then
        if h_50640030 : b < 50640030 then
          if h_50640010 : b < 50640010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3601 b hb (by omega) (by omega)
          else
            if h_50640020 : b < 50640020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3602 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3603 b hb (by omega) (by omega)
        else
          if h_50640040 : b < 50640040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3604 b hb (by omega) (by omega)
          else
            if h_50640050 : b < 50640050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3605 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3606 b hb (by omega) (by omega)
      else
        if h_50640090 : b < 50640090 then
          if h_50640070 : b < 50640070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3607 b hb (by omega) (by omega)
          else
            if h_50640080 : b < 50640080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3608 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3609 b hb (by omega) (by omega)
        else
          if h_50640100 : b < 50640100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3610 b hb (by omega) (by omega)
          else
            if h_50640110 : b < 50640110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3611 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3612 b hb (by omega) (by omega)
    else
      if h_50640180 : b < 50640180 then
        if h_50640150 : b < 50640150 then
          if h_50640130 : b < 50640130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3613 b hb (by omega) (by omega)
          else
            if h_50640140 : b < 50640140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3614 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3615 b hb (by omega) (by omega)
        else
          if h_50640160 : b < 50640160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3616 b hb (by omega) (by omega)
          else
            if h_50640170 : b < 50640170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3617 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3618 b hb (by omega) (by omega)
      else
        if h_50640210 : b < 50640210 then
          if h_50640190 : b < 50640190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3619 b hb (by omega) (by omega)
          else
            if h_50640200 : b < 50640200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3620 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3621 b hb (by omega) (by omega)
        else
          if h_50640230 : b < 50640230 then
            if h_50640220 : b < 50640220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3622 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3623 b hb (by omega) (by omega)
          else
            if h_50640240 : b < 50640240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3624 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3625 b hb (by omega) (by omega)
  else
    if h_50640370 : b < 50640370 then
      if h_50640310 : b < 50640310 then
        if h_50640280 : b < 50640280 then
          if h_50640260 : b < 50640260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3626 b hb (by omega) (by omega)
          else
            if h_50640270 : b < 50640270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3627 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3628 b hb (by omega) (by omega)
        else
          if h_50640290 : b < 50640290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3629 b hb (by omega) (by omega)
          else
            if h_50640300 : b < 50640300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3630 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3631 b hb (by omega) (by omega)
      else
        if h_50640340 : b < 50640340 then
          if h_50640320 : b < 50640320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3632 b hb (by omega) (by omega)
          else
            if h_50640330 : b < 50640330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3633 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3634 b hb (by omega) (by omega)
        else
          if h_50640350 : b < 50640350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3635 b hb (by omega) (by omega)
          else
            if h_50640360 : b < 50640360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3636 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3637 b hb (by omega) (by omega)
    else
      if h_50640430 : b < 50640430 then
        if h_50640400 : b < 50640400 then
          if h_50640380 : b < 50640380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3638 b hb (by omega) (by omega)
          else
            if h_50640390 : b < 50640390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3639 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3640 b hb (by omega) (by omega)
        else
          if h_50640410 : b < 50640410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3641 b hb (by omega) (by omega)
          else
            if h_50640420 : b < 50640420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3642 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3643 b hb (by omega) (by omega)
      else
        if h_50640460 : b < 50640460 then
          if h_50640440 : b < 50640440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3644 b hb (by omega) (by omega)
          else
            if h_50640450 : b < 50640450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3645 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3646 b hb (by omega) (by omega)
        else
          if h_50640480 : b < 50640480 then
            if h_50640470 : b < 50640470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3647 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3648 b hb (by omega) (by omega)
          else
            if h_50640490 : b < 50640490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3649 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3650 b hb (by omega) (by omega)
