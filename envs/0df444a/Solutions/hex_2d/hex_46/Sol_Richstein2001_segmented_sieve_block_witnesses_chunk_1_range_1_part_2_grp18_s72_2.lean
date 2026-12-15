-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_s72
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:48:29.942125+00:00
-- url     : https://prove2.me/submissions/34519aa9-a770-45f3-b7ef-d9d45249e5d0

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_84.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3551
import Theorems.hex_99.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3552
import Theorems.hex_8a.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3553
import Theorems.hex_22.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3554
import Theorems.hex_c6.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3555
import Theorems.hex_0c.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3556
import Theorems.hex_81.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3557
import Theorems.hex_85.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3558
import Theorems.hex_cb.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3559
import Theorems.hex_2a.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3560
import Theorems.hex_4a.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3561
import Theorems.hex_8f.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3562
import Theorems.hex_65.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3563
import Theorems.hex_2b.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3564
import Theorems.hex_3c.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3565
import Theorems.hex_5e.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3566
import Theorems.hex_a4.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3567
import Theorems.hex_bb.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3568
import Theorems.hex_bb.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3569
import Theorems.hex_b8.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3570
import Theorems.hex_9b.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3571
import Theorems.hex_d0.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3572
import Theorems.hex_57.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3573
import Theorems.hex_47.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3574
import Theorems.hex_72.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3575
import Theorems.hex_4d.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3576
import Theorems.hex_b5.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3577
import Theorems.hex_af.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3578
import Theorems.hex_b3.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3579
import Theorems.hex_f7.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3580
import Theorems.hex_4f.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3581
import Theorems.hex_bd.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3582
import Theorems.hex_59.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3583
import Theorems.hex_9f.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3584
import Theorems.hex_24.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3585
import Theorems.hex_ed.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3586
import Theorems.hex_e0.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3587
import Theorems.hex_5a.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3588
import Theorems.hex_42.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3589
import Theorems.hex_7b.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3590
import Theorems.hex_41.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3591
import Theorems.hex_7f.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3592
import Theorems.hex_fa.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3593
import Theorems.hex_31.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3594
import Theorems.hex_ef.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3595
import Theorems.hex_46.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3596
import Theorems.hex_d2.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3597
import Theorems.hex_df.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3598
import Theorems.hex_42.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3599
import Theorems.hex_18.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51715500 <= b) (hhi : b < 51716000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51715750 : b < 51715750 then
    if h_51715620 : b < 51715620 then
      if h_51715560 : b < 51715560 then
        if h_51715530 : b < 51715530 then
          if h_51715510 : b < 51715510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3551 b hb (by omega) (by omega)
          else
            if h_51715520 : b < 51715520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3553 b hb (by omega) (by omega)
        else
          if h_51715540 : b < 51715540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3554 b hb (by omega) (by omega)
          else
            if h_51715550 : b < 51715550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3556 b hb (by omega) (by omega)
      else
        if h_51715590 : b < 51715590 then
          if h_51715570 : b < 51715570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3557 b hb (by omega) (by omega)
          else
            if h_51715580 : b < 51715580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3559 b hb (by omega) (by omega)
        else
          if h_51715600 : b < 51715600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3560 b hb (by omega) (by omega)
          else
            if h_51715610 : b < 51715610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3562 b hb (by omega) (by omega)
    else
      if h_51715680 : b < 51715680 then
        if h_51715650 : b < 51715650 then
          if h_51715630 : b < 51715630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3563 b hb (by omega) (by omega)
          else
            if h_51715640 : b < 51715640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3565 b hb (by omega) (by omega)
        else
          if h_51715660 : b < 51715660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3566 b hb (by omega) (by omega)
          else
            if h_51715670 : b < 51715670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3568 b hb (by omega) (by omega)
      else
        if h_51715710 : b < 51715710 then
          if h_51715690 : b < 51715690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3569 b hb (by omega) (by omega)
          else
            if h_51715700 : b < 51715700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3571 b hb (by omega) (by omega)
        else
          if h_51715730 : b < 51715730 then
            if h_51715720 : b < 51715720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3573 b hb (by omega) (by omega)
          else
            if h_51715740 : b < 51715740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3575 b hb (by omega) (by omega)
  else
    if h_51715870 : b < 51715870 then
      if h_51715810 : b < 51715810 then
        if h_51715780 : b < 51715780 then
          if h_51715760 : b < 51715760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3576 b hb (by omega) (by omega)
          else
            if h_51715770 : b < 51715770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3578 b hb (by omega) (by omega)
        else
          if h_51715790 : b < 51715790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3579 b hb (by omega) (by omega)
          else
            if h_51715800 : b < 51715800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3581 b hb (by omega) (by omega)
      else
        if h_51715840 : b < 51715840 then
          if h_51715820 : b < 51715820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3582 b hb (by omega) (by omega)
          else
            if h_51715830 : b < 51715830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3584 b hb (by omega) (by omega)
        else
          if h_51715850 : b < 51715850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3585 b hb (by omega) (by omega)
          else
            if h_51715860 : b < 51715860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3587 b hb (by omega) (by omega)
    else
      if h_51715930 : b < 51715930 then
        if h_51715900 : b < 51715900 then
          if h_51715880 : b < 51715880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3588 b hb (by omega) (by omega)
          else
            if h_51715890 : b < 51715890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3590 b hb (by omega) (by omega)
        else
          if h_51715910 : b < 51715910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3591 b hb (by omega) (by omega)
          else
            if h_51715920 : b < 51715920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3593 b hb (by omega) (by omega)
      else
        if h_51715960 : b < 51715960 then
          if h_51715940 : b < 51715940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3594 b hb (by omega) (by omega)
          else
            if h_51715950 : b < 51715950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3596 b hb (by omega) (by omega)
        else
          if h_51715980 : b < 51715980 then
            if h_51715970 : b < 51715970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3598 b hb (by omega) (by omega)
          else
            if h_51715990 : b < 51715990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3600 b hb (by omega) (by omega)
