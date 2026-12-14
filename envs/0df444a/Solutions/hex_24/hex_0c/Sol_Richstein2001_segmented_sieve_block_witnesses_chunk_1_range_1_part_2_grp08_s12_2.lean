-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:11:32.65737+00:00
-- url     : https://prove2.me/submissions/200e9340-d90a-4cc4-93af-be7a27f78dbc

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d6.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0551
import Theorems.hex_06.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0552
import Theorems.hex_a9.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0553
import Theorems.hex_6b.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0554
import Theorems.hex_ad.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0555
import Theorems.hex_f6.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0556
import Theorems.hex_34.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0557
import Theorems.hex_25.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0558
import Theorems.hex_fc.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0559
import Theorems.hex_ab.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0560
import Theorems.hex_23.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0561
import Theorems.hex_c1.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0562
import Theorems.hex_98.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0563
import Theorems.hex_a0.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0564
import Theorems.hex_fb.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0565
import Theorems.hex_d3.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0566
import Theorems.hex_9d.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0567
import Theorems.hex_9e.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0568
import Theorems.hex_af.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0569
import Theorems.hex_e7.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0570
import Theorems.hex_f7.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0571
import Theorems.hex_4c.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0572
import Theorems.hex_94.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0573
import Theorems.hex_76.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0574
import Theorems.hex_fc.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0575
import Theorems.hex_ed.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0576
import Theorems.hex_25.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0577
import Theorems.hex_7a.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0578
import Theorems.hex_af.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0579
import Theorems.hex_14.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0580
import Theorems.hex_cd.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0581
import Theorems.hex_a6.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0582
import Theorems.hex_5b.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0583
import Theorems.hex_67.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0584
import Theorems.hex_6b.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0585
import Theorems.hex_53.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0586
import Theorems.hex_6a.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0587
import Theorems.hex_68.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0588
import Theorems.hex_35.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0589
import Theorems.hex_3b.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0590
import Theorems.hex_90.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0591
import Theorems.hex_70.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0592
import Theorems.hex_6e.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0593
import Theorems.hex_9e.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0594
import Theorems.hex_e8.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0595
import Theorems.hex_b2.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0596
import Theorems.hex_b7.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0597
import Theorems.hex_1a.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0598
import Theorems.hex_2a.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0599
import Theorems.hex_3b.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51285500 <= b) (hhi : b < 51286000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51285750 : b < 51285750 then
    if h_51285620 : b < 51285620 then
      if h_51285560 : b < 51285560 then
        if h_51285530 : b < 51285530 then
          if h_51285510 : b < 51285510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0551 b hb (by omega) (by omega)
          else
            if h_51285520 : b < 51285520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0553 b hb (by omega) (by omega)
        else
          if h_51285540 : b < 51285540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0554 b hb (by omega) (by omega)
          else
            if h_51285550 : b < 51285550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0556 b hb (by omega) (by omega)
      else
        if h_51285590 : b < 51285590 then
          if h_51285570 : b < 51285570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0557 b hb (by omega) (by omega)
          else
            if h_51285580 : b < 51285580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0559 b hb (by omega) (by omega)
        else
          if h_51285600 : b < 51285600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0560 b hb (by omega) (by omega)
          else
            if h_51285610 : b < 51285610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0562 b hb (by omega) (by omega)
    else
      if h_51285680 : b < 51285680 then
        if h_51285650 : b < 51285650 then
          if h_51285630 : b < 51285630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0563 b hb (by omega) (by omega)
          else
            if h_51285640 : b < 51285640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0565 b hb (by omega) (by omega)
        else
          if h_51285660 : b < 51285660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0566 b hb (by omega) (by omega)
          else
            if h_51285670 : b < 51285670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0568 b hb (by omega) (by omega)
      else
        if h_51285710 : b < 51285710 then
          if h_51285690 : b < 51285690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0569 b hb (by omega) (by omega)
          else
            if h_51285700 : b < 51285700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0571 b hb (by omega) (by omega)
        else
          if h_51285730 : b < 51285730 then
            if h_51285720 : b < 51285720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0573 b hb (by omega) (by omega)
          else
            if h_51285740 : b < 51285740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0575 b hb (by omega) (by omega)
  else
    if h_51285870 : b < 51285870 then
      if h_51285810 : b < 51285810 then
        if h_51285780 : b < 51285780 then
          if h_51285760 : b < 51285760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0576 b hb (by omega) (by omega)
          else
            if h_51285770 : b < 51285770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0578 b hb (by omega) (by omega)
        else
          if h_51285790 : b < 51285790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0579 b hb (by omega) (by omega)
          else
            if h_51285800 : b < 51285800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0581 b hb (by omega) (by omega)
      else
        if h_51285840 : b < 51285840 then
          if h_51285820 : b < 51285820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0582 b hb (by omega) (by omega)
          else
            if h_51285830 : b < 51285830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0584 b hb (by omega) (by omega)
        else
          if h_51285850 : b < 51285850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0585 b hb (by omega) (by omega)
          else
            if h_51285860 : b < 51285860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0587 b hb (by omega) (by omega)
    else
      if h_51285930 : b < 51285930 then
        if h_51285900 : b < 51285900 then
          if h_51285880 : b < 51285880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0588 b hb (by omega) (by omega)
          else
            if h_51285890 : b < 51285890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0590 b hb (by omega) (by omega)
        else
          if h_51285910 : b < 51285910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0591 b hb (by omega) (by omega)
          else
            if h_51285920 : b < 51285920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0593 b hb (by omega) (by omega)
      else
        if h_51285960 : b < 51285960 then
          if h_51285940 : b < 51285940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0594 b hb (by omega) (by omega)
          else
            if h_51285950 : b < 51285950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0596 b hb (by omega) (by omega)
        else
          if h_51285980 : b < 51285980 then
            if h_51285970 : b < 51285970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0598 b hb (by omega) (by omega)
          else
            if h_51285990 : b < 51285990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0600 b hb (by omega) (by omega)
