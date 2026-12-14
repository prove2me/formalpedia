-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:14:24.393856+00:00
-- url     : https://prove2.me/submissions/07f4f4fa-e5db-42c8-abed-1ff279b4bcdd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a3.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2551
import Theorems.hex_95.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2552
import Theorems.hex_19.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2553
import Theorems.hex_1e.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2554
import Theorems.hex_53.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2555
import Theorems.hex_3d.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2556
import Theorems.hex_49.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2557
import Theorems.hex_9b.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2558
import Theorems.hex_44.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2559
import Theorems.hex_01.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2560
import Theorems.hex_6d.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2561
import Theorems.hex_76.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2562
import Theorems.hex_8e.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2563
import Theorems.hex_3a.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2564
import Theorems.hex_d9.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2565
import Theorems.hex_b4.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2566
import Theorems.hex_21.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2567
import Theorems.hex_fc.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2568
import Theorems.hex_be.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2569
import Theorems.hex_84.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2570
import Theorems.hex_d1.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2571
import Theorems.hex_b7.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2572
import Theorems.hex_8a.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2573
import Theorems.hex_ba.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2574
import Theorems.hex_7f.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2575
import Theorems.hex_fc.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2576
import Theorems.hex_c0.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2577
import Theorems.hex_e5.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2578
import Theorems.hex_f4.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2579
import Theorems.hex_ae.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2580
import Theorems.hex_ec.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2581
import Theorems.hex_df.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2582
import Theorems.hex_ba.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2583
import Theorems.hex_13.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2584
import Theorems.hex_c6.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2585
import Theorems.hex_ff.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2586
import Theorems.hex_52.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2587
import Theorems.hex_d4.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2588
import Theorems.hex_34.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2589
import Theorems.hex_ca.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2590
import Theorems.hex_81.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2591
import Theorems.hex_25.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2592
import Theorems.hex_10.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2593
import Theorems.hex_c6.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2594
import Theorems.hex_6f.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2595
import Theorems.hex_50.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2596
import Theorems.hex_df.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2597
import Theorems.hex_6b.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2598
import Theorems.hex_82.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2599
import Theorems.hex_16.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51345500 <= b) (hhi : b < 51346000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51345750 : b < 51345750 then
    if h_51345620 : b < 51345620 then
      if h_51345560 : b < 51345560 then
        if h_51345530 : b < 51345530 then
          if h_51345510 : b < 51345510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2551 b hb (by omega) (by omega)
          else
            if h_51345520 : b < 51345520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2553 b hb (by omega) (by omega)
        else
          if h_51345540 : b < 51345540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2554 b hb (by omega) (by omega)
          else
            if h_51345550 : b < 51345550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2556 b hb (by omega) (by omega)
      else
        if h_51345590 : b < 51345590 then
          if h_51345570 : b < 51345570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2557 b hb (by omega) (by omega)
          else
            if h_51345580 : b < 51345580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2559 b hb (by omega) (by omega)
        else
          if h_51345600 : b < 51345600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2560 b hb (by omega) (by omega)
          else
            if h_51345610 : b < 51345610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2562 b hb (by omega) (by omega)
    else
      if h_51345680 : b < 51345680 then
        if h_51345650 : b < 51345650 then
          if h_51345630 : b < 51345630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2563 b hb (by omega) (by omega)
          else
            if h_51345640 : b < 51345640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2565 b hb (by omega) (by omega)
        else
          if h_51345660 : b < 51345660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2566 b hb (by omega) (by omega)
          else
            if h_51345670 : b < 51345670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2568 b hb (by omega) (by omega)
      else
        if h_51345710 : b < 51345710 then
          if h_51345690 : b < 51345690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2569 b hb (by omega) (by omega)
          else
            if h_51345700 : b < 51345700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2571 b hb (by omega) (by omega)
        else
          if h_51345730 : b < 51345730 then
            if h_51345720 : b < 51345720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2573 b hb (by omega) (by omega)
          else
            if h_51345740 : b < 51345740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2575 b hb (by omega) (by omega)
  else
    if h_51345870 : b < 51345870 then
      if h_51345810 : b < 51345810 then
        if h_51345780 : b < 51345780 then
          if h_51345760 : b < 51345760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2576 b hb (by omega) (by omega)
          else
            if h_51345770 : b < 51345770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2578 b hb (by omega) (by omega)
        else
          if h_51345790 : b < 51345790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2579 b hb (by omega) (by omega)
          else
            if h_51345800 : b < 51345800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2581 b hb (by omega) (by omega)
      else
        if h_51345840 : b < 51345840 then
          if h_51345820 : b < 51345820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2582 b hb (by omega) (by omega)
          else
            if h_51345830 : b < 51345830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2584 b hb (by omega) (by omega)
        else
          if h_51345850 : b < 51345850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2585 b hb (by omega) (by omega)
          else
            if h_51345860 : b < 51345860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2587 b hb (by omega) (by omega)
    else
      if h_51345930 : b < 51345930 then
        if h_51345900 : b < 51345900 then
          if h_51345880 : b < 51345880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2588 b hb (by omega) (by omega)
          else
            if h_51345890 : b < 51345890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2590 b hb (by omega) (by omega)
        else
          if h_51345910 : b < 51345910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2591 b hb (by omega) (by omega)
          else
            if h_51345920 : b < 51345920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2593 b hb (by omega) (by omega)
      else
        if h_51345960 : b < 51345960 then
          if h_51345940 : b < 51345940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2594 b hb (by omega) (by omega)
          else
            if h_51345950 : b < 51345950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2596 b hb (by omega) (by omega)
        else
          if h_51345980 : b < 51345980 then
            if h_51345970 : b < 51345970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2598 b hb (by omega) (by omega)
          else
            if h_51345990 : b < 51345990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2600 b hb (by omega) (by omega)
