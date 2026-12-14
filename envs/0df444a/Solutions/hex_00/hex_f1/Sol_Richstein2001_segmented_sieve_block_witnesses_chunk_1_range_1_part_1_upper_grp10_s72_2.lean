-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_s72
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:19:01.365584+00:00
-- url     : https://prove2.me/submissions/b6615823-bba9-447d-b3ac-322831c16639

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_aa.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3551
import Theorems.hex_10.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3552
import Theorems.hex_f9.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3553
import Theorems.hex_44.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3554
import Theorems.hex_ed.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3555
import Theorems.hex_f4.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3556
import Theorems.hex_0d.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3557
import Theorems.hex_9b.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3558
import Theorems.hex_c5.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3559
import Theorems.hex_3e.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3560
import Theorems.hex_d1.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3561
import Theorems.hex_a7.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3562
import Theorems.hex_8b.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3563
import Theorems.hex_d9.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3564
import Theorems.hex_e7.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3565
import Theorems.hex_d5.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3566
import Theorems.hex_f8.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3567
import Theorems.hex_e7.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3568
import Theorems.hex_f3.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3569
import Theorems.hex_a4.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3570
import Theorems.hex_97.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3571
import Theorems.hex_e5.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3572
import Theorems.hex_df.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3573
import Theorems.hex_19.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3574
import Theorems.hex_4a.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3575
import Theorems.hex_44.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3576
import Theorems.hex_a4.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3577
import Theorems.hex_1d.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3578
import Theorems.hex_73.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3579
import Theorems.hex_0b.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3580
import Theorems.hex_f6.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3581
import Theorems.hex_9f.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3582
import Theorems.hex_79.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3583
import Theorems.hex_92.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3584
import Theorems.hex_4c.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3585
import Theorems.hex_dc.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3586
import Theorems.hex_c6.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3587
import Theorems.hex_45.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3588
import Theorems.hex_2c.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3589
import Theorems.hex_14.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3590
import Theorems.hex_b9.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3591
import Theorems.hex_e7.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3592
import Theorems.hex_65.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3593
import Theorems.hex_97.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3594
import Theorems.hex_ab.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3595
import Theorems.hex_24.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3596
import Theorems.hex_7d.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3597
import Theorems.hex_a1.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3598
import Theorems.hex_5c.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3599
import Theorems.hex_fa.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50491000 <= b) (hhi : b < 50491500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50491250 : b < 50491250 then
    if h_50491120 : b < 50491120 then
      if h_50491060 : b < 50491060 then
        if h_50491030 : b < 50491030 then
          if h_50491010 : b < 50491010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3551 b hb (by omega) (by omega)
          else
            if h_50491020 : b < 50491020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3553 b hb (by omega) (by omega)
        else
          if h_50491040 : b < 50491040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3554 b hb (by omega) (by omega)
          else
            if h_50491050 : b < 50491050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3556 b hb (by omega) (by omega)
      else
        if h_50491090 : b < 50491090 then
          if h_50491070 : b < 50491070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3557 b hb (by omega) (by omega)
          else
            if h_50491080 : b < 50491080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3559 b hb (by omega) (by omega)
        else
          if h_50491100 : b < 50491100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3560 b hb (by omega) (by omega)
          else
            if h_50491110 : b < 50491110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3562 b hb (by omega) (by omega)
    else
      if h_50491180 : b < 50491180 then
        if h_50491150 : b < 50491150 then
          if h_50491130 : b < 50491130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3563 b hb (by omega) (by omega)
          else
            if h_50491140 : b < 50491140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3565 b hb (by omega) (by omega)
        else
          if h_50491160 : b < 50491160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3566 b hb (by omega) (by omega)
          else
            if h_50491170 : b < 50491170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3568 b hb (by omega) (by omega)
      else
        if h_50491210 : b < 50491210 then
          if h_50491190 : b < 50491190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3569 b hb (by omega) (by omega)
          else
            if h_50491200 : b < 50491200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3571 b hb (by omega) (by omega)
        else
          if h_50491230 : b < 50491230 then
            if h_50491220 : b < 50491220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3573 b hb (by omega) (by omega)
          else
            if h_50491240 : b < 50491240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3575 b hb (by omega) (by omega)
  else
    if h_50491370 : b < 50491370 then
      if h_50491310 : b < 50491310 then
        if h_50491280 : b < 50491280 then
          if h_50491260 : b < 50491260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3576 b hb (by omega) (by omega)
          else
            if h_50491270 : b < 50491270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3578 b hb (by omega) (by omega)
        else
          if h_50491290 : b < 50491290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3579 b hb (by omega) (by omega)
          else
            if h_50491300 : b < 50491300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3581 b hb (by omega) (by omega)
      else
        if h_50491340 : b < 50491340 then
          if h_50491320 : b < 50491320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3582 b hb (by omega) (by omega)
          else
            if h_50491330 : b < 50491330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3584 b hb (by omega) (by omega)
        else
          if h_50491350 : b < 50491350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3585 b hb (by omega) (by omega)
          else
            if h_50491360 : b < 50491360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3587 b hb (by omega) (by omega)
    else
      if h_50491430 : b < 50491430 then
        if h_50491400 : b < 50491400 then
          if h_50491380 : b < 50491380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3588 b hb (by omega) (by omega)
          else
            if h_50491390 : b < 50491390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3590 b hb (by omega) (by omega)
        else
          if h_50491410 : b < 50491410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3591 b hb (by omega) (by omega)
          else
            if h_50491420 : b < 50491420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3593 b hb (by omega) (by omega)
      else
        if h_50491460 : b < 50491460 then
          if h_50491440 : b < 50491440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3594 b hb (by omega) (by omega)
          else
            if h_50491450 : b < 50491450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3596 b hb (by omega) (by omega)
        else
          if h_50491480 : b < 50491480 then
            if h_50491470 : b < 50491470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3598 b hb (by omega) (by omega)
          else
            if h_50491490 : b < 50491490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k3600 b hb (by omega) (by omega)
