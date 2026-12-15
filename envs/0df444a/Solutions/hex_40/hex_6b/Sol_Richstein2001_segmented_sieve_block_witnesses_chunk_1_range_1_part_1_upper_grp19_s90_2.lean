-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_s90
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:55:05.717794+00:00
-- url     : https://prove2.me/submissions/255175c9-7910-45ed-acb1-eb2b152817d9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ca.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4451
import Theorems.hex_69.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4452
import Theorems.hex_68.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4453
import Theorems.hex_29.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4454
import Theorems.hex_92.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4455
import Theorems.hex_e7.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4456
import Theorems.hex_78.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4457
import Theorems.hex_c9.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4458
import Theorems.hex_56.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4459
import Theorems.hex_22.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4460
import Theorems.hex_dd.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4461
import Theorems.hex_ef.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4462
import Theorems.hex_a5.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4463
import Theorems.hex_49.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4464
import Theorems.hex_0b.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4465
import Theorems.hex_c0.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4466
import Theorems.hex_0f.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4467
import Theorems.hex_bb.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4468
import Theorems.hex_71.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4469
import Theorems.hex_af.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4470
import Theorems.hex_f6.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4471
import Theorems.hex_29.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4472
import Theorems.hex_d9.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4473
import Theorems.hex_95.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4474
import Theorems.hex_c2.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4475
import Theorems.hex_e7.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4476
import Theorems.hex_39.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4477
import Theorems.hex_f3.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4478
import Theorems.hex_f7.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4479
import Theorems.hex_22.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4480
import Theorems.hex_c9.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4481
import Theorems.hex_47.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4482
import Theorems.hex_59.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4483
import Theorems.hex_e3.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4484
import Theorems.hex_af.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4485
import Theorems.hex_c8.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4486
import Theorems.hex_21.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4487
import Theorems.hex_dc.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4488
import Theorems.hex_88.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4489
import Theorems.hex_07.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4490
import Theorems.hex_08.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4491
import Theorems.hex_81.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4492
import Theorems.hex_92.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4493
import Theorems.hex_de.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4494
import Theorems.hex_26.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4495
import Theorems.hex_aa.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4496
import Theorems.hex_7c.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4497
import Theorems.hex_05.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4498
import Theorems.hex_b4.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4499
import Theorems.hex_fa.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50945500 <= b) (hhi : b < 50946000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50945750 : b < 50945750 then
    if h_50945620 : b < 50945620 then
      if h_50945560 : b < 50945560 then
        if h_50945530 : b < 50945530 then
          if h_50945510 : b < 50945510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4451 b hb (by omega) (by omega)
          else
            if h_50945520 : b < 50945520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4453 b hb (by omega) (by omega)
        else
          if h_50945540 : b < 50945540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4454 b hb (by omega) (by omega)
          else
            if h_50945550 : b < 50945550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4456 b hb (by omega) (by omega)
      else
        if h_50945590 : b < 50945590 then
          if h_50945570 : b < 50945570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4457 b hb (by omega) (by omega)
          else
            if h_50945580 : b < 50945580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4459 b hb (by omega) (by omega)
        else
          if h_50945600 : b < 50945600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4460 b hb (by omega) (by omega)
          else
            if h_50945610 : b < 50945610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4462 b hb (by omega) (by omega)
    else
      if h_50945680 : b < 50945680 then
        if h_50945650 : b < 50945650 then
          if h_50945630 : b < 50945630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4463 b hb (by omega) (by omega)
          else
            if h_50945640 : b < 50945640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4465 b hb (by omega) (by omega)
        else
          if h_50945660 : b < 50945660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4466 b hb (by omega) (by omega)
          else
            if h_50945670 : b < 50945670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4468 b hb (by omega) (by omega)
      else
        if h_50945710 : b < 50945710 then
          if h_50945690 : b < 50945690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4469 b hb (by omega) (by omega)
          else
            if h_50945700 : b < 50945700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4471 b hb (by omega) (by omega)
        else
          if h_50945730 : b < 50945730 then
            if h_50945720 : b < 50945720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4473 b hb (by omega) (by omega)
          else
            if h_50945740 : b < 50945740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4475 b hb (by omega) (by omega)
  else
    if h_50945870 : b < 50945870 then
      if h_50945810 : b < 50945810 then
        if h_50945780 : b < 50945780 then
          if h_50945760 : b < 50945760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4476 b hb (by omega) (by omega)
          else
            if h_50945770 : b < 50945770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4478 b hb (by omega) (by omega)
        else
          if h_50945790 : b < 50945790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4479 b hb (by omega) (by omega)
          else
            if h_50945800 : b < 50945800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4481 b hb (by omega) (by omega)
      else
        if h_50945840 : b < 50945840 then
          if h_50945820 : b < 50945820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4482 b hb (by omega) (by omega)
          else
            if h_50945830 : b < 50945830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4484 b hb (by omega) (by omega)
        else
          if h_50945850 : b < 50945850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4485 b hb (by omega) (by omega)
          else
            if h_50945860 : b < 50945860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4487 b hb (by omega) (by omega)
    else
      if h_50945930 : b < 50945930 then
        if h_50945900 : b < 50945900 then
          if h_50945880 : b < 50945880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4488 b hb (by omega) (by omega)
          else
            if h_50945890 : b < 50945890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4490 b hb (by omega) (by omega)
        else
          if h_50945910 : b < 50945910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4491 b hb (by omega) (by omega)
          else
            if h_50945920 : b < 50945920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4493 b hb (by omega) (by omega)
      else
        if h_50945960 : b < 50945960 then
          if h_50945940 : b < 50945940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4494 b hb (by omega) (by omega)
          else
            if h_50945950 : b < 50945950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4496 b hb (by omega) (by omega)
        else
          if h_50945980 : b < 50945980 then
            if h_50945970 : b < 50945970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4498 b hb (by omega) (by omega)
          else
            if h_50945990 : b < 50945990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4500 b hb (by omega) (by omega)
