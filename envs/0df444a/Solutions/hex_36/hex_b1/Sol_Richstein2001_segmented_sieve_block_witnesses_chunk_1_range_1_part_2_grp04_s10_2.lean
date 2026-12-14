-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_s10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:59:29.078513+00:00
-- url     : https://prove2.me/submissions/102c8e86-885a-41a0-9890-1e8f732164fa

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_44.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0451
import Theorems.hex_a9.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0452
import Theorems.hex_f8.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0453
import Theorems.hex_79.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0454
import Theorems.hex_a3.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0455
import Theorems.hex_9f.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0456
import Theorems.hex_35.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0457
import Theorems.hex_54.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0458
import Theorems.hex_d6.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0459
import Theorems.hex_cc.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0460
import Theorems.hex_35.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0461
import Theorems.hex_9b.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0462
import Theorems.hex_0c.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0463
import Theorems.hex_79.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0464
import Theorems.hex_e5.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0465
import Theorems.hex_0b.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0466
import Theorems.hex_12.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0467
import Theorems.hex_0b.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0468
import Theorems.hex_99.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0469
import Theorems.hex_18.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0470
import Theorems.hex_70.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0471
import Theorems.hex_3d.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0472
import Theorems.hex_6a.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0473
import Theorems.hex_2a.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0474
import Theorems.hex_8d.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0475
import Theorems.hex_bd.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0476
import Theorems.hex_19.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0477
import Theorems.hex_aa.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0478
import Theorems.hex_1e.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0479
import Theorems.hex_13.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0480
import Theorems.hex_a8.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0481
import Theorems.hex_23.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0482
import Theorems.hex_0d.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0483
import Theorems.hex_97.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0484
import Theorems.hex_b0.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0485
import Theorems.hex_c9.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0486
import Theorems.hex_a2.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0487
import Theorems.hex_f8.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0488
import Theorems.hex_4c.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0489
import Theorems.hex_7b.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0490
import Theorems.hex_0a.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0491
import Theorems.hex_12.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0492
import Theorems.hex_b4.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0493
import Theorems.hex_8c.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0494
import Theorems.hex_51.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0495
import Theorems.hex_16.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0496
import Theorems.hex_e4.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0497
import Theorems.hex_b2.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0498
import Theorems.hex_6e.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0499
import Theorems.hex_e1.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51124500 <= b) (hhi : b < 51125000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51124750 : b < 51124750 then
    if h_51124620 : b < 51124620 then
      if h_51124560 : b < 51124560 then
        if h_51124530 : b < 51124530 then
          if h_51124510 : b < 51124510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0451 b hb (by omega) (by omega)
          else
            if h_51124520 : b < 51124520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0453 b hb (by omega) (by omega)
        else
          if h_51124540 : b < 51124540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0454 b hb (by omega) (by omega)
          else
            if h_51124550 : b < 51124550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0456 b hb (by omega) (by omega)
      else
        if h_51124590 : b < 51124590 then
          if h_51124570 : b < 51124570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0457 b hb (by omega) (by omega)
          else
            if h_51124580 : b < 51124580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0459 b hb (by omega) (by omega)
        else
          if h_51124600 : b < 51124600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0460 b hb (by omega) (by omega)
          else
            if h_51124610 : b < 51124610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0462 b hb (by omega) (by omega)
    else
      if h_51124680 : b < 51124680 then
        if h_51124650 : b < 51124650 then
          if h_51124630 : b < 51124630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0463 b hb (by omega) (by omega)
          else
            if h_51124640 : b < 51124640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0465 b hb (by omega) (by omega)
        else
          if h_51124660 : b < 51124660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0466 b hb (by omega) (by omega)
          else
            if h_51124670 : b < 51124670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0468 b hb (by omega) (by omega)
      else
        if h_51124710 : b < 51124710 then
          if h_51124690 : b < 51124690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0469 b hb (by omega) (by omega)
          else
            if h_51124700 : b < 51124700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0471 b hb (by omega) (by omega)
        else
          if h_51124730 : b < 51124730 then
            if h_51124720 : b < 51124720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0473 b hb (by omega) (by omega)
          else
            if h_51124740 : b < 51124740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0475 b hb (by omega) (by omega)
  else
    if h_51124870 : b < 51124870 then
      if h_51124810 : b < 51124810 then
        if h_51124780 : b < 51124780 then
          if h_51124760 : b < 51124760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0476 b hb (by omega) (by omega)
          else
            if h_51124770 : b < 51124770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0478 b hb (by omega) (by omega)
        else
          if h_51124790 : b < 51124790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0479 b hb (by omega) (by omega)
          else
            if h_51124800 : b < 51124800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0481 b hb (by omega) (by omega)
      else
        if h_51124840 : b < 51124840 then
          if h_51124820 : b < 51124820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0482 b hb (by omega) (by omega)
          else
            if h_51124830 : b < 51124830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0484 b hb (by omega) (by omega)
        else
          if h_51124850 : b < 51124850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0485 b hb (by omega) (by omega)
          else
            if h_51124860 : b < 51124860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0487 b hb (by omega) (by omega)
    else
      if h_51124930 : b < 51124930 then
        if h_51124900 : b < 51124900 then
          if h_51124880 : b < 51124880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0488 b hb (by omega) (by omega)
          else
            if h_51124890 : b < 51124890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0490 b hb (by omega) (by omega)
        else
          if h_51124910 : b < 51124910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0491 b hb (by omega) (by omega)
          else
            if h_51124920 : b < 51124920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0493 b hb (by omega) (by omega)
      else
        if h_51124960 : b < 51124960 then
          if h_51124940 : b < 51124940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0494 b hb (by omega) (by omega)
          else
            if h_51124950 : b < 51124950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0496 b hb (by omega) (by omega)
        else
          if h_51124980 : b < 51124980 then
            if h_51124970 : b < 51124970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0498 b hb (by omega) (by omega)
          else
            if h_51124990 : b < 51124990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k0500 b hb (by omega) (by omega)
