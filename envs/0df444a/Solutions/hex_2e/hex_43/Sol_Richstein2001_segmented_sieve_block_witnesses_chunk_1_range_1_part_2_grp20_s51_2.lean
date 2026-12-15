-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_s51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:59:59.669163+00:00
-- url     : https://prove2.me/submissions/4b31781f-e5a9-427e-a63d-e133572e65b8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_cf.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2501
import Theorems.hex_22.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2502
import Theorems.hex_2a.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2503
import Theorems.hex_6c.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2504
import Theorems.hex_4c.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2505
import Theorems.hex_28.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2506
import Theorems.hex_93.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2507
import Theorems.hex_08.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2508
import Theorems.hex_57.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2509
import Theorems.hex_bb.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2510
import Theorems.hex_af.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2511
import Theorems.hex_aa.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2512
import Theorems.hex_b0.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2513
import Theorems.hex_0f.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2514
import Theorems.hex_2f.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2515
import Theorems.hex_52.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2516
import Theorems.hex_d4.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2517
import Theorems.hex_94.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2518
import Theorems.hex_a7.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2519
import Theorems.hex_4d.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2520
import Theorems.hex_e6.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2521
import Theorems.hex_3b.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2522
import Theorems.hex_e3.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2523
import Theorems.hex_19.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2524
import Theorems.hex_7b.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2525
import Theorems.hex_83.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2526
import Theorems.hex_2e.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2527
import Theorems.hex_f6.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2528
import Theorems.hex_42.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2529
import Theorems.hex_3f.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2530
import Theorems.hex_65.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2531
import Theorems.hex_f4.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2532
import Theorems.hex_36.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2533
import Theorems.hex_37.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2534
import Theorems.hex_bb.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2535
import Theorems.hex_5d.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2536
import Theorems.hex_1b.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2537
import Theorems.hex_da.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2538
import Theorems.hex_f5.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2539
import Theorems.hex_27.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2540
import Theorems.hex_d9.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2541
import Theorems.hex_35.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2542
import Theorems.hex_20.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2543
import Theorems.hex_c7.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2544
import Theorems.hex_4d.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2545
import Theorems.hex_34.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2546
import Theorems.hex_57.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2547
import Theorems.hex_95.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2548
import Theorems.hex_fb.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2549
import Theorems.hex_1d.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2550

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51785000 <= b) (hhi : b < 51785500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51785250 : b < 51785250 then
    if h_51785120 : b < 51785120 then
      if h_51785060 : b < 51785060 then
        if h_51785030 : b < 51785030 then
          if h_51785010 : b < 51785010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2501 b hb (by omega) (by omega)
          else
            if h_51785020 : b < 51785020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2502 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2503 b hb (by omega) (by omega)
        else
          if h_51785040 : b < 51785040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2504 b hb (by omega) (by omega)
          else
            if h_51785050 : b < 51785050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2505 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2506 b hb (by omega) (by omega)
      else
        if h_51785090 : b < 51785090 then
          if h_51785070 : b < 51785070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2507 b hb (by omega) (by omega)
          else
            if h_51785080 : b < 51785080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2508 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2509 b hb (by omega) (by omega)
        else
          if h_51785100 : b < 51785100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2510 b hb (by omega) (by omega)
          else
            if h_51785110 : b < 51785110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2511 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2512 b hb (by omega) (by omega)
    else
      if h_51785180 : b < 51785180 then
        if h_51785150 : b < 51785150 then
          if h_51785130 : b < 51785130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2513 b hb (by omega) (by omega)
          else
            if h_51785140 : b < 51785140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2514 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2515 b hb (by omega) (by omega)
        else
          if h_51785160 : b < 51785160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2516 b hb (by omega) (by omega)
          else
            if h_51785170 : b < 51785170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2517 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2518 b hb (by omega) (by omega)
      else
        if h_51785210 : b < 51785210 then
          if h_51785190 : b < 51785190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2519 b hb (by omega) (by omega)
          else
            if h_51785200 : b < 51785200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2520 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2521 b hb (by omega) (by omega)
        else
          if h_51785230 : b < 51785230 then
            if h_51785220 : b < 51785220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2522 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2523 b hb (by omega) (by omega)
          else
            if h_51785240 : b < 51785240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2524 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2525 b hb (by omega) (by omega)
  else
    if h_51785370 : b < 51785370 then
      if h_51785310 : b < 51785310 then
        if h_51785280 : b < 51785280 then
          if h_51785260 : b < 51785260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2526 b hb (by omega) (by omega)
          else
            if h_51785270 : b < 51785270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2527 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2528 b hb (by omega) (by omega)
        else
          if h_51785290 : b < 51785290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2529 b hb (by omega) (by omega)
          else
            if h_51785300 : b < 51785300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2530 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2531 b hb (by omega) (by omega)
      else
        if h_51785340 : b < 51785340 then
          if h_51785320 : b < 51785320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2532 b hb (by omega) (by omega)
          else
            if h_51785330 : b < 51785330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2533 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2534 b hb (by omega) (by omega)
        else
          if h_51785350 : b < 51785350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2535 b hb (by omega) (by omega)
          else
            if h_51785360 : b < 51785360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2536 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2537 b hb (by omega) (by omega)
    else
      if h_51785430 : b < 51785430 then
        if h_51785400 : b < 51785400 then
          if h_51785380 : b < 51785380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2538 b hb (by omega) (by omega)
          else
            if h_51785390 : b < 51785390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2539 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2540 b hb (by omega) (by omega)
        else
          if h_51785410 : b < 51785410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2541 b hb (by omega) (by omega)
          else
            if h_51785420 : b < 51785420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2542 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2543 b hb (by omega) (by omega)
      else
        if h_51785460 : b < 51785460 then
          if h_51785440 : b < 51785440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2544 b hb (by omega) (by omega)
          else
            if h_51785450 : b < 51785450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2545 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2546 b hb (by omega) (by omega)
        else
          if h_51785480 : b < 51785480 then
            if h_51785470 : b < 51785470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2547 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2548 b hb (by omega) (by omega)
          else
            if h_51785490 : b < 51785490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2549 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2550 b hb (by omega) (by omega)
