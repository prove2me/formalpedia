-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:53:54.882676+00:00
-- url     : https://prove2.me/submissions/b4c64eb7-7688-4c20-a6e3-cc7d8ba22109

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_cb.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2501
import Theorems.hex_fd.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2502
import Theorems.hex_47.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2503
import Theorems.hex_cc.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2504
import Theorems.hex_de.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2505
import Theorems.hex_ed.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2506
import Theorems.hex_2e.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2507
import Theorems.hex_42.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2508
import Theorems.hex_a0.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2509
import Theorems.hex_35.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2510
import Theorems.hex_65.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2511
import Theorems.hex_e5.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2512
import Theorems.hex_0e.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2513
import Theorems.hex_19.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2514
import Theorems.hex_f1.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2515
import Theorems.hex_45.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2516
import Theorems.hex_d4.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2517
import Theorems.hex_bf.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2518
import Theorems.hex_cf.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2519
import Theorems.hex_dc.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2520
import Theorems.hex_e2.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2521
import Theorems.hex_50.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2522
import Theorems.hex_9a.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2523
import Theorems.hex_d9.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2524
import Theorems.hex_3f.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2525
import Theorems.hex_1c.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2526
import Theorems.hex_0e.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2527
import Theorems.hex_09.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2528
import Theorems.hex_ab.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2529
import Theorems.hex_fe.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2530
import Theorems.hex_96.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2531
import Theorems.hex_83.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2532
import Theorems.hex_6d.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2533
import Theorems.hex_3b.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2534
import Theorems.hex_17.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2535
import Theorems.hex_ee.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2536
import Theorems.hex_04.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2537
import Theorems.hex_fc.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2538
import Theorems.hex_6a.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2539
import Theorems.hex_5e.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2540
import Theorems.hex_05.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2541
import Theorems.hex_3c.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2542
import Theorems.hex_0f.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2543
import Theorems.hex_79.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2544
import Theorems.hex_55.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2545
import Theorems.hex_f6.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2546
import Theorems.hex_14.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2547
import Theorems.hex_c4.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2548
import Theorems.hex_61.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2549
import Theorems.hex_8b.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2550

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51745000 <= b) (hhi : b < 51745500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51745250 : b < 51745250 then
    if h_51745120 : b < 51745120 then
      if h_51745060 : b < 51745060 then
        if h_51745030 : b < 51745030 then
          if h_51745010 : b < 51745010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2501 b hb (by omega) (by omega)
          else
            if h_51745020 : b < 51745020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2502 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2503 b hb (by omega) (by omega)
        else
          if h_51745040 : b < 51745040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2504 b hb (by omega) (by omega)
          else
            if h_51745050 : b < 51745050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2505 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2506 b hb (by omega) (by omega)
      else
        if h_51745090 : b < 51745090 then
          if h_51745070 : b < 51745070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2507 b hb (by omega) (by omega)
          else
            if h_51745080 : b < 51745080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2508 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2509 b hb (by omega) (by omega)
        else
          if h_51745100 : b < 51745100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2510 b hb (by omega) (by omega)
          else
            if h_51745110 : b < 51745110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2511 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2512 b hb (by omega) (by omega)
    else
      if h_51745180 : b < 51745180 then
        if h_51745150 : b < 51745150 then
          if h_51745130 : b < 51745130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2513 b hb (by omega) (by omega)
          else
            if h_51745140 : b < 51745140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2514 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2515 b hb (by omega) (by omega)
        else
          if h_51745160 : b < 51745160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2516 b hb (by omega) (by omega)
          else
            if h_51745170 : b < 51745170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2517 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2518 b hb (by omega) (by omega)
      else
        if h_51745210 : b < 51745210 then
          if h_51745190 : b < 51745190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2519 b hb (by omega) (by omega)
          else
            if h_51745200 : b < 51745200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2520 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2521 b hb (by omega) (by omega)
        else
          if h_51745230 : b < 51745230 then
            if h_51745220 : b < 51745220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2522 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2523 b hb (by omega) (by omega)
          else
            if h_51745240 : b < 51745240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2524 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2525 b hb (by omega) (by omega)
  else
    if h_51745370 : b < 51745370 then
      if h_51745310 : b < 51745310 then
        if h_51745280 : b < 51745280 then
          if h_51745260 : b < 51745260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2526 b hb (by omega) (by omega)
          else
            if h_51745270 : b < 51745270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2527 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2528 b hb (by omega) (by omega)
        else
          if h_51745290 : b < 51745290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2529 b hb (by omega) (by omega)
          else
            if h_51745300 : b < 51745300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2530 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2531 b hb (by omega) (by omega)
      else
        if h_51745340 : b < 51745340 then
          if h_51745320 : b < 51745320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2532 b hb (by omega) (by omega)
          else
            if h_51745330 : b < 51745330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2533 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2534 b hb (by omega) (by omega)
        else
          if h_51745350 : b < 51745350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2535 b hb (by omega) (by omega)
          else
            if h_51745360 : b < 51745360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2536 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2537 b hb (by omega) (by omega)
    else
      if h_51745430 : b < 51745430 then
        if h_51745400 : b < 51745400 then
          if h_51745380 : b < 51745380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2538 b hb (by omega) (by omega)
          else
            if h_51745390 : b < 51745390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2539 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2540 b hb (by omega) (by omega)
        else
          if h_51745410 : b < 51745410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2541 b hb (by omega) (by omega)
          else
            if h_51745420 : b < 51745420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2542 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2543 b hb (by omega) (by omega)
      else
        if h_51745460 : b < 51745460 then
          if h_51745440 : b < 51745440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2544 b hb (by omega) (by omega)
          else
            if h_51745450 : b < 51745450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2545 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2546 b hb (by omega) (by omega)
        else
          if h_51745480 : b < 51745480 then
            if h_51745470 : b < 51745470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2547 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2548 b hb (by omega) (by omega)
          else
            if h_51745490 : b < 51745490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2549 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2550 b hb (by omega) (by omega)
