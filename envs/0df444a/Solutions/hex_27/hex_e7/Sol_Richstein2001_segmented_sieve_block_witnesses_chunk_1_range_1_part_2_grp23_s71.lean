-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s71
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-15T01:12:49.314197+00:00
-- url     : https://prove2.me/submissions/ac335c2c-3cfd-48b7-b20f-77fab4cb73ad

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_db.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3501
import Theorems.hex_c9.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3502
import Theorems.hex_f0.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3503
import Theorems.hex_0c.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3504
import Theorems.hex_6b.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3505
import Theorems.hex_8c.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3506
import Theorems.hex_b4.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3507
import Theorems.hex_61.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3508
import Theorems.hex_6f.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3509
import Theorems.hex_74.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3510
import Theorems.hex_8e.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3511
import Theorems.hex_81.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3512
import Theorems.hex_ad.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3513
import Theorems.hex_71.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3514
import Theorems.hex_f2.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3515
import Theorems.hex_70.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3516
import Theorems.hex_ca.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3517
import Theorems.hex_8e.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3518
import Theorems.hex_23.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3519
import Theorems.hex_d2.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3520
import Theorems.hex_a4.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3521
import Theorems.hex_c7.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3522
import Theorems.hex_e9.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3523
import Theorems.hex_48.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3524
import Theorems.hex_a1.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3525
import Theorems.hex_94.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3526
import Theorems.hex_ac.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3527
import Theorems.hex_9b.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3528
import Theorems.hex_48.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3529
import Theorems.hex_22.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3530
import Theorems.hex_44.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3531
import Theorems.hex_cf.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3532
import Theorems.hex_cf.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3533
import Theorems.hex_dd.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3534
import Theorems.hex_5c.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3535
import Theorems.hex_72.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3536
import Theorems.hex_65.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3537
import Theorems.hex_41.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3538
import Theorems.hex_98.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3539
import Theorems.hex_63.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3540
import Theorems.hex_db.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3541
import Theorems.hex_50.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3542
import Theorems.hex_96.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3543
import Theorems.hex_61.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3544
import Theorems.hex_7e.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3545
import Theorems.hex_69.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3546
import Theorems.hex_65.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3547
import Theorems.hex_c6.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3548
import Theorems.hex_7e.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3549
import Theorems.hex_b8.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3550

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s71` (blocks [51915000, 51915500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51915000 <= b) (hhi : b < 51915500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51915250 with h24 | h24
  · rcases Nat.lt_or_ge b 51915130 with h12 | h12
    · rcases Nat.lt_or_ge b 51915070 with h6 | h6
      · rcases Nat.lt_or_ge b 51915040 with h3 | h3
        · rcases Nat.lt_or_ge b 51915020 with h1 | h1
          · rcases Nat.lt_or_ge b 51915010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3501 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3502 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51915030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3503 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3504 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51915060 with h5 | h5
          · rcases Nat.lt_or_ge b 51915050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3505 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3506 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3507 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51915100 with h9 | h9
        · rcases Nat.lt_or_ge b 51915090 with h8 | h8
          · rcases Nat.lt_or_ge b 51915080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3508 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3509 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3510 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51915120 with h11 | h11
          · rcases Nat.lt_or_ge b 51915110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3511 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3512 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3513 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51915190 with h18 | h18
      · rcases Nat.lt_or_ge b 51915160 with h15 | h15
        · rcases Nat.lt_or_ge b 51915150 with h14 | h14
          · rcases Nat.lt_or_ge b 51915140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3514 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3515 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3516 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51915180 with h17 | h17
          · rcases Nat.lt_or_ge b 51915170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3517 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3518 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3519 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51915220 with h21 | h21
        · rcases Nat.lt_or_ge b 51915210 with h20 | h20
          · rcases Nat.lt_or_ge b 51915200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3520 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3521 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3522 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51915240 with h23 | h23
          · rcases Nat.lt_or_ge b 51915230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3523 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3524 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3525 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51915380 with h37 | h37
    · rcases Nat.lt_or_ge b 51915320 with h31 | h31
      · rcases Nat.lt_or_ge b 51915290 with h28 | h28
        · rcases Nat.lt_or_ge b 51915270 with h26 | h26
          · rcases Nat.lt_or_ge b 51915260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3526 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3527 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51915280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3528 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3529 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51915310 with h30 | h30
          · rcases Nat.lt_or_ge b 51915300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3530 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3531 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3532 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51915350 with h34 | h34
        · rcases Nat.lt_or_ge b 51915340 with h33 | h33
          · rcases Nat.lt_or_ge b 51915330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3533 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3534 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3535 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51915370 with h36 | h36
          · rcases Nat.lt_or_ge b 51915360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3536 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3537 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3538 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51915440 with h43 | h43
      · rcases Nat.lt_or_ge b 51915410 with h40 | h40
        · rcases Nat.lt_or_ge b 51915400 with h39 | h39
          · rcases Nat.lt_or_ge b 51915390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3539 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3540 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3541 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51915430 with h42 | h42
          · rcases Nat.lt_or_ge b 51915420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3542 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3543 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3544 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51915470 with h46 | h46
        · rcases Nat.lt_or_ge b 51915460 with h45 | h45
          · rcases Nat.lt_or_ge b 51915450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3545 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3546 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3547 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51915490 with h48 | h48
          · rcases Nat.lt_or_ge b 51915480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3548 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3549 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k3550 b hb (by omega) (by omega)
