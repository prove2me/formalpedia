-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s11
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T00:50:00.960517+00:00
-- url     : https://prove2.me/submissions/8bd350c2-09e1-4466-b015-7d520b76238a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c5.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0501
import Theorems.hex_c2.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0502
import Theorems.hex_9b.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0503
import Theorems.hex_bc.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0504
import Theorems.hex_6d.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0505
import Theorems.hex_47.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0506
import Theorems.hex_65.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0507
import Theorems.hex_17.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0508
import Theorems.hex_ff.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0509
import Theorems.hex_ea.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0510
import Theorems.hex_43.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0511
import Theorems.hex_56.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0512
import Theorems.hex_5e.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0513
import Theorems.hex_88.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0514
import Theorems.hex_54.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0515
import Theorems.hex_4d.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0516
import Theorems.hex_c8.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0517
import Theorems.hex_57.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0518
import Theorems.hex_ae.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0519
import Theorems.hex_fb.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0520
import Theorems.hex_d6.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0521
import Theorems.hex_2b.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0522
import Theorems.hex_cc.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0523
import Theorems.hex_0c.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0524
import Theorems.hex_a7.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0525
import Theorems.hex_a0.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0526
import Theorems.hex_f9.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0527
import Theorems.hex_f1.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0528
import Theorems.hex_bc.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0529
import Theorems.hex_14.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0530
import Theorems.hex_ef.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0531
import Theorems.hex_89.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0532
import Theorems.hex_02.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0533
import Theorems.hex_e2.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0534
import Theorems.hex_33.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0535
import Theorems.hex_62.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0536
import Theorems.hex_16.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0537
import Theorems.hex_1d.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0538
import Theorems.hex_b2.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0539
import Theorems.hex_7b.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0540
import Theorems.hex_25.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0541
import Theorems.hex_78.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0542
import Theorems.hex_0d.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0543
import Theorems.hex_f5.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0544
import Theorems.hex_95.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0545
import Theorems.hex_76.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0546
import Theorems.hex_65.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0547
import Theorems.hex_09.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0548
import Theorems.hex_a0.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0549
import Theorems.hex_b6.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0550

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s11` (blocks [51565000, 51565500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51565000 <= b) (hhi : b < 51565500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51565250 with h24 | h24
  · rcases Nat.lt_or_ge b 51565130 with h12 | h12
    · rcases Nat.lt_or_ge b 51565070 with h6 | h6
      · rcases Nat.lt_or_ge b 51565040 with h3 | h3
        · rcases Nat.lt_or_ge b 51565020 with h1 | h1
          · rcases Nat.lt_or_ge b 51565010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0501 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0502 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51565030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0503 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0504 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51565060 with h5 | h5
          · rcases Nat.lt_or_ge b 51565050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0505 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0506 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0507 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51565100 with h9 | h9
        · rcases Nat.lt_or_ge b 51565090 with h8 | h8
          · rcases Nat.lt_or_ge b 51565080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0508 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0509 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0510 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51565120 with h11 | h11
          · rcases Nat.lt_or_ge b 51565110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0511 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0512 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0513 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51565190 with h18 | h18
      · rcases Nat.lt_or_ge b 51565160 with h15 | h15
        · rcases Nat.lt_or_ge b 51565150 with h14 | h14
          · rcases Nat.lt_or_ge b 51565140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0514 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0515 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0516 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51565180 with h17 | h17
          · rcases Nat.lt_or_ge b 51565170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0517 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0518 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0519 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51565220 with h21 | h21
        · rcases Nat.lt_or_ge b 51565210 with h20 | h20
          · rcases Nat.lt_or_ge b 51565200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0520 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0521 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0522 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51565240 with h23 | h23
          · rcases Nat.lt_or_ge b 51565230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0523 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0524 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0525 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51565380 with h37 | h37
    · rcases Nat.lt_or_ge b 51565320 with h31 | h31
      · rcases Nat.lt_or_ge b 51565290 with h28 | h28
        · rcases Nat.lt_or_ge b 51565270 with h26 | h26
          · rcases Nat.lt_or_ge b 51565260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0526 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0527 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51565280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0528 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0529 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51565310 with h30 | h30
          · rcases Nat.lt_or_ge b 51565300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0530 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0531 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0532 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51565350 with h34 | h34
        · rcases Nat.lt_or_ge b 51565340 with h33 | h33
          · rcases Nat.lt_or_ge b 51565330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0533 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0534 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0535 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51565370 with h36 | h36
          · rcases Nat.lt_or_ge b 51565360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0536 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0537 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0538 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51565440 with h43 | h43
      · rcases Nat.lt_or_ge b 51565410 with h40 | h40
        · rcases Nat.lt_or_ge b 51565400 with h39 | h39
          · rcases Nat.lt_or_ge b 51565390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0539 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0540 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0541 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51565430 with h42 | h42
          · rcases Nat.lt_or_ge b 51565420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0542 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0543 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0544 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51565470 with h46 | h46
        · rcases Nat.lt_or_ge b 51565460 with h45 | h45
          · rcases Nat.lt_or_ge b 51565450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0545 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0546 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0547 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51565490 with h48 | h48
          · rcases Nat.lt_or_ge b 51565480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0548 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0549 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0550 b hb (by omega) (by omega)
