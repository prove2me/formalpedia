-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s13
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T17:42:03.123482+00:00
-- url     : https://prove2.me/submissions/11108a3f-b9dd-4af8-958b-36d90cca173b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_1f.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0601
import Theorems.hex_0b.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0602
import Theorems.hex_90.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0603
import Theorems.hex_62.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0604
import Theorems.hex_e1.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0605
import Theorems.hex_2d.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0606
import Theorems.hex_60.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0607
import Theorems.hex_67.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0608
import Theorems.hex_7b.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0609
import Theorems.hex_25.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0610
import Theorems.hex_97.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0611
import Theorems.hex_df.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0612
import Theorems.hex_aa.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0613
import Theorems.hex_c6.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0614
import Theorems.hex_9a.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0615
import Theorems.hex_7c.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0616
import Theorems.hex_9f.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0617
import Theorems.hex_b9.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0618
import Theorems.hex_67.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0619
import Theorems.hex_82.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0620
import Theorems.hex_68.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0621
import Theorems.hex_fd.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0622
import Theorems.hex_bc.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0623
import Theorems.hex_4e.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0624
import Theorems.hex_9c.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0625
import Theorems.hex_ed.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0626
import Theorems.hex_30.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0627
import Theorems.hex_85.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0628
import Theorems.hex_9e.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0629
import Theorems.hex_ff.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0630
import Theorems.hex_bb.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0631
import Theorems.hex_f5.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0632
import Theorems.hex_df.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0633
import Theorems.hex_57.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0634
import Theorems.hex_8a.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0635
import Theorems.hex_e9.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0636
import Theorems.hex_29.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0637
import Theorems.hex_f0.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0638
import Theorems.hex_c9.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0639
import Theorems.hex_08.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0640
import Theorems.hex_37.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0641
import Theorems.hex_ba.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0642
import Theorems.hex_66.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0643
import Theorems.hex_09.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0644
import Theorems.hex_ed.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0645
import Theorems.hex_94.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0646
import Theorems.hex_ec.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0647
import Theorems.hex_38.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0648
import Theorems.hex_b7.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0649
import Theorems.hex_09.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0650

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s13` (blocks [51526000, 51526500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51526000 <= b) (hhi : b < 51526500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51526250 with h24 | h24
  · rcases Nat.lt_or_ge b 51526130 with h12 | h12
    · rcases Nat.lt_or_ge b 51526070 with h6 | h6
      · rcases Nat.lt_or_ge b 51526040 with h3 | h3
        · rcases Nat.lt_or_ge b 51526020 with h1 | h1
          · rcases Nat.lt_or_ge b 51526010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0601 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0602 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51526030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0603 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0604 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51526060 with h5 | h5
          · rcases Nat.lt_or_ge b 51526050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0605 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0606 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0607 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51526100 with h9 | h9
        · rcases Nat.lt_or_ge b 51526090 with h8 | h8
          · rcases Nat.lt_or_ge b 51526080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0608 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0609 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0610 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51526120 with h11 | h11
          · rcases Nat.lt_or_ge b 51526110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0611 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0612 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0613 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51526190 with h18 | h18
      · rcases Nat.lt_or_ge b 51526160 with h15 | h15
        · rcases Nat.lt_or_ge b 51526150 with h14 | h14
          · rcases Nat.lt_or_ge b 51526140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0614 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0615 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0616 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51526180 with h17 | h17
          · rcases Nat.lt_or_ge b 51526170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0617 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0618 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0619 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51526220 with h21 | h21
        · rcases Nat.lt_or_ge b 51526210 with h20 | h20
          · rcases Nat.lt_or_ge b 51526200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0620 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0621 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0622 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51526240 with h23 | h23
          · rcases Nat.lt_or_ge b 51526230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0623 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0624 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0625 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51526380 with h37 | h37
    · rcases Nat.lt_or_ge b 51526320 with h31 | h31
      · rcases Nat.lt_or_ge b 51526290 with h28 | h28
        · rcases Nat.lt_or_ge b 51526270 with h26 | h26
          · rcases Nat.lt_or_ge b 51526260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0626 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0627 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51526280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0628 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0629 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51526310 with h30 | h30
          · rcases Nat.lt_or_ge b 51526300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0630 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0631 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0632 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51526350 with h34 | h34
        · rcases Nat.lt_or_ge b 51526340 with h33 | h33
          · rcases Nat.lt_or_ge b 51526330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0633 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0634 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0635 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51526370 with h36 | h36
          · rcases Nat.lt_or_ge b 51526360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0636 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0637 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0638 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51526440 with h43 | h43
      · rcases Nat.lt_or_ge b 51526410 with h40 | h40
        · rcases Nat.lt_or_ge b 51526400 with h39 | h39
          · rcases Nat.lt_or_ge b 51526390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0639 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0640 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0641 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51526430 with h42 | h42
          · rcases Nat.lt_or_ge b 51526420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0642 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0643 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0644 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51526470 with h46 | h46
        · rcases Nat.lt_or_ge b 51526460 with h45 | h45
          · rcases Nat.lt_or_ge b 51526450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0645 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0646 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0647 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51526490 with h48 | h48
          · rcases Nat.lt_or_ge b 51526480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0648 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0649 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0650 b hb (by omega) (by omega)
