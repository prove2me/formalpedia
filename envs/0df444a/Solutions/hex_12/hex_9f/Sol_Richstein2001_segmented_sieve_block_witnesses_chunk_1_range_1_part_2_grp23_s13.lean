-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s13
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T18:07:02.018569+00:00
-- url     : https://prove2.me/submissions/97086347-d49f-4abb-8314-ba38258c7c24

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_42.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0601
import Theorems.hex_d7.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0602
import Theorems.hex_32.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0603
import Theorems.hex_6e.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0604
import Theorems.hex_39.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0605
import Theorems.hex_75.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0606
import Theorems.hex_69.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0607
import Theorems.hex_d0.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0608
import Theorems.hex_91.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0609
import Theorems.hex_63.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0610
import Theorems.hex_6c.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0611
import Theorems.hex_f8.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0612
import Theorems.hex_cf.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0613
import Theorems.hex_dc.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0614
import Theorems.hex_85.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0615
import Theorems.hex_c9.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0616
import Theorems.hex_f9.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0617
import Theorems.hex_d3.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0618
import Theorems.hex_c9.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0619
import Theorems.hex_86.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0620
import Theorems.hex_62.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0621
import Theorems.hex_67.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0622
import Theorems.hex_a6.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0623
import Theorems.hex_ed.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0624
import Theorems.hex_39.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0625
import Theorems.hex_d2.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0626
import Theorems.hex_08.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0627
import Theorems.hex_c9.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0628
import Theorems.hex_f0.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0629
import Theorems.hex_ab.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0630
import Theorems.hex_0d.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0631
import Theorems.hex_9f.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0632
import Theorems.hex_9d.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0633
import Theorems.hex_f1.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0634
import Theorems.hex_f6.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0635
import Theorems.hex_f6.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0636
import Theorems.hex_eb.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0637
import Theorems.hex_2d.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0638
import Theorems.hex_b1.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0639
import Theorems.hex_1f.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0640
import Theorems.hex_18.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0641
import Theorems.hex_d4.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0642
import Theorems.hex_8e.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0643
import Theorems.hex_02.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0644
import Theorems.hex_9e.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0645
import Theorems.hex_b5.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0646
import Theorems.hex_ef.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0647
import Theorems.hex_82.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0648
import Theorems.hex_33.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0649
import Theorems.hex_e6.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0650

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s13` (blocks [51886000, 51886500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51886000 <= b) (hhi : b < 51886500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51886250 with h24 | h24
  · rcases Nat.lt_or_ge b 51886130 with h12 | h12
    · rcases Nat.lt_or_ge b 51886070 with h6 | h6
      · rcases Nat.lt_or_ge b 51886040 with h3 | h3
        · rcases Nat.lt_or_ge b 51886020 with h1 | h1
          · rcases Nat.lt_or_ge b 51886010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0601 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0602 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51886030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0603 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0604 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51886060 with h5 | h5
          · rcases Nat.lt_or_ge b 51886050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0605 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0606 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0607 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51886100 with h9 | h9
        · rcases Nat.lt_or_ge b 51886090 with h8 | h8
          · rcases Nat.lt_or_ge b 51886080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0608 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0609 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0610 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51886120 with h11 | h11
          · rcases Nat.lt_or_ge b 51886110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0611 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0612 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0613 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51886190 with h18 | h18
      · rcases Nat.lt_or_ge b 51886160 with h15 | h15
        · rcases Nat.lt_or_ge b 51886150 with h14 | h14
          · rcases Nat.lt_or_ge b 51886140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0614 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0615 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0616 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51886180 with h17 | h17
          · rcases Nat.lt_or_ge b 51886170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0617 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0618 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0619 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51886220 with h21 | h21
        · rcases Nat.lt_or_ge b 51886210 with h20 | h20
          · rcases Nat.lt_or_ge b 51886200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0620 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0621 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0622 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51886240 with h23 | h23
          · rcases Nat.lt_or_ge b 51886230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0623 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0624 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0625 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51886380 with h37 | h37
    · rcases Nat.lt_or_ge b 51886320 with h31 | h31
      · rcases Nat.lt_or_ge b 51886290 with h28 | h28
        · rcases Nat.lt_or_ge b 51886270 with h26 | h26
          · rcases Nat.lt_or_ge b 51886260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0626 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0627 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51886280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0628 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0629 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51886310 with h30 | h30
          · rcases Nat.lt_or_ge b 51886300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0630 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0631 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0632 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51886350 with h34 | h34
        · rcases Nat.lt_or_ge b 51886340 with h33 | h33
          · rcases Nat.lt_or_ge b 51886330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0633 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0634 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0635 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51886370 with h36 | h36
          · rcases Nat.lt_or_ge b 51886360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0636 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0637 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0638 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51886440 with h43 | h43
      · rcases Nat.lt_or_ge b 51886410 with h40 | h40
        · rcases Nat.lt_or_ge b 51886400 with h39 | h39
          · rcases Nat.lt_or_ge b 51886390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0639 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0640 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0641 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51886430 with h42 | h42
          · rcases Nat.lt_or_ge b 51886420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0642 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0643 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0644 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51886470 with h46 | h46
        · rcases Nat.lt_or_ge b 51886460 with h45 | h45
          · rcases Nat.lt_or_ge b 51886450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0645 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0646 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0647 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51886490 with h48 | h48
          · rcases Nat.lt_or_ge b 51886480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0648 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0649 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0650 b hb (by omega) (by omega)
