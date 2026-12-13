-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s13
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:59:31.285543+00:00
-- url     : https://prove2.me/submissions/d0f8a324-9c43-4b01-b21a-51564d725345

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_69.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0601
import Theorems.hex_66.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0602
import Theorems.hex_e6.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0603
import Theorems.hex_b7.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0604
import Theorems.hex_f7.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0605
import Theorems.hex_be.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0606
import Theorems.hex_de.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0607
import Theorems.hex_6d.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0608
import Theorems.hex_29.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0609
import Theorems.hex_38.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0610
import Theorems.hex_04.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0611
import Theorems.hex_92.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0612
import Theorems.hex_1d.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0613
import Theorems.hex_56.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0614
import Theorems.hex_4d.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0615
import Theorems.hex_e5.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0616
import Theorems.hex_c1.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0617
import Theorems.hex_00.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0618
import Theorems.hex_8d.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0619
import Theorems.hex_12.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0620
import Theorems.hex_62.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0621
import Theorems.hex_c5.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0622
import Theorems.hex_b8.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0623
import Theorems.hex_bb.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0624
import Theorems.hex_a7.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0625
import Theorems.hex_3b.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0626
import Theorems.hex_55.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0627
import Theorems.hex_b5.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0628
import Theorems.hex_5d.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0629
import Theorems.hex_29.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0630
import Theorems.hex_6a.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0631
import Theorems.hex_48.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0632
import Theorems.hex_26.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0633
import Theorems.hex_35.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0634
import Theorems.hex_d8.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0635
import Theorems.hex_e9.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0636
import Theorems.hex_b7.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0637
import Theorems.hex_44.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0638
import Theorems.hex_f7.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0639
import Theorems.hex_63.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0640
import Theorems.hex_b1.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0641
import Theorems.hex_f8.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0642
import Theorems.hex_4c.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0643
import Theorems.hex_be.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0644
import Theorems.hex_db.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0645
import Theorems.hex_ce.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0646
import Theorems.hex_b9.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0647
import Theorems.hex_bd.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0648
import Theorems.hex_7a.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0649
import Theorems.hex_6a.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0650

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s13` (blocks [51846000, 51846500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51846000 <= b) (hhi : b < 51846500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51846250 with h24 | h24
  · rcases Nat.lt_or_ge b 51846130 with h12 | h12
    · rcases Nat.lt_or_ge b 51846070 with h6 | h6
      · rcases Nat.lt_or_ge b 51846040 with h3 | h3
        · rcases Nat.lt_or_ge b 51846020 with h1 | h1
          · rcases Nat.lt_or_ge b 51846010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0601 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0602 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51846030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0603 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0604 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51846060 with h5 | h5
          · rcases Nat.lt_or_ge b 51846050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0605 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0606 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0607 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51846100 with h9 | h9
        · rcases Nat.lt_or_ge b 51846090 with h8 | h8
          · rcases Nat.lt_or_ge b 51846080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0608 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0609 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0610 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51846120 with h11 | h11
          · rcases Nat.lt_or_ge b 51846110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0611 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0612 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0613 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51846190 with h18 | h18
      · rcases Nat.lt_or_ge b 51846160 with h15 | h15
        · rcases Nat.lt_or_ge b 51846150 with h14 | h14
          · rcases Nat.lt_or_ge b 51846140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0614 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0615 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0616 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51846180 with h17 | h17
          · rcases Nat.lt_or_ge b 51846170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0617 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0618 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0619 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51846220 with h21 | h21
        · rcases Nat.lt_or_ge b 51846210 with h20 | h20
          · rcases Nat.lt_or_ge b 51846200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0620 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0621 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0622 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51846240 with h23 | h23
          · rcases Nat.lt_or_ge b 51846230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0623 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0624 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0625 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51846380 with h37 | h37
    · rcases Nat.lt_or_ge b 51846320 with h31 | h31
      · rcases Nat.lt_or_ge b 51846290 with h28 | h28
        · rcases Nat.lt_or_ge b 51846270 with h26 | h26
          · rcases Nat.lt_or_ge b 51846260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0626 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0627 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51846280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0628 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0629 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51846310 with h30 | h30
          · rcases Nat.lt_or_ge b 51846300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0630 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0631 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0632 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51846350 with h34 | h34
        · rcases Nat.lt_or_ge b 51846340 with h33 | h33
          · rcases Nat.lt_or_ge b 51846330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0633 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0634 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0635 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51846370 with h36 | h36
          · rcases Nat.lt_or_ge b 51846360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0636 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0637 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0638 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51846440 with h43 | h43
      · rcases Nat.lt_or_ge b 51846410 with h40 | h40
        · rcases Nat.lt_or_ge b 51846400 with h39 | h39
          · rcases Nat.lt_or_ge b 51846390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0639 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0640 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0641 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51846430 with h42 | h42
          · rcases Nat.lt_or_ge b 51846420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0642 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0643 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0644 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51846470 with h46 | h46
        · rcases Nat.lt_or_ge b 51846460 with h45 | h45
          · rcases Nat.lt_or_ge b 51846450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0645 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0646 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0647 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51846490 with h48 | h48
          · rcases Nat.lt_or_ge b 51846480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0648 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0649 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0650 b hb (by omega) (by omega)
