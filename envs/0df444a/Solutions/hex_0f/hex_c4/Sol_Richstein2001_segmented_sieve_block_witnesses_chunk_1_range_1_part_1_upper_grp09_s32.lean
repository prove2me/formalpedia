-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s32
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-04T03:34:47.539503+00:00
-- url     : https://prove2.me/submissions/35b97832-f706-4aa6-bb1e-a481153bb4f5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a3.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1551
import Theorems.hex_9b.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1552
import Theorems.hex_82.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1553
import Theorems.hex_58.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1554
import Theorems.hex_87.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1555
import Theorems.hex_fb.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1556
import Theorems.hex_93.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1557
import Theorems.hex_cc.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1558
import Theorems.hex_e8.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1559
import Theorems.hex_fa.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1560
import Theorems.hex_8d.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1561
import Theorems.hex_a2.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1562
import Theorems.hex_79.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1563
import Theorems.hex_2d.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1564
import Theorems.hex_5c.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1565
import Theorems.hex_fa.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1566
import Theorems.hex_57.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1567
import Theorems.hex_a1.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1568
import Theorems.hex_6e.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1569
import Theorems.hex_79.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1570
import Theorems.hex_36.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1571
import Theorems.hex_fa.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1572
import Theorems.hex_9b.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1573
import Theorems.hex_61.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1574
import Theorems.hex_7a.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1575
import Theorems.hex_f1.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1576
import Theorems.hex_07.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1577
import Theorems.hex_90.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1578
import Theorems.hex_2b.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1579
import Theorems.hex_0c.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1580
import Theorems.hex_fb.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1581
import Theorems.hex_bf.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1582
import Theorems.hex_d4.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1583
import Theorems.hex_51.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1584
import Theorems.hex_ac.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1585
import Theorems.hex_2f.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1586
import Theorems.hex_68.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1587
import Theorems.hex_02.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1588
import Theorems.hex_be.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1589
import Theorems.hex_88.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1590
import Theorems.hex_ee.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1591
import Theorems.hex_16.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1592
import Theorems.hex_99.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1593
import Theorems.hex_cb.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1594
import Theorems.hex_1d.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1595
import Theorems.hex_9c.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1596
import Theorems.hex_e6.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1597
import Theorems.hex_a1.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1598
import Theorems.hex_b3.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1599
import Theorems.hex_93.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s32` (blocks [50421500, 50422000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50421500 <= b) (hhi : b < 50422000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50421750 with h24 | h24
  · rcases Nat.lt_or_ge b 50421630 with h12 | h12
    · rcases Nat.lt_or_ge b 50421570 with h6 | h6
      · rcases Nat.lt_or_ge b 50421540 with h3 | h3
        · rcases Nat.lt_or_ge b 50421520 with h1 | h1
          · rcases Nat.lt_or_ge b 50421510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1551 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1552 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50421530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1553 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1554 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50421560 with h5 | h5
          · rcases Nat.lt_or_ge b 50421550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1555 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1556 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1557 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50421600 with h9 | h9
        · rcases Nat.lt_or_ge b 50421590 with h8 | h8
          · rcases Nat.lt_or_ge b 50421580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1558 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1559 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1560 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50421620 with h11 | h11
          · rcases Nat.lt_or_ge b 50421610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1561 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1562 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1563 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50421690 with h18 | h18
      · rcases Nat.lt_or_ge b 50421660 with h15 | h15
        · rcases Nat.lt_or_ge b 50421650 with h14 | h14
          · rcases Nat.lt_or_ge b 50421640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1564 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1565 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1566 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50421680 with h17 | h17
          · rcases Nat.lt_or_ge b 50421670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1567 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1568 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1569 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50421720 with h21 | h21
        · rcases Nat.lt_or_ge b 50421710 with h20 | h20
          · rcases Nat.lt_or_ge b 50421700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1570 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1571 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1572 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50421740 with h23 | h23
          · rcases Nat.lt_or_ge b 50421730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1573 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1574 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1575 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50421880 with h37 | h37
    · rcases Nat.lt_or_ge b 50421820 with h31 | h31
      · rcases Nat.lt_or_ge b 50421790 with h28 | h28
        · rcases Nat.lt_or_ge b 50421770 with h26 | h26
          · rcases Nat.lt_or_ge b 50421760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1576 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1577 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50421780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1578 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1579 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50421810 with h30 | h30
          · rcases Nat.lt_or_ge b 50421800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1580 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1581 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1582 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50421850 with h34 | h34
        · rcases Nat.lt_or_ge b 50421840 with h33 | h33
          · rcases Nat.lt_or_ge b 50421830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1583 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1584 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1585 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50421870 with h36 | h36
          · rcases Nat.lt_or_ge b 50421860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1586 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1587 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1588 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50421940 with h43 | h43
      · rcases Nat.lt_or_ge b 50421910 with h40 | h40
        · rcases Nat.lt_or_ge b 50421900 with h39 | h39
          · rcases Nat.lt_or_ge b 50421890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1589 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1590 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1591 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50421930 with h42 | h42
          · rcases Nat.lt_or_ge b 50421920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1592 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1593 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1594 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50421970 with h46 | h46
        · rcases Nat.lt_or_ge b 50421960 with h45 | h45
          · rcases Nat.lt_or_ge b 50421950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1595 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1596 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1597 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50421990 with h48 | h48
          · rcases Nat.lt_or_ge b 50421980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1598 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1599 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k1600 b hb (by omega) (by omega)
