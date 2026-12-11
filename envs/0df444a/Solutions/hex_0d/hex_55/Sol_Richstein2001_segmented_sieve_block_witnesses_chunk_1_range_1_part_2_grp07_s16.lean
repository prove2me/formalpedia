-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s16
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:25:04.745003+00:00
-- url     : https://prove2.me/submissions/e90b71eb-d20b-4731-b58f-7e826c035056

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_58.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0751
import Theorems.hex_79.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0752
import Theorems.hex_02.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0753
import Theorems.hex_93.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0754
import Theorems.hex_47.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0755
import Theorems.hex_9f.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0756
import Theorems.hex_38.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0757
import Theorems.hex_5e.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0758
import Theorems.hex_95.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0759
import Theorems.hex_ac.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0760
import Theorems.hex_11.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0761
import Theorems.hex_19.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0762
import Theorems.hex_7f.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0763
import Theorems.hex_f5.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0764
import Theorems.hex_15.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0765
import Theorems.hex_60.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0766
import Theorems.hex_47.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0767
import Theorems.hex_8b.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0768
import Theorems.hex_83.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0769
import Theorems.hex_7d.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0770
import Theorems.hex_99.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0771
import Theorems.hex_11.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0772
import Theorems.hex_48.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0773
import Theorems.hex_7c.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0774
import Theorems.hex_5a.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0775
import Theorems.hex_9c.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0776
import Theorems.hex_fb.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0777
import Theorems.hex_8a.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0778
import Theorems.hex_b9.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0779
import Theorems.hex_44.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0780
import Theorems.hex_59.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0781
import Theorems.hex_3d.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0782
import Theorems.hex_ae.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0783
import Theorems.hex_e1.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0784
import Theorems.hex_4a.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0785
import Theorems.hex_ce.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0786
import Theorems.hex_eb.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0787
import Theorems.hex_48.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0788
import Theorems.hex_f7.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0789
import Theorems.hex_21.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0790
import Theorems.hex_c3.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0791
import Theorems.hex_b6.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0792
import Theorems.hex_d0.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0793
import Theorems.hex_f7.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0794
import Theorems.hex_b5.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0795
import Theorems.hex_07.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0796
import Theorems.hex_10.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0797
import Theorems.hex_57.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0798
import Theorems.hex_7e.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0799
import Theorems.hex_e3.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0800

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s16` (blocks [51247500, 51248000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51247500 <= b) (hhi : b < 51248000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51247750 with h24 | h24
  · rcases Nat.lt_or_ge b 51247630 with h12 | h12
    · rcases Nat.lt_or_ge b 51247570 with h6 | h6
      · rcases Nat.lt_or_ge b 51247540 with h3 | h3
        · rcases Nat.lt_or_ge b 51247520 with h1 | h1
          · rcases Nat.lt_or_ge b 51247510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0751 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0752 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51247530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0753 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0754 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51247560 with h5 | h5
          · rcases Nat.lt_or_ge b 51247550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0755 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0756 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0757 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51247600 with h9 | h9
        · rcases Nat.lt_or_ge b 51247590 with h8 | h8
          · rcases Nat.lt_or_ge b 51247580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0758 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0759 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0760 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51247620 with h11 | h11
          · rcases Nat.lt_or_ge b 51247610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0761 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0762 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0763 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51247690 with h18 | h18
      · rcases Nat.lt_or_ge b 51247660 with h15 | h15
        · rcases Nat.lt_or_ge b 51247650 with h14 | h14
          · rcases Nat.lt_or_ge b 51247640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0764 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0765 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0766 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51247680 with h17 | h17
          · rcases Nat.lt_or_ge b 51247670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0767 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0768 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0769 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51247720 with h21 | h21
        · rcases Nat.lt_or_ge b 51247710 with h20 | h20
          · rcases Nat.lt_or_ge b 51247700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0770 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0771 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0772 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51247740 with h23 | h23
          · rcases Nat.lt_or_ge b 51247730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0773 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0774 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0775 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51247880 with h37 | h37
    · rcases Nat.lt_or_ge b 51247820 with h31 | h31
      · rcases Nat.lt_or_ge b 51247790 with h28 | h28
        · rcases Nat.lt_or_ge b 51247770 with h26 | h26
          · rcases Nat.lt_or_ge b 51247760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0776 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0777 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51247780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0778 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0779 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51247810 with h30 | h30
          · rcases Nat.lt_or_ge b 51247800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0780 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0781 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0782 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51247850 with h34 | h34
        · rcases Nat.lt_or_ge b 51247840 with h33 | h33
          · rcases Nat.lt_or_ge b 51247830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0783 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0784 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0785 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51247870 with h36 | h36
          · rcases Nat.lt_or_ge b 51247860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0786 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0787 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0788 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51247940 with h43 | h43
      · rcases Nat.lt_or_ge b 51247910 with h40 | h40
        · rcases Nat.lt_or_ge b 51247900 with h39 | h39
          · rcases Nat.lt_or_ge b 51247890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0789 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0790 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0791 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51247930 with h42 | h42
          · rcases Nat.lt_or_ge b 51247920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0792 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0793 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0794 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51247970 with h46 | h46
        · rcases Nat.lt_or_ge b 51247960 with h45 | h45
          · rcases Nat.lt_or_ge b 51247950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0795 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0796 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0797 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51247990 with h48 | h48
          · rcases Nat.lt_or_ge b 51247980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0798 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0799 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0800 b hb (by omega) (by omega)
