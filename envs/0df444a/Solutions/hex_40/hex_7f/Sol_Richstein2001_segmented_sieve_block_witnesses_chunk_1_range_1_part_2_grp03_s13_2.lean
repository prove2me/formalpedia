-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:55:50.784165+00:00
-- url     : https://prove2.me/submissions/7988fc34-a2d0-4d46-b16f-f6009b3c4259

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_01.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0601
import Theorems.hex_f6.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0602
import Theorems.hex_a3.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0603
import Theorems.hex_87.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0604
import Theorems.hex_2f.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0605
import Theorems.hex_99.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0606
import Theorems.hex_fd.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0607
import Theorems.hex_88.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0608
import Theorems.hex_2d.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0609
import Theorems.hex_ca.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0610
import Theorems.hex_cf.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0611
import Theorems.hex_8b.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0612
import Theorems.hex_a2.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0613
import Theorems.hex_f6.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0614
import Theorems.hex_bc.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0615
import Theorems.hex_f6.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0616
import Theorems.hex_95.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0617
import Theorems.hex_cc.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0618
import Theorems.hex_90.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0619
import Theorems.hex_47.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0620
import Theorems.hex_d5.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0621
import Theorems.hex_3e.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0622
import Theorems.hex_34.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0623
import Theorems.hex_88.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0624
import Theorems.hex_80.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0625
import Theorems.hex_10.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0626
import Theorems.hex_cf.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0627
import Theorems.hex_fc.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0628
import Theorems.hex_5d.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0629
import Theorems.hex_26.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0630
import Theorems.hex_8b.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0631
import Theorems.hex_14.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0632
import Theorems.hex_42.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0633
import Theorems.hex_56.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0634
import Theorems.hex_ff.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0635
import Theorems.hex_03.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0636
import Theorems.hex_aa.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0637
import Theorems.hex_f8.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0638
import Theorems.hex_51.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0639
import Theorems.hex_40.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0640
import Theorems.hex_cf.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0641
import Theorems.hex_44.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0642
import Theorems.hex_a9.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0643
import Theorems.hex_f0.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0644
import Theorems.hex_b6.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0645
import Theorems.hex_ae.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0646
import Theorems.hex_1f.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0647
import Theorems.hex_e6.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0648
import Theorems.hex_76.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0649
import Theorems.hex_0a.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0650

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51086000 <= b) (hhi : b < 51086500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51086250 : b < 51086250 then
    if h_51086120 : b < 51086120 then
      if h_51086060 : b < 51086060 then
        if h_51086030 : b < 51086030 then
          if h_51086010 : b < 51086010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0601 b hb (by omega) (by omega)
          else
            if h_51086020 : b < 51086020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0602 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0603 b hb (by omega) (by omega)
        else
          if h_51086040 : b < 51086040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0604 b hb (by omega) (by omega)
          else
            if h_51086050 : b < 51086050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0605 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0606 b hb (by omega) (by omega)
      else
        if h_51086090 : b < 51086090 then
          if h_51086070 : b < 51086070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0607 b hb (by omega) (by omega)
          else
            if h_51086080 : b < 51086080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0608 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0609 b hb (by omega) (by omega)
        else
          if h_51086100 : b < 51086100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0610 b hb (by omega) (by omega)
          else
            if h_51086110 : b < 51086110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0611 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0612 b hb (by omega) (by omega)
    else
      if h_51086180 : b < 51086180 then
        if h_51086150 : b < 51086150 then
          if h_51086130 : b < 51086130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0613 b hb (by omega) (by omega)
          else
            if h_51086140 : b < 51086140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0614 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0615 b hb (by omega) (by omega)
        else
          if h_51086160 : b < 51086160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0616 b hb (by omega) (by omega)
          else
            if h_51086170 : b < 51086170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0617 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0618 b hb (by omega) (by omega)
      else
        if h_51086210 : b < 51086210 then
          if h_51086190 : b < 51086190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0619 b hb (by omega) (by omega)
          else
            if h_51086200 : b < 51086200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0620 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0621 b hb (by omega) (by omega)
        else
          if h_51086230 : b < 51086230 then
            if h_51086220 : b < 51086220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0622 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0623 b hb (by omega) (by omega)
          else
            if h_51086240 : b < 51086240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0624 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0625 b hb (by omega) (by omega)
  else
    if h_51086370 : b < 51086370 then
      if h_51086310 : b < 51086310 then
        if h_51086280 : b < 51086280 then
          if h_51086260 : b < 51086260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0626 b hb (by omega) (by omega)
          else
            if h_51086270 : b < 51086270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0627 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0628 b hb (by omega) (by omega)
        else
          if h_51086290 : b < 51086290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0629 b hb (by omega) (by omega)
          else
            if h_51086300 : b < 51086300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0630 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0631 b hb (by omega) (by omega)
      else
        if h_51086340 : b < 51086340 then
          if h_51086320 : b < 51086320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0632 b hb (by omega) (by omega)
          else
            if h_51086330 : b < 51086330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0633 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0634 b hb (by omega) (by omega)
        else
          if h_51086350 : b < 51086350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0635 b hb (by omega) (by omega)
          else
            if h_51086360 : b < 51086360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0636 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0637 b hb (by omega) (by omega)
    else
      if h_51086430 : b < 51086430 then
        if h_51086400 : b < 51086400 then
          if h_51086380 : b < 51086380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0638 b hb (by omega) (by omega)
          else
            if h_51086390 : b < 51086390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0639 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0640 b hb (by omega) (by omega)
        else
          if h_51086410 : b < 51086410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0641 b hb (by omega) (by omega)
          else
            if h_51086420 : b < 51086420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0642 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0643 b hb (by omega) (by omega)
      else
        if h_51086460 : b < 51086460 then
          if h_51086440 : b < 51086440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0644 b hb (by omega) (by omega)
          else
            if h_51086450 : b < 51086450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0645 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0646 b hb (by omega) (by omega)
        else
          if h_51086480 : b < 51086480 then
            if h_51086470 : b < 51086470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0647 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0648 b hb (by omega) (by omega)
          else
            if h_51086490 : b < 51086490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0649 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k0650 b hb (by omega) (by omega)
