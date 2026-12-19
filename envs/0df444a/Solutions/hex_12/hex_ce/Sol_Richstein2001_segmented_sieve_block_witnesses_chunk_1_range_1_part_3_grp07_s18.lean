-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s18
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T22:55:16.829867+00:00
-- url     : https://prove2.me/submissions/c6f6900a-0254-4c2a-a44f-75c6ed9fa95c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a3.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0426
import Theorems.hex_bb.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0427
import Theorems.hex_64.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0428
import Theorems.hex_da.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0429
import Theorems.hex_8b.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0430
import Theorems.hex_9d.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0431
import Theorems.hex_8c.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0432
import Theorems.hex_dc.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0433
import Theorems.hex_52.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0434
import Theorems.hex_5b.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0435
import Theorems.hex_5a.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0436
import Theorems.hex_24.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0437
import Theorems.hex_74.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0438
import Theorems.hex_ea.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0439
import Theorems.hex_98.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0440
import Theorems.hex_94.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0441
import Theorems.hex_be.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0442
import Theorems.hex_91.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0443
import Theorems.hex_1a.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0444
import Theorems.hex_7b.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0445
import Theorems.hex_54.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0446
import Theorems.hex_33.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0447
import Theorems.hex_90.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0448
import Theorems.hex_9f.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0449
import Theorems.hex_0d.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0450

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s18` (blocks [52248500, 52249000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52248500 <= b) (hhi : b < 52249000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52248760 with h12 | h12
  · rcases Nat.lt_or_ge b 52248640 with h6 | h6
    · rcases Nat.lt_or_ge b 52248580 with h3 | h3
      · rcases Nat.lt_or_ge b 52248540 with h1 | h1
        · rcases Nat.lt_or_ge b 52248520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0426 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0427 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52248560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0428 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0429 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52248620 with h5 | h5
        · rcases Nat.lt_or_ge b 52248600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0430 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0431 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0432 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52248700 with h9 | h9
      · rcases Nat.lt_or_ge b 52248680 with h8 | h8
        · rcases Nat.lt_or_ge b 52248660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0433 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0434 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0435 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52248740 with h11 | h11
        · rcases Nat.lt_or_ge b 52248720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0436 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0437 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0438 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52248880 with h18 | h18
    · rcases Nat.lt_or_ge b 52248820 with h15 | h15
      · rcases Nat.lt_or_ge b 52248800 with h14 | h14
        · rcases Nat.lt_or_ge b 52248780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0439 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0440 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0441 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52248860 with h17 | h17
        · rcases Nat.lt_or_ge b 52248840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0442 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0443 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0444 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52248940 with h21 | h21
      · rcases Nat.lt_or_ge b 52248920 with h20 | h20
        · rcases Nat.lt_or_ge b 52248900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0445 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0446 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0447 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52248980 with h23 | h23
        · rcases Nat.lt_or_ge b 52248960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0448 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0449 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0450 b hb (by omega) (by omega)
