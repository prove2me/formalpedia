-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_s68
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-03T03:19:09.95752+00:00
-- url     : https://prove2.me/submissions/9899725a-ea07-4d70-a866-5d15c9979198

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_51.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3351
import Theorems.hex_6b.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3352
import Theorems.hex_81.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3353
import Theorems.hex_f7.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3354
import Theorems.hex_4b.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3355
import Theorems.hex_05.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3356
import Theorems.hex_c1.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3357
import Theorems.hex_fe.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3358
import Theorems.hex_0f.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3359
import Theorems.hex_db.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3360
import Theorems.hex_4c.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3361
import Theorems.hex_94.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3362
import Theorems.hex_18.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3363
import Theorems.hex_a4.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3364
import Theorems.hex_b8.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3365
import Theorems.hex_fe.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3366
import Theorems.hex_94.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3367
import Theorems.hex_3c.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3368
import Theorems.hex_c5.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3369
import Theorems.hex_5d.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3370
import Theorems.hex_f4.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3371
import Theorems.hex_7f.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3372
import Theorems.hex_a2.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3373
import Theorems.hex_61.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3374
import Theorems.hex_40.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3375
import Theorems.hex_88.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3376
import Theorems.hex_83.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3377
import Theorems.hex_10.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3378
import Theorems.hex_c9.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3379
import Theorems.hex_cd.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3380
import Theorems.hex_8d.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3381
import Theorems.hex_13.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3382
import Theorems.hex_c3.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3383
import Theorems.hex_05.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3384
import Theorems.hex_15.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3385
import Theorems.hex_ce.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3386
import Theorems.hex_76.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3387
import Theorems.hex_fc.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3388
import Theorems.hex_c4.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3389
import Theorems.hex_7a.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3390
import Theorems.hex_ea.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3391
import Theorems.hex_af.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3392
import Theorems.hex_23.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3393
import Theorems.hex_10.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3394
import Theorems.hex_3d.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3395
import Theorems.hex_fe.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3396
import Theorems.hex_ea.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3397
import Theorems.hex_db.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3398
import Theorems.hex_c9.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3399
import Theorems.hex_89.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3400

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_s68` (blocks [50291000, 50291500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50291000 <= b) (hhi : b < 50291500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50291250 with h24 | h24
  · rcases Nat.lt_or_ge b 50291130 with h12 | h12
    · rcases Nat.lt_or_ge b 50291070 with h6 | h6
      · rcases Nat.lt_or_ge b 50291040 with h3 | h3
        · rcases Nat.lt_or_ge b 50291020 with h1 | h1
          · rcases Nat.lt_or_ge b 50291010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3351 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3352 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50291030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3353 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3354 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50291060 with h5 | h5
          · rcases Nat.lt_or_ge b 50291050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3355 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3356 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3357 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50291100 with h9 | h9
        · rcases Nat.lt_or_ge b 50291090 with h8 | h8
          · rcases Nat.lt_or_ge b 50291080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3358 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3359 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3360 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50291120 with h11 | h11
          · rcases Nat.lt_or_ge b 50291110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3361 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3362 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3363 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50291190 with h18 | h18
      · rcases Nat.lt_or_ge b 50291160 with h15 | h15
        · rcases Nat.lt_or_ge b 50291150 with h14 | h14
          · rcases Nat.lt_or_ge b 50291140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3364 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3365 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3366 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50291180 with h17 | h17
          · rcases Nat.lt_or_ge b 50291170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3367 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3368 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3369 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50291220 with h21 | h21
        · rcases Nat.lt_or_ge b 50291210 with h20 | h20
          · rcases Nat.lt_or_ge b 50291200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3370 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3371 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3372 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50291240 with h23 | h23
          · rcases Nat.lt_or_ge b 50291230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3373 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3374 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3375 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50291380 with h37 | h37
    · rcases Nat.lt_or_ge b 50291320 with h31 | h31
      · rcases Nat.lt_or_ge b 50291290 with h28 | h28
        · rcases Nat.lt_or_ge b 50291270 with h26 | h26
          · rcases Nat.lt_or_ge b 50291260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3376 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3377 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50291280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3378 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3379 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50291310 with h30 | h30
          · rcases Nat.lt_or_ge b 50291300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3380 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3381 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3382 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50291350 with h34 | h34
        · rcases Nat.lt_or_ge b 50291340 with h33 | h33
          · rcases Nat.lt_or_ge b 50291330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3383 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3384 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3385 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50291370 with h36 | h36
          · rcases Nat.lt_or_ge b 50291360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3386 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3387 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3388 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50291440 with h43 | h43
      · rcases Nat.lt_or_ge b 50291410 with h40 | h40
        · rcases Nat.lt_or_ge b 50291400 with h39 | h39
          · rcases Nat.lt_or_ge b 50291390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3389 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3390 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3391 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50291430 with h42 | h42
          · rcases Nat.lt_or_ge b 50291420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3392 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3393 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3394 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50291470 with h46 | h46
        · rcases Nat.lt_or_ge b 50291460 with h45 | h45
          · rcases Nat.lt_or_ge b 50291450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3395 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3396 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3397 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50291490 with h48 | h48
          · rcases Nat.lt_or_ge b 50291480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3398 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3399 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3400 b hb (by omega) (by omega)
