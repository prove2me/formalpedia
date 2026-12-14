-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s68
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:14:22.815652+00:00
-- url     : https://prove2.me/submissions/55c82e81-e1f1-4f85-a28a-1dec04b5d28e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ca.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3351
import Theorems.hex_e1.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3352
import Theorems.hex_dd.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3353
import Theorems.hex_fc.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3354
import Theorems.hex_4b.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3355
import Theorems.hex_69.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3356
import Theorems.hex_d9.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3357
import Theorems.hex_cb.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3358
import Theorems.hex_07.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3359
import Theorems.hex_86.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3360
import Theorems.hex_75.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3361
import Theorems.hex_4a.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3362
import Theorems.hex_68.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3363
import Theorems.hex_fc.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3364
import Theorems.hex_e5.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3365
import Theorems.hex_00.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3366
import Theorems.hex_9d.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3367
import Theorems.hex_3d.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3368
import Theorems.hex_36.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3369
import Theorems.hex_2d.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3370
import Theorems.hex_55.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3371
import Theorems.hex_2d.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3372
import Theorems.hex_10.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3373
import Theorems.hex_66.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3374
import Theorems.hex_c6.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3375
import Theorems.hex_ff.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3376
import Theorems.hex_b7.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3377
import Theorems.hex_ce.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3378
import Theorems.hex_f2.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3379
import Theorems.hex_6c.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3380
import Theorems.hex_dd.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3381
import Theorems.hex_cb.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3382
import Theorems.hex_a3.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3383
import Theorems.hex_2c.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3384
import Theorems.hex_9e.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3385
import Theorems.hex_1f.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3386
import Theorems.hex_8f.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3387
import Theorems.hex_df.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3388
import Theorems.hex_cb.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3389
import Theorems.hex_58.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3390
import Theorems.hex_37.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3391
import Theorems.hex_91.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3392
import Theorems.hex_cb.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3393
import Theorems.hex_ce.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3394
import Theorems.hex_29.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3395
import Theorems.hex_30.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3396
import Theorems.hex_0c.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3397
import Theorems.hex_6b.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3398
import Theorems.hex_93.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3399
import Theorems.hex_1c.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3400

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51353500 <= b) (hhi : b < 51354000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51353750 : b < 51353750 then
    if h_51353620 : b < 51353620 then
      if h_51353560 : b < 51353560 then
        if h_51353530 : b < 51353530 then
          if h_51353510 : b < 51353510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3351 b hb (by omega) (by omega)
          else
            if h_51353520 : b < 51353520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3352 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3353 b hb (by omega) (by omega)
        else
          if h_51353540 : b < 51353540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3354 b hb (by omega) (by omega)
          else
            if h_51353550 : b < 51353550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3355 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3356 b hb (by omega) (by omega)
      else
        if h_51353590 : b < 51353590 then
          if h_51353570 : b < 51353570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3357 b hb (by omega) (by omega)
          else
            if h_51353580 : b < 51353580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3358 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3359 b hb (by omega) (by omega)
        else
          if h_51353600 : b < 51353600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3360 b hb (by omega) (by omega)
          else
            if h_51353610 : b < 51353610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3361 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3362 b hb (by omega) (by omega)
    else
      if h_51353680 : b < 51353680 then
        if h_51353650 : b < 51353650 then
          if h_51353630 : b < 51353630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3363 b hb (by omega) (by omega)
          else
            if h_51353640 : b < 51353640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3364 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3365 b hb (by omega) (by omega)
        else
          if h_51353660 : b < 51353660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3366 b hb (by omega) (by omega)
          else
            if h_51353670 : b < 51353670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3367 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3368 b hb (by omega) (by omega)
      else
        if h_51353710 : b < 51353710 then
          if h_51353690 : b < 51353690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3369 b hb (by omega) (by omega)
          else
            if h_51353700 : b < 51353700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3370 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3371 b hb (by omega) (by omega)
        else
          if h_51353730 : b < 51353730 then
            if h_51353720 : b < 51353720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3372 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3373 b hb (by omega) (by omega)
          else
            if h_51353740 : b < 51353740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3374 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3375 b hb (by omega) (by omega)
  else
    if h_51353870 : b < 51353870 then
      if h_51353810 : b < 51353810 then
        if h_51353780 : b < 51353780 then
          if h_51353760 : b < 51353760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3376 b hb (by omega) (by omega)
          else
            if h_51353770 : b < 51353770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3377 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3378 b hb (by omega) (by omega)
        else
          if h_51353790 : b < 51353790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3379 b hb (by omega) (by omega)
          else
            if h_51353800 : b < 51353800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3380 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3381 b hb (by omega) (by omega)
      else
        if h_51353840 : b < 51353840 then
          if h_51353820 : b < 51353820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3382 b hb (by omega) (by omega)
          else
            if h_51353830 : b < 51353830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3383 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3384 b hb (by omega) (by omega)
        else
          if h_51353850 : b < 51353850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3385 b hb (by omega) (by omega)
          else
            if h_51353860 : b < 51353860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3386 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3387 b hb (by omega) (by omega)
    else
      if h_51353930 : b < 51353930 then
        if h_51353900 : b < 51353900 then
          if h_51353880 : b < 51353880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3388 b hb (by omega) (by omega)
          else
            if h_51353890 : b < 51353890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3389 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3390 b hb (by omega) (by omega)
        else
          if h_51353910 : b < 51353910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3391 b hb (by omega) (by omega)
          else
            if h_51353920 : b < 51353920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3392 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3393 b hb (by omega) (by omega)
      else
        if h_51353960 : b < 51353960 then
          if h_51353940 : b < 51353940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3394 b hb (by omega) (by omega)
          else
            if h_51353950 : b < 51353950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3395 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3396 b hb (by omega) (by omega)
        else
          if h_51353980 : b < 51353980 then
            if h_51353970 : b < 51353970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3397 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3398 b hb (by omega) (by omega)
          else
            if h_51353990 : b < 51353990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3399 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3400 b hb (by omega) (by omega)
