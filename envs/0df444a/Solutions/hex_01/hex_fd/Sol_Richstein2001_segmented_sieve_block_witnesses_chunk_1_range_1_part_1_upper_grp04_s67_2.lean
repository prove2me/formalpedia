-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s67
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:59:45.933737+00:00
-- url     : https://prove2.me/submissions/1a7692a3-e2d6-4919-b91b-db181ce1f908

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_61.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3301
import Theorems.hex_50.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3302
import Theorems.hex_6d.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3303
import Theorems.hex_64.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3304
import Theorems.hex_4d.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3305
import Theorems.hex_67.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3306
import Theorems.hex_9d.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3307
import Theorems.hex_05.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3308
import Theorems.hex_99.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3309
import Theorems.hex_65.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3310
import Theorems.hex_8e.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3311
import Theorems.hex_cb.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3312
import Theorems.hex_67.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3313
import Theorems.hex_c2.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3314
import Theorems.hex_9f.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3315
import Theorems.hex_14.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3316
import Theorems.hex_da.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3317
import Theorems.hex_cf.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3318
import Theorems.hex_f6.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3319
import Theorems.hex_4e.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3320
import Theorems.hex_46.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3321
import Theorems.hex_84.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3322
import Theorems.hex_ac.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3323
import Theorems.hex_1d.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3324
import Theorems.hex_5b.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3325
import Theorems.hex_7e.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3326
import Theorems.hex_97.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3327
import Theorems.hex_d1.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3328
import Theorems.hex_9e.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3329
import Theorems.hex_f4.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3330
import Theorems.hex_31.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3331
import Theorems.hex_1a.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3332
import Theorems.hex_6f.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3333
import Theorems.hex_78.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3334
import Theorems.hex_b8.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3335
import Theorems.hex_3e.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3336
import Theorems.hex_20.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3337
import Theorems.hex_5c.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3338
import Theorems.hex_36.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3339
import Theorems.hex_c9.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3340
import Theorems.hex_9b.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3341
import Theorems.hex_cb.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3342
import Theorems.hex_4a.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3343
import Theorems.hex_39.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3344
import Theorems.hex_c6.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3345
import Theorems.hex_b6.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3346
import Theorems.hex_fd.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3347
import Theorems.hex_4d.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3348
import Theorems.hex_a9.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3349
import Theorems.hex_b0.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50191500 <= b) (hhi : b < 50192000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50191750 : b < 50191750 then
    if h_50191620 : b < 50191620 then
      if h_50191560 : b < 50191560 then
        if h_50191530 : b < 50191530 then
          if h_50191510 : b < 50191510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3301 b hb (by omega) (by omega)
          else
            if h_50191520 : b < 50191520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3303 b hb (by omega) (by omega)
        else
          if h_50191540 : b < 50191540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3304 b hb (by omega) (by omega)
          else
            if h_50191550 : b < 50191550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3306 b hb (by omega) (by omega)
      else
        if h_50191590 : b < 50191590 then
          if h_50191570 : b < 50191570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3307 b hb (by omega) (by omega)
          else
            if h_50191580 : b < 50191580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3309 b hb (by omega) (by omega)
        else
          if h_50191600 : b < 50191600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3310 b hb (by omega) (by omega)
          else
            if h_50191610 : b < 50191610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3312 b hb (by omega) (by omega)
    else
      if h_50191680 : b < 50191680 then
        if h_50191650 : b < 50191650 then
          if h_50191630 : b < 50191630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3313 b hb (by omega) (by omega)
          else
            if h_50191640 : b < 50191640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3315 b hb (by omega) (by omega)
        else
          if h_50191660 : b < 50191660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3316 b hb (by omega) (by omega)
          else
            if h_50191670 : b < 50191670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3318 b hb (by omega) (by omega)
      else
        if h_50191710 : b < 50191710 then
          if h_50191690 : b < 50191690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3319 b hb (by omega) (by omega)
          else
            if h_50191700 : b < 50191700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3321 b hb (by omega) (by omega)
        else
          if h_50191730 : b < 50191730 then
            if h_50191720 : b < 50191720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3323 b hb (by omega) (by omega)
          else
            if h_50191740 : b < 50191740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3325 b hb (by omega) (by omega)
  else
    if h_50191870 : b < 50191870 then
      if h_50191810 : b < 50191810 then
        if h_50191780 : b < 50191780 then
          if h_50191760 : b < 50191760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3326 b hb (by omega) (by omega)
          else
            if h_50191770 : b < 50191770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3328 b hb (by omega) (by omega)
        else
          if h_50191790 : b < 50191790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3329 b hb (by omega) (by omega)
          else
            if h_50191800 : b < 50191800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3331 b hb (by omega) (by omega)
      else
        if h_50191840 : b < 50191840 then
          if h_50191820 : b < 50191820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3332 b hb (by omega) (by omega)
          else
            if h_50191830 : b < 50191830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3334 b hb (by omega) (by omega)
        else
          if h_50191850 : b < 50191850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3335 b hb (by omega) (by omega)
          else
            if h_50191860 : b < 50191860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3337 b hb (by omega) (by omega)
    else
      if h_50191930 : b < 50191930 then
        if h_50191900 : b < 50191900 then
          if h_50191880 : b < 50191880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3338 b hb (by omega) (by omega)
          else
            if h_50191890 : b < 50191890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3340 b hb (by omega) (by omega)
        else
          if h_50191910 : b < 50191910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3341 b hb (by omega) (by omega)
          else
            if h_50191920 : b < 50191920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3343 b hb (by omega) (by omega)
      else
        if h_50191960 : b < 50191960 then
          if h_50191940 : b < 50191940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3344 b hb (by omega) (by omega)
          else
            if h_50191950 : b < 50191950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3346 b hb (by omega) (by omega)
        else
          if h_50191980 : b < 50191980 then
            if h_50191970 : b < 50191970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3348 b hb (by omega) (by omega)
          else
            if h_50191990 : b < 50191990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3350 b hb (by omega) (by omega)
