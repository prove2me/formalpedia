-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_s07
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:57:39.191741+00:00
-- url     : https://prove2.me/submissions/4122fd6d-7a19-4762-a2ce-e90491056463

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_38.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0301
import Theorems.hex_e8.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0302
import Theorems.hex_8f.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0303
import Theorems.hex_ec.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0304
import Theorems.hex_e7.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0305
import Theorems.hex_df.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0306
import Theorems.hex_86.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0307
import Theorems.hex_79.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0308
import Theorems.hex_24.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0309
import Theorems.hex_4d.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0310
import Theorems.hex_ec.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0311
import Theorems.hex_c7.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0312
import Theorems.hex_6a.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0313
import Theorems.hex_71.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0314
import Theorems.hex_a5.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0315
import Theorems.hex_88.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0316
import Theorems.hex_01.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0317
import Theorems.hex_ee.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0318
import Theorems.hex_80.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0319
import Theorems.hex_a0.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0320
import Theorems.hex_15.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0321
import Theorems.hex_27.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0322
import Theorems.hex_1c.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0323
import Theorems.hex_03.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0324
import Theorems.hex_13.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0325
import Theorems.hex_77.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0326
import Theorems.hex_ad.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0327
import Theorems.hex_9b.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0328
import Theorems.hex_ae.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0329
import Theorems.hex_75.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0330
import Theorems.hex_1a.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0331
import Theorems.hex_66.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0332
import Theorems.hex_bd.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0333
import Theorems.hex_d3.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0334
import Theorems.hex_46.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0335
import Theorems.hex_8a.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0336
import Theorems.hex_ff.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0337
import Theorems.hex_fa.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0338
import Theorems.hex_2b.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0339
import Theorems.hex_92.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0340
import Theorems.hex_42.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0341
import Theorems.hex_67.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0342
import Theorems.hex_36.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0343
import Theorems.hex_7e.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0344
import Theorems.hex_bd.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0345
import Theorems.hex_9b.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0346
import Theorems.hex_2f.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0347
import Theorems.hex_84.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0348
import Theorems.hex_bd.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0349
import Theorems.hex_79.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51763000 <= b) (hhi : b < 51763500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51763250 : b < 51763250 then
    if h_51763120 : b < 51763120 then
      if h_51763060 : b < 51763060 then
        if h_51763030 : b < 51763030 then
          if h_51763010 : b < 51763010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0301 b hb (by omega) (by omega)
          else
            if h_51763020 : b < 51763020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0303 b hb (by omega) (by omega)
        else
          if h_51763040 : b < 51763040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0304 b hb (by omega) (by omega)
          else
            if h_51763050 : b < 51763050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0306 b hb (by omega) (by omega)
      else
        if h_51763090 : b < 51763090 then
          if h_51763070 : b < 51763070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0307 b hb (by omega) (by omega)
          else
            if h_51763080 : b < 51763080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0309 b hb (by omega) (by omega)
        else
          if h_51763100 : b < 51763100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0310 b hb (by omega) (by omega)
          else
            if h_51763110 : b < 51763110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0312 b hb (by omega) (by omega)
    else
      if h_51763180 : b < 51763180 then
        if h_51763150 : b < 51763150 then
          if h_51763130 : b < 51763130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0313 b hb (by omega) (by omega)
          else
            if h_51763140 : b < 51763140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0315 b hb (by omega) (by omega)
        else
          if h_51763160 : b < 51763160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0316 b hb (by omega) (by omega)
          else
            if h_51763170 : b < 51763170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0318 b hb (by omega) (by omega)
      else
        if h_51763210 : b < 51763210 then
          if h_51763190 : b < 51763190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0319 b hb (by omega) (by omega)
          else
            if h_51763200 : b < 51763200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0321 b hb (by omega) (by omega)
        else
          if h_51763230 : b < 51763230 then
            if h_51763220 : b < 51763220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0323 b hb (by omega) (by omega)
          else
            if h_51763240 : b < 51763240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0325 b hb (by omega) (by omega)
  else
    if h_51763370 : b < 51763370 then
      if h_51763310 : b < 51763310 then
        if h_51763280 : b < 51763280 then
          if h_51763260 : b < 51763260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0326 b hb (by omega) (by omega)
          else
            if h_51763270 : b < 51763270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0328 b hb (by omega) (by omega)
        else
          if h_51763290 : b < 51763290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0329 b hb (by omega) (by omega)
          else
            if h_51763300 : b < 51763300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0331 b hb (by omega) (by omega)
      else
        if h_51763340 : b < 51763340 then
          if h_51763320 : b < 51763320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0332 b hb (by omega) (by omega)
          else
            if h_51763330 : b < 51763330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0334 b hb (by omega) (by omega)
        else
          if h_51763350 : b < 51763350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0335 b hb (by omega) (by omega)
          else
            if h_51763360 : b < 51763360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0337 b hb (by omega) (by omega)
    else
      if h_51763430 : b < 51763430 then
        if h_51763400 : b < 51763400 then
          if h_51763380 : b < 51763380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0338 b hb (by omega) (by omega)
          else
            if h_51763390 : b < 51763390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0340 b hb (by omega) (by omega)
        else
          if h_51763410 : b < 51763410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0341 b hb (by omega) (by omega)
          else
            if h_51763420 : b < 51763420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0343 b hb (by omega) (by omega)
      else
        if h_51763460 : b < 51763460 then
          if h_51763440 : b < 51763440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0344 b hb (by omega) (by omega)
          else
            if h_51763450 : b < 51763450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0346 b hb (by omega) (by omega)
        else
          if h_51763480 : b < 51763480 then
            if h_51763470 : b < 51763470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0348 b hb (by omega) (by omega)
          else
            if h_51763490 : b < 51763490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k0350 b hb (by omega) (by omega)
