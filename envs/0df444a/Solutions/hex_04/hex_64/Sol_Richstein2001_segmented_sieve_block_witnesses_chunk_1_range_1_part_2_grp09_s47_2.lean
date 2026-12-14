-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s47
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:14:45.504064+00:00
-- url     : https://prove2.me/submissions/1e411855-6bad-419f-8a05-e325425c641d

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d7.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2301
import Theorems.hex_9e.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2302
import Theorems.hex_7e.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2303
import Theorems.hex_6a.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2304
import Theorems.hex_45.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2305
import Theorems.hex_77.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2306
import Theorems.hex_82.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2307
import Theorems.hex_5c.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2308
import Theorems.hex_59.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2309
import Theorems.hex_5e.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2310
import Theorems.hex_13.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2311
import Theorems.hex_af.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2312
import Theorems.hex_17.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2313
import Theorems.hex_ab.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2314
import Theorems.hex_af.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2315
import Theorems.hex_c6.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2316
import Theorems.hex_1a.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2317
import Theorems.hex_4c.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2318
import Theorems.hex_4b.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2319
import Theorems.hex_4b.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2320
import Theorems.hex_6a.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2321
import Theorems.hex_7b.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2322
import Theorems.hex_06.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2323
import Theorems.hex_da.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2324
import Theorems.hex_4a.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2325
import Theorems.hex_a2.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2326
import Theorems.hex_b4.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2327
import Theorems.hex_4c.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2328
import Theorems.hex_4f.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2329
import Theorems.hex_53.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2330
import Theorems.hex_87.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2331
import Theorems.hex_e8.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2332
import Theorems.hex_33.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2333
import Theorems.hex_10.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2334
import Theorems.hex_5f.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2335
import Theorems.hex_53.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2336
import Theorems.hex_b3.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2337
import Theorems.hex_40.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2338
import Theorems.hex_61.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2339
import Theorems.hex_b2.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2340
import Theorems.hex_ac.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2341
import Theorems.hex_d9.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2342
import Theorems.hex_ea.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2343
import Theorems.hex_87.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2344
import Theorems.hex_c8.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2345
import Theorems.hex_28.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2346
import Theorems.hex_bc.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2347
import Theorems.hex_db.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2348
import Theorems.hex_10.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2349
import Theorems.hex_1b.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51343000 <= b) (hhi : b < 51343500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51343250 : b < 51343250 then
    if h_51343120 : b < 51343120 then
      if h_51343060 : b < 51343060 then
        if h_51343030 : b < 51343030 then
          if h_51343010 : b < 51343010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2301 b hb (by omega) (by omega)
          else
            if h_51343020 : b < 51343020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2303 b hb (by omega) (by omega)
        else
          if h_51343040 : b < 51343040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2304 b hb (by omega) (by omega)
          else
            if h_51343050 : b < 51343050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2306 b hb (by omega) (by omega)
      else
        if h_51343090 : b < 51343090 then
          if h_51343070 : b < 51343070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2307 b hb (by omega) (by omega)
          else
            if h_51343080 : b < 51343080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2309 b hb (by omega) (by omega)
        else
          if h_51343100 : b < 51343100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2310 b hb (by omega) (by omega)
          else
            if h_51343110 : b < 51343110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2312 b hb (by omega) (by omega)
    else
      if h_51343180 : b < 51343180 then
        if h_51343150 : b < 51343150 then
          if h_51343130 : b < 51343130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2313 b hb (by omega) (by omega)
          else
            if h_51343140 : b < 51343140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2315 b hb (by omega) (by omega)
        else
          if h_51343160 : b < 51343160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2316 b hb (by omega) (by omega)
          else
            if h_51343170 : b < 51343170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2318 b hb (by omega) (by omega)
      else
        if h_51343210 : b < 51343210 then
          if h_51343190 : b < 51343190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2319 b hb (by omega) (by omega)
          else
            if h_51343200 : b < 51343200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2321 b hb (by omega) (by omega)
        else
          if h_51343230 : b < 51343230 then
            if h_51343220 : b < 51343220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2323 b hb (by omega) (by omega)
          else
            if h_51343240 : b < 51343240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2325 b hb (by omega) (by omega)
  else
    if h_51343370 : b < 51343370 then
      if h_51343310 : b < 51343310 then
        if h_51343280 : b < 51343280 then
          if h_51343260 : b < 51343260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2326 b hb (by omega) (by omega)
          else
            if h_51343270 : b < 51343270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2328 b hb (by omega) (by omega)
        else
          if h_51343290 : b < 51343290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2329 b hb (by omega) (by omega)
          else
            if h_51343300 : b < 51343300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2331 b hb (by omega) (by omega)
      else
        if h_51343340 : b < 51343340 then
          if h_51343320 : b < 51343320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2332 b hb (by omega) (by omega)
          else
            if h_51343330 : b < 51343330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2334 b hb (by omega) (by omega)
        else
          if h_51343350 : b < 51343350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2335 b hb (by omega) (by omega)
          else
            if h_51343360 : b < 51343360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2337 b hb (by omega) (by omega)
    else
      if h_51343430 : b < 51343430 then
        if h_51343400 : b < 51343400 then
          if h_51343380 : b < 51343380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2338 b hb (by omega) (by omega)
          else
            if h_51343390 : b < 51343390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2340 b hb (by omega) (by omega)
        else
          if h_51343410 : b < 51343410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2341 b hb (by omega) (by omega)
          else
            if h_51343420 : b < 51343420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2343 b hb (by omega) (by omega)
      else
        if h_51343460 : b < 51343460 then
          if h_51343440 : b < 51343440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2344 b hb (by omega) (by omega)
          else
            if h_51343450 : b < 51343450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2346 b hb (by omega) (by omega)
        else
          if h_51343480 : b < 51343480 then
            if h_51343470 : b < 51343470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2348 b hb (by omega) (by omega)
          else
            if h_51343490 : b < 51343490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k2350 b hb (by omega) (by omega)
