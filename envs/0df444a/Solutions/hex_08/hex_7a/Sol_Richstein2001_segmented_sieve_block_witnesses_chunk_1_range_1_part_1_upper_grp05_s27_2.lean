-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_s27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:03:50.663065+00:00
-- url     : https://prove2.me/submissions/a5977fed-df2b-4208-a286-984d894ea604

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_52.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1301
import Theorems.hex_d4.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1302
import Theorems.hex_05.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1303
import Theorems.hex_93.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1304
import Theorems.hex_23.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1305
import Theorems.hex_a8.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1306
import Theorems.hex_b8.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1307
import Theorems.hex_3b.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1308
import Theorems.hex_6d.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1309
import Theorems.hex_7a.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1310
import Theorems.hex_33.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1311
import Theorems.hex_90.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1312
import Theorems.hex_d8.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1313
import Theorems.hex_92.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1314
import Theorems.hex_19.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1315
import Theorems.hex_90.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1316
import Theorems.hex_18.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1317
import Theorems.hex_13.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1318
import Theorems.hex_7e.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1319
import Theorems.hex_d1.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1320
import Theorems.hex_20.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1321
import Theorems.hex_e4.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1322
import Theorems.hex_ee.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1323
import Theorems.hex_ab.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1324
import Theorems.hex_22.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1325
import Theorems.hex_99.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1326
import Theorems.hex_c4.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1327
import Theorems.hex_7b.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1328
import Theorems.hex_d5.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1329
import Theorems.hex_fb.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1330
import Theorems.hex_4c.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1331
import Theorems.hex_3b.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1332
import Theorems.hex_0a.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1333
import Theorems.hex_6b.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1334
import Theorems.hex_79.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1335
import Theorems.hex_5e.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1336
import Theorems.hex_f4.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1337
import Theorems.hex_dc.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1338
import Theorems.hex_7c.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1339
import Theorems.hex_86.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1340
import Theorems.hex_88.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1341
import Theorems.hex_aa.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1342
import Theorems.hex_48.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1343
import Theorems.hex_29.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1344
import Theorems.hex_c8.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1345
import Theorems.hex_21.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1346
import Theorems.hex_f6.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1347
import Theorems.hex_3d.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1348
import Theorems.hex_9c.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1349
import Theorems.hex_c1.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50221000 <= b) (hhi : b < 50221500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50221250 : b < 50221250 then
    if h_50221120 : b < 50221120 then
      if h_50221060 : b < 50221060 then
        if h_50221030 : b < 50221030 then
          if h_50221010 : b < 50221010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1301 b hb (by omega) (by omega)
          else
            if h_50221020 : b < 50221020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1303 b hb (by omega) (by omega)
        else
          if h_50221040 : b < 50221040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1304 b hb (by omega) (by omega)
          else
            if h_50221050 : b < 50221050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1306 b hb (by omega) (by omega)
      else
        if h_50221090 : b < 50221090 then
          if h_50221070 : b < 50221070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1307 b hb (by omega) (by omega)
          else
            if h_50221080 : b < 50221080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1309 b hb (by omega) (by omega)
        else
          if h_50221100 : b < 50221100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1310 b hb (by omega) (by omega)
          else
            if h_50221110 : b < 50221110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1312 b hb (by omega) (by omega)
    else
      if h_50221180 : b < 50221180 then
        if h_50221150 : b < 50221150 then
          if h_50221130 : b < 50221130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1313 b hb (by omega) (by omega)
          else
            if h_50221140 : b < 50221140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1315 b hb (by omega) (by omega)
        else
          if h_50221160 : b < 50221160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1316 b hb (by omega) (by omega)
          else
            if h_50221170 : b < 50221170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1318 b hb (by omega) (by omega)
      else
        if h_50221210 : b < 50221210 then
          if h_50221190 : b < 50221190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1319 b hb (by omega) (by omega)
          else
            if h_50221200 : b < 50221200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1321 b hb (by omega) (by omega)
        else
          if h_50221230 : b < 50221230 then
            if h_50221220 : b < 50221220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1323 b hb (by omega) (by omega)
          else
            if h_50221240 : b < 50221240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1325 b hb (by omega) (by omega)
  else
    if h_50221370 : b < 50221370 then
      if h_50221310 : b < 50221310 then
        if h_50221280 : b < 50221280 then
          if h_50221260 : b < 50221260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1326 b hb (by omega) (by omega)
          else
            if h_50221270 : b < 50221270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1328 b hb (by omega) (by omega)
        else
          if h_50221290 : b < 50221290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1329 b hb (by omega) (by omega)
          else
            if h_50221300 : b < 50221300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1331 b hb (by omega) (by omega)
      else
        if h_50221340 : b < 50221340 then
          if h_50221320 : b < 50221320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1332 b hb (by omega) (by omega)
          else
            if h_50221330 : b < 50221330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1334 b hb (by omega) (by omega)
        else
          if h_50221350 : b < 50221350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1335 b hb (by omega) (by omega)
          else
            if h_50221360 : b < 50221360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1337 b hb (by omega) (by omega)
    else
      if h_50221430 : b < 50221430 then
        if h_50221400 : b < 50221400 then
          if h_50221380 : b < 50221380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1338 b hb (by omega) (by omega)
          else
            if h_50221390 : b < 50221390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1340 b hb (by omega) (by omega)
        else
          if h_50221410 : b < 50221410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1341 b hb (by omega) (by omega)
          else
            if h_50221420 : b < 50221420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1343 b hb (by omega) (by omega)
      else
        if h_50221460 : b < 50221460 then
          if h_50221440 : b < 50221440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1344 b hb (by omega) (by omega)
          else
            if h_50221450 : b < 50221450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1346 b hb (by omega) (by omega)
        else
          if h_50221480 : b < 50221480 then
            if h_50221470 : b < 50221470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1348 b hb (by omega) (by omega)
          else
            if h_50221490 : b < 50221490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1350 b hb (by omega) (by omega)
