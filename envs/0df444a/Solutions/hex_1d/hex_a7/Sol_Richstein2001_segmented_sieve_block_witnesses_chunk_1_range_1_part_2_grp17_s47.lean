-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s47
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T17:48:51.61085+00:00
-- url     : https://prove2.me/submissions/9fdd6694-dcb4-4e75-ad9c-87d2e5fe2ce9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e0.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2301
import Theorems.hex_5a.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2302
import Theorems.hex_5f.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2303
import Theorems.hex_a1.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2304
import Theorems.hex_87.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2305
import Theorems.hex_3a.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2306
import Theorems.hex_90.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2307
import Theorems.hex_3b.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2308
import Theorems.hex_e8.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2309
import Theorems.hex_28.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2310
import Theorems.hex_26.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2311
import Theorems.hex_21.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2312
import Theorems.hex_d0.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2313
import Theorems.hex_35.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2314
import Theorems.hex_3a.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2315
import Theorems.hex_0c.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2316
import Theorems.hex_82.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2317
import Theorems.hex_f7.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2318
import Theorems.hex_06.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2319
import Theorems.hex_f6.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2320
import Theorems.hex_ed.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2321
import Theorems.hex_09.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2322
import Theorems.hex_a7.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2323
import Theorems.hex_14.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2324
import Theorems.hex_d9.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2325
import Theorems.hex_8a.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2326
import Theorems.hex_22.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2327
import Theorems.hex_2e.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2328
import Theorems.hex_3c.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2329
import Theorems.hex_2b.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2330
import Theorems.hex_53.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2331
import Theorems.hex_e2.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2332
import Theorems.hex_f3.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2333
import Theorems.hex_45.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2334
import Theorems.hex_c7.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2335
import Theorems.hex_b1.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2336
import Theorems.hex_1f.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2337
import Theorems.hex_89.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2338
import Theorems.hex_50.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2339
import Theorems.hex_01.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2340
import Theorems.hex_df.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2341
import Theorems.hex_81.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2342
import Theorems.hex_9c.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2343
import Theorems.hex_3f.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2344
import Theorems.hex_03.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2345
import Theorems.hex_f4.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2346
import Theorems.hex_68.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2347
import Theorems.hex_ed.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2348
import Theorems.hex_96.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2349
import Theorems.hex_03.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2350

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s47` (blocks [51663000, 51663500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51663000 <= b) (hhi : b < 51663500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51663250 with h24 | h24
  · rcases Nat.lt_or_ge b 51663130 with h12 | h12
    · rcases Nat.lt_or_ge b 51663070 with h6 | h6
      · rcases Nat.lt_or_ge b 51663040 with h3 | h3
        · rcases Nat.lt_or_ge b 51663020 with h1 | h1
          · rcases Nat.lt_or_ge b 51663010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2301 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2302 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51663030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2303 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2304 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51663060 with h5 | h5
          · rcases Nat.lt_or_ge b 51663050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2305 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2306 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2307 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51663100 with h9 | h9
        · rcases Nat.lt_or_ge b 51663090 with h8 | h8
          · rcases Nat.lt_or_ge b 51663080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2308 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2309 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2310 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51663120 with h11 | h11
          · rcases Nat.lt_or_ge b 51663110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2311 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2312 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2313 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51663190 with h18 | h18
      · rcases Nat.lt_or_ge b 51663160 with h15 | h15
        · rcases Nat.lt_or_ge b 51663150 with h14 | h14
          · rcases Nat.lt_or_ge b 51663140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2314 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2315 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2316 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51663180 with h17 | h17
          · rcases Nat.lt_or_ge b 51663170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2317 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2318 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2319 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51663220 with h21 | h21
        · rcases Nat.lt_or_ge b 51663210 with h20 | h20
          · rcases Nat.lt_or_ge b 51663200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2320 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2321 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2322 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51663240 with h23 | h23
          · rcases Nat.lt_or_ge b 51663230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2323 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2324 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2325 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51663380 with h37 | h37
    · rcases Nat.lt_or_ge b 51663320 with h31 | h31
      · rcases Nat.lt_or_ge b 51663290 with h28 | h28
        · rcases Nat.lt_or_ge b 51663270 with h26 | h26
          · rcases Nat.lt_or_ge b 51663260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2326 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2327 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51663280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2328 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2329 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51663310 with h30 | h30
          · rcases Nat.lt_or_ge b 51663300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2330 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2331 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2332 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51663350 with h34 | h34
        · rcases Nat.lt_or_ge b 51663340 with h33 | h33
          · rcases Nat.lt_or_ge b 51663330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2333 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2334 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2335 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51663370 with h36 | h36
          · rcases Nat.lt_or_ge b 51663360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2336 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2337 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2338 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51663440 with h43 | h43
      · rcases Nat.lt_or_ge b 51663410 with h40 | h40
        · rcases Nat.lt_or_ge b 51663400 with h39 | h39
          · rcases Nat.lt_or_ge b 51663390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2339 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2340 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2341 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51663430 with h42 | h42
          · rcases Nat.lt_or_ge b 51663420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2342 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2343 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2344 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51663470 with h46 | h46
        · rcases Nat.lt_or_ge b 51663460 with h45 | h45
          · rcases Nat.lt_or_ge b 51663450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2345 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2346 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2347 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51663490 with h48 | h48
          · rcases Nat.lt_or_ge b 51663480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2348 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2349 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2350 b hb (by omega) (by omega)
