-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s66
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-02T06:04:59.140819+00:00
-- url     : https://prove2.me/submissions/462341d2-420e-493c-a69b-12abf2b21a3a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e3.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3251
import Theorems.hex_d5.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3252
import Theorems.hex_89.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3253
import Theorems.hex_a1.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3254
import Theorems.hex_c8.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3255
import Theorems.hex_90.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3256
import Theorems.hex_86.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3257
import Theorems.hex_6f.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3258
import Theorems.hex_b2.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3259
import Theorems.hex_e4.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3260
import Theorems.hex_e5.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3261
import Theorems.hex_65.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3262
import Theorems.hex_6f.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3263
import Theorems.hex_a4.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3264
import Theorems.hex_d5.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3265
import Theorems.hex_d8.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3266
import Theorems.hex_54.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3267
import Theorems.hex_05.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3268
import Theorems.hex_58.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3269
import Theorems.hex_29.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3270
import Theorems.hex_23.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3271
import Theorems.hex_e8.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3272
import Theorems.hex_d4.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3273
import Theorems.hex_f2.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3274
import Theorems.hex_fc.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3275
import Theorems.hex_c1.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3276
import Theorems.hex_19.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3277
import Theorems.hex_32.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3278
import Theorems.hex_0c.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3279
import Theorems.hex_04.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3280
import Theorems.hex_5f.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3281
import Theorems.hex_22.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3282
import Theorems.hex_d3.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3283
import Theorems.hex_f0.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3284
import Theorems.hex_3c.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3285
import Theorems.hex_52.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3286
import Theorems.hex_ed.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3287
import Theorems.hex_fa.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3288
import Theorems.hex_87.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3289
import Theorems.hex_89.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3290
import Theorems.hex_09.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3291
import Theorems.hex_2e.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3292
import Theorems.hex_e1.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3293
import Theorems.hex_df.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3294
import Theorems.hex_bd.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3295
import Theorems.hex_aa.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3296
import Theorems.hex_15.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3297
import Theorems.hex_3b.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3298
import Theorems.hex_81.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3299
import Theorems.hex_95.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3300

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s66` (blocks [50191000, 50191500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50191000 <= b) (hhi : b < 50191500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50191250 with h24 | h24
  · rcases Nat.lt_or_ge b 50191130 with h12 | h12
    · rcases Nat.lt_or_ge b 50191070 with h6 | h6
      · rcases Nat.lt_or_ge b 50191040 with h3 | h3
        · rcases Nat.lt_or_ge b 50191020 with h1 | h1
          · rcases Nat.lt_or_ge b 50191010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3251 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3252 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50191030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3253 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3254 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50191060 with h5 | h5
          · rcases Nat.lt_or_ge b 50191050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3255 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3256 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3257 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50191100 with h9 | h9
        · rcases Nat.lt_or_ge b 50191090 with h8 | h8
          · rcases Nat.lt_or_ge b 50191080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3258 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3259 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3260 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50191120 with h11 | h11
          · rcases Nat.lt_or_ge b 50191110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3261 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3262 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3263 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50191190 with h18 | h18
      · rcases Nat.lt_or_ge b 50191160 with h15 | h15
        · rcases Nat.lt_or_ge b 50191150 with h14 | h14
          · rcases Nat.lt_or_ge b 50191140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3264 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3265 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3266 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50191180 with h17 | h17
          · rcases Nat.lt_or_ge b 50191170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3267 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3268 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3269 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50191220 with h21 | h21
        · rcases Nat.lt_or_ge b 50191210 with h20 | h20
          · rcases Nat.lt_or_ge b 50191200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3270 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3271 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3272 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50191240 with h23 | h23
          · rcases Nat.lt_or_ge b 50191230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3273 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3274 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3275 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50191380 with h37 | h37
    · rcases Nat.lt_or_ge b 50191320 with h31 | h31
      · rcases Nat.lt_or_ge b 50191290 with h28 | h28
        · rcases Nat.lt_or_ge b 50191270 with h26 | h26
          · rcases Nat.lt_or_ge b 50191260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3276 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3277 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50191280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3278 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3279 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50191310 with h30 | h30
          · rcases Nat.lt_or_ge b 50191300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3280 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3281 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3282 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50191350 with h34 | h34
        · rcases Nat.lt_or_ge b 50191340 with h33 | h33
          · rcases Nat.lt_or_ge b 50191330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3283 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3284 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3285 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50191370 with h36 | h36
          · rcases Nat.lt_or_ge b 50191360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3286 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3287 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3288 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50191440 with h43 | h43
      · rcases Nat.lt_or_ge b 50191410 with h40 | h40
        · rcases Nat.lt_or_ge b 50191400 with h39 | h39
          · rcases Nat.lt_or_ge b 50191390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3289 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3290 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3291 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50191430 with h42 | h42
          · rcases Nat.lt_or_ge b 50191420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3292 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3293 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3294 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50191470 with h46 | h46
        · rcases Nat.lt_or_ge b 50191460 with h45 | h45
          · rcases Nat.lt_or_ge b 50191450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3295 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3296 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3297 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50191490 with h48 | h48
          · rcases Nat.lt_or_ge b 50191480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3298 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3299 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3300 b hb (by omega) (by omega)
