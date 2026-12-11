-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s06
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T03:17:41.749744+00:00
-- url     : https://prove2.me/submissions/37489873-e3a5-419d-a4a9-cca666699c2c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_06.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0251
import Theorems.hex_f4.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0252
import Theorems.hex_09.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0253
import Theorems.hex_4d.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0254
import Theorems.hex_af.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0255
import Theorems.hex_15.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0256
import Theorems.hex_af.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0257
import Theorems.hex_a5.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0258
import Theorems.hex_12.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0259
import Theorems.hex_c2.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0260
import Theorems.hex_49.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0261
import Theorems.hex_b4.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0262
import Theorems.hex_15.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0263
import Theorems.hex_04.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0264
import Theorems.hex_9b.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0265
import Theorems.hex_ce.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0266
import Theorems.hex_00.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0267
import Theorems.hex_a2.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0268
import Theorems.hex_a0.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0269
import Theorems.hex_f1.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0270
import Theorems.hex_7a.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0271
import Theorems.hex_f5.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0272
import Theorems.hex_3e.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0273
import Theorems.hex_e1.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0274
import Theorems.hex_c2.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0275
import Theorems.hex_67.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0276
import Theorems.hex_f3.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0277
import Theorems.hex_8c.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0278
import Theorems.hex_a2.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0279
import Theorems.hex_89.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0280
import Theorems.hex_6e.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0281
import Theorems.hex_72.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0282
import Theorems.hex_80.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0283
import Theorems.hex_6a.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0284
import Theorems.hex_2b.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0285
import Theorems.hex_b9.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0286
import Theorems.hex_12.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0287
import Theorems.hex_40.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0288
import Theorems.hex_1f.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0289
import Theorems.hex_05.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0290
import Theorems.hex_18.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0291
import Theorems.hex_e1.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0292
import Theorems.hex_3d.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0293
import Theorems.hex_45.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0294
import Theorems.hex_b7.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0295
import Theorems.hex_0d.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0296
import Theorems.hex_7c.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0297
import Theorems.hex_22.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0298
import Theorems.hex_1d.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0299
import Theorems.hex_cf.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0300

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s06` (blocks [51162500, 51163000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51162500 <= b) (hhi : b < 51163000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51162750 with h24 | h24
  · rcases Nat.lt_or_ge b 51162630 with h12 | h12
    · rcases Nat.lt_or_ge b 51162570 with h6 | h6
      · rcases Nat.lt_or_ge b 51162540 with h3 | h3
        · rcases Nat.lt_or_ge b 51162520 with h1 | h1
          · rcases Nat.lt_or_ge b 51162510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0251 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0252 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51162530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0253 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0254 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51162560 with h5 | h5
          · rcases Nat.lt_or_ge b 51162550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0255 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0256 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0257 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51162600 with h9 | h9
        · rcases Nat.lt_or_ge b 51162590 with h8 | h8
          · rcases Nat.lt_or_ge b 51162580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0258 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0259 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0260 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51162620 with h11 | h11
          · rcases Nat.lt_or_ge b 51162610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0261 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0262 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0263 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51162690 with h18 | h18
      · rcases Nat.lt_or_ge b 51162660 with h15 | h15
        · rcases Nat.lt_or_ge b 51162650 with h14 | h14
          · rcases Nat.lt_or_ge b 51162640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0264 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0265 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0266 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51162680 with h17 | h17
          · rcases Nat.lt_or_ge b 51162670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0267 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0268 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0269 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51162720 with h21 | h21
        · rcases Nat.lt_or_ge b 51162710 with h20 | h20
          · rcases Nat.lt_or_ge b 51162700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0270 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0271 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0272 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51162740 with h23 | h23
          · rcases Nat.lt_or_ge b 51162730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0273 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0274 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0275 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51162880 with h37 | h37
    · rcases Nat.lt_or_ge b 51162820 with h31 | h31
      · rcases Nat.lt_or_ge b 51162790 with h28 | h28
        · rcases Nat.lt_or_ge b 51162770 with h26 | h26
          · rcases Nat.lt_or_ge b 51162760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0276 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0277 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51162780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0278 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0279 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51162810 with h30 | h30
          · rcases Nat.lt_or_ge b 51162800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0280 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0281 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0282 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51162850 with h34 | h34
        · rcases Nat.lt_or_ge b 51162840 with h33 | h33
          · rcases Nat.lt_or_ge b 51162830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0283 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0284 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0285 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51162870 with h36 | h36
          · rcases Nat.lt_or_ge b 51162860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0286 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0287 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0288 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51162940 with h43 | h43
      · rcases Nat.lt_or_ge b 51162910 with h40 | h40
        · rcases Nat.lt_or_ge b 51162900 with h39 | h39
          · rcases Nat.lt_or_ge b 51162890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0289 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0290 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0291 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51162930 with h42 | h42
          · rcases Nat.lt_or_ge b 51162920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0292 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0293 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0294 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51162970 with h46 | h46
        · rcases Nat.lt_or_ge b 51162960 with h45 | h45
          · rcases Nat.lt_or_ge b 51162950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0295 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0296 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0297 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51162990 with h48 | h48
          · rcases Nat.lt_or_ge b 51162980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0298 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0299 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0300 b hb (by omega) (by omega)
