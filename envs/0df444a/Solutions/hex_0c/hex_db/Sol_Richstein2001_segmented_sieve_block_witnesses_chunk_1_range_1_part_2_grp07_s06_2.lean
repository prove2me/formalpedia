-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:07:30.23999+00:00
-- url     : https://prove2.me/submissions/10a607a0-7e5e-4c5f-9a9a-ab87f53de7e1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4e.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0251
import Theorems.hex_39.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0252
import Theorems.hex_d3.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0253
import Theorems.hex_5b.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0254
import Theorems.hex_4e.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0255
import Theorems.hex_fb.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0256
import Theorems.hex_cb.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0257
import Theorems.hex_ae.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0258
import Theorems.hex_cb.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0259
import Theorems.hex_af.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0260
import Theorems.hex_03.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0261
import Theorems.hex_07.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0262
import Theorems.hex_41.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0263
import Theorems.hex_72.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0264
import Theorems.hex_7f.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0265
import Theorems.hex_3d.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0266
import Theorems.hex_d5.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0267
import Theorems.hex_31.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0268
import Theorems.hex_88.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0269
import Theorems.hex_c8.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0270
import Theorems.hex_2b.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0271
import Theorems.hex_19.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0272
import Theorems.hex_ff.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0273
import Theorems.hex_c4.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0274
import Theorems.hex_dc.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0275
import Theorems.hex_df.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0276
import Theorems.hex_c1.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0277
import Theorems.hex_9a.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0278
import Theorems.hex_82.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0279
import Theorems.hex_a3.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0280
import Theorems.hex_e1.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0281
import Theorems.hex_59.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0282
import Theorems.hex_69.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0283
import Theorems.hex_5a.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0284
import Theorems.hex_c5.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0285
import Theorems.hex_09.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0286
import Theorems.hex_99.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0287
import Theorems.hex_cf.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0288
import Theorems.hex_df.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0289
import Theorems.hex_ba.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0290
import Theorems.hex_13.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0291
import Theorems.hex_00.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0292
import Theorems.hex_8b.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0293
import Theorems.hex_18.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0294
import Theorems.hex_b8.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0295
import Theorems.hex_3c.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0296
import Theorems.hex_4a.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0297
import Theorems.hex_9f.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0298
import Theorems.hex_9e.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0299
import Theorems.hex_c8.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0300

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51242500 <= b) (hhi : b < 51243000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51242750 : b < 51242750 then
    if h_51242620 : b < 51242620 then
      if h_51242560 : b < 51242560 then
        if h_51242530 : b < 51242530 then
          if h_51242510 : b < 51242510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0251 b hb (by omega) (by omega)
          else
            if h_51242520 : b < 51242520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0252 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0253 b hb (by omega) (by omega)
        else
          if h_51242540 : b < 51242540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0254 b hb (by omega) (by omega)
          else
            if h_51242550 : b < 51242550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0255 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0256 b hb (by omega) (by omega)
      else
        if h_51242590 : b < 51242590 then
          if h_51242570 : b < 51242570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0257 b hb (by omega) (by omega)
          else
            if h_51242580 : b < 51242580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0258 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0259 b hb (by omega) (by omega)
        else
          if h_51242600 : b < 51242600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0260 b hb (by omega) (by omega)
          else
            if h_51242610 : b < 51242610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0261 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0262 b hb (by omega) (by omega)
    else
      if h_51242680 : b < 51242680 then
        if h_51242650 : b < 51242650 then
          if h_51242630 : b < 51242630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0263 b hb (by omega) (by omega)
          else
            if h_51242640 : b < 51242640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0264 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0265 b hb (by omega) (by omega)
        else
          if h_51242660 : b < 51242660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0266 b hb (by omega) (by omega)
          else
            if h_51242670 : b < 51242670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0267 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0268 b hb (by omega) (by omega)
      else
        if h_51242710 : b < 51242710 then
          if h_51242690 : b < 51242690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0269 b hb (by omega) (by omega)
          else
            if h_51242700 : b < 51242700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0270 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0271 b hb (by omega) (by omega)
        else
          if h_51242730 : b < 51242730 then
            if h_51242720 : b < 51242720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0272 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0273 b hb (by omega) (by omega)
          else
            if h_51242740 : b < 51242740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0274 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0275 b hb (by omega) (by omega)
  else
    if h_51242870 : b < 51242870 then
      if h_51242810 : b < 51242810 then
        if h_51242780 : b < 51242780 then
          if h_51242760 : b < 51242760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0276 b hb (by omega) (by omega)
          else
            if h_51242770 : b < 51242770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0277 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0278 b hb (by omega) (by omega)
        else
          if h_51242790 : b < 51242790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0279 b hb (by omega) (by omega)
          else
            if h_51242800 : b < 51242800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0280 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0281 b hb (by omega) (by omega)
      else
        if h_51242840 : b < 51242840 then
          if h_51242820 : b < 51242820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0282 b hb (by omega) (by omega)
          else
            if h_51242830 : b < 51242830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0283 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0284 b hb (by omega) (by omega)
        else
          if h_51242850 : b < 51242850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0285 b hb (by omega) (by omega)
          else
            if h_51242860 : b < 51242860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0286 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0287 b hb (by omega) (by omega)
    else
      if h_51242930 : b < 51242930 then
        if h_51242900 : b < 51242900 then
          if h_51242880 : b < 51242880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0288 b hb (by omega) (by omega)
          else
            if h_51242890 : b < 51242890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0289 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0290 b hb (by omega) (by omega)
        else
          if h_51242910 : b < 51242910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0291 b hb (by omega) (by omega)
          else
            if h_51242920 : b < 51242920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0292 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0293 b hb (by omega) (by omega)
      else
        if h_51242960 : b < 51242960 then
          if h_51242940 : b < 51242940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0294 b hb (by omega) (by omega)
          else
            if h_51242950 : b < 51242950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0295 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0296 b hb (by omega) (by omega)
        else
          if h_51242980 : b < 51242980 then
            if h_51242970 : b < 51242970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0297 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0298 b hb (by omega) (by omega)
          else
            if h_51242990 : b < 51242990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0299 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k0300 b hb (by omega) (by omega)
