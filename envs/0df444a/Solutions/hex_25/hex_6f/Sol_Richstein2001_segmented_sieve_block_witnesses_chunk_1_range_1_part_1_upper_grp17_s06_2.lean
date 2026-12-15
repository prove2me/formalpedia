-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_s06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:41:17.303237+00:00
-- url     : https://prove2.me/submissions/59ec26ac-135e-4fcb-bc03-d361ee49cf4c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ca.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0251
import Theorems.hex_ee.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0252
import Theorems.hex_e1.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0253
import Theorems.hex_81.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0254
import Theorems.hex_cb.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0255
import Theorems.hex_e1.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0256
import Theorems.hex_89.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0257
import Theorems.hex_ba.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0258
import Theorems.hex_19.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0259
import Theorems.hex_9e.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0260
import Theorems.hex_cb.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0261
import Theorems.hex_d1.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0262
import Theorems.hex_e6.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0263
import Theorems.hex_12.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0264
import Theorems.hex_68.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0265
import Theorems.hex_ca.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0266
import Theorems.hex_f3.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0267
import Theorems.hex_fb.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0268
import Theorems.hex_db.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0269
import Theorems.hex_ee.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0270
import Theorems.hex_4a.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0271
import Theorems.hex_13.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0272
import Theorems.hex_86.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0273
import Theorems.hex_81.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0274
import Theorems.hex_42.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0275
import Theorems.hex_3c.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0276
import Theorems.hex_3d.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0277
import Theorems.hex_fa.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0278
import Theorems.hex_1b.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0279
import Theorems.hex_4a.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0280
import Theorems.hex_25.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0281
import Theorems.hex_27.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0282
import Theorems.hex_81.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0283
import Theorems.hex_e8.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0284
import Theorems.hex_25.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0285
import Theorems.hex_49.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0286
import Theorems.hex_ca.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0287
import Theorems.hex_91.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0288
import Theorems.hex_54.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0289
import Theorems.hex_d9.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0290
import Theorems.hex_7b.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0291
import Theorems.hex_41.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0292
import Theorems.hex_13.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0293
import Theorems.hex_e5.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0294
import Theorems.hex_e6.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0295
import Theorems.hex_4e.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0296
import Theorems.hex_77.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0297
import Theorems.hex_ee.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0298
import Theorems.hex_44.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0299
import Theorems.hex_8e.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0300

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50804500 <= b) (hhi : b < 50805000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50804750 : b < 50804750 then
    if h_50804620 : b < 50804620 then
      if h_50804560 : b < 50804560 then
        if h_50804530 : b < 50804530 then
          if h_50804510 : b < 50804510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0251 b hb (by omega) (by omega)
          else
            if h_50804520 : b < 50804520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0252 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0253 b hb (by omega) (by omega)
        else
          if h_50804540 : b < 50804540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0254 b hb (by omega) (by omega)
          else
            if h_50804550 : b < 50804550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0255 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0256 b hb (by omega) (by omega)
      else
        if h_50804590 : b < 50804590 then
          if h_50804570 : b < 50804570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0257 b hb (by omega) (by omega)
          else
            if h_50804580 : b < 50804580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0258 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0259 b hb (by omega) (by omega)
        else
          if h_50804600 : b < 50804600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0260 b hb (by omega) (by omega)
          else
            if h_50804610 : b < 50804610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0261 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0262 b hb (by omega) (by omega)
    else
      if h_50804680 : b < 50804680 then
        if h_50804650 : b < 50804650 then
          if h_50804630 : b < 50804630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0263 b hb (by omega) (by omega)
          else
            if h_50804640 : b < 50804640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0264 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0265 b hb (by omega) (by omega)
        else
          if h_50804660 : b < 50804660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0266 b hb (by omega) (by omega)
          else
            if h_50804670 : b < 50804670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0267 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0268 b hb (by omega) (by omega)
      else
        if h_50804710 : b < 50804710 then
          if h_50804690 : b < 50804690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0269 b hb (by omega) (by omega)
          else
            if h_50804700 : b < 50804700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0270 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0271 b hb (by omega) (by omega)
        else
          if h_50804730 : b < 50804730 then
            if h_50804720 : b < 50804720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0272 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0273 b hb (by omega) (by omega)
          else
            if h_50804740 : b < 50804740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0274 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0275 b hb (by omega) (by omega)
  else
    if h_50804870 : b < 50804870 then
      if h_50804810 : b < 50804810 then
        if h_50804780 : b < 50804780 then
          if h_50804760 : b < 50804760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0276 b hb (by omega) (by omega)
          else
            if h_50804770 : b < 50804770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0277 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0278 b hb (by omega) (by omega)
        else
          if h_50804790 : b < 50804790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0279 b hb (by omega) (by omega)
          else
            if h_50804800 : b < 50804800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0280 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0281 b hb (by omega) (by omega)
      else
        if h_50804840 : b < 50804840 then
          if h_50804820 : b < 50804820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0282 b hb (by omega) (by omega)
          else
            if h_50804830 : b < 50804830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0283 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0284 b hb (by omega) (by omega)
        else
          if h_50804850 : b < 50804850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0285 b hb (by omega) (by omega)
          else
            if h_50804860 : b < 50804860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0286 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0287 b hb (by omega) (by omega)
    else
      if h_50804930 : b < 50804930 then
        if h_50804900 : b < 50804900 then
          if h_50804880 : b < 50804880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0288 b hb (by omega) (by omega)
          else
            if h_50804890 : b < 50804890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0289 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0290 b hb (by omega) (by omega)
        else
          if h_50804910 : b < 50804910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0291 b hb (by omega) (by omega)
          else
            if h_50804920 : b < 50804920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0292 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0293 b hb (by omega) (by omega)
      else
        if h_50804960 : b < 50804960 then
          if h_50804940 : b < 50804940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0294 b hb (by omega) (by omega)
          else
            if h_50804950 : b < 50804950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0295 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0296 b hb (by omega) (by omega)
        else
          if h_50804980 : b < 50804980 then
            if h_50804970 : b < 50804970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0297 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0298 b hb (by omega) (by omega)
          else
            if h_50804990 : b < 50804990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0299 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0300 b hb (by omega) (by omega)
