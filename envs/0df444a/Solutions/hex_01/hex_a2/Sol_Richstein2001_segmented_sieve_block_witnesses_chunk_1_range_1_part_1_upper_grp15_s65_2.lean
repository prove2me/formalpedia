-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_s65
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:33:22.794654+00:00
-- url     : https://prove2.me/submissions/df2d35e1-48a0-4d05-86fc-c2250d6d144f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d3.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3201
import Theorems.hex_af.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3202
import Theorems.hex_ae.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3203
import Theorems.hex_24.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3204
import Theorems.hex_ed.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3205
import Theorems.hex_83.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3206
import Theorems.hex_de.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3207
import Theorems.hex_8b.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3208
import Theorems.hex_69.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3209
import Theorems.hex_38.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3210
import Theorems.hex_e7.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3211
import Theorems.hex_93.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3212
import Theorems.hex_51.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3213
import Theorems.hex_56.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3214
import Theorems.hex_f5.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3215
import Theorems.hex_bf.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3216
import Theorems.hex_8f.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3217
import Theorems.hex_cc.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3218
import Theorems.hex_57.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3219
import Theorems.hex_a1.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3220
import Theorems.hex_31.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3221
import Theorems.hex_56.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3222
import Theorems.hex_a1.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3223
import Theorems.hex_30.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3224
import Theorems.hex_ad.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3225
import Theorems.hex_e3.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3226
import Theorems.hex_8a.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3227
import Theorems.hex_69.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3228
import Theorems.hex_13.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3229
import Theorems.hex_84.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3230
import Theorems.hex_6b.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3231
import Theorems.hex_c4.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3232
import Theorems.hex_b3.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3233
import Theorems.hex_50.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3234
import Theorems.hex_17.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3235
import Theorems.hex_13.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3236
import Theorems.hex_4c.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3237
import Theorems.hex_7a.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3238
import Theorems.hex_0e.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3239
import Theorems.hex_a8.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3240
import Theorems.hex_c7.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3241
import Theorems.hex_c0.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3242
import Theorems.hex_c4.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3243
import Theorems.hex_2c.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3244
import Theorems.hex_d5.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3245
import Theorems.hex_e8.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3246
import Theorems.hex_ff.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3247
import Theorems.hex_3a.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3248
import Theorems.hex_85.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3249
import Theorems.hex_a6.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50735000 <= b) (hhi : b < 50735500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50735250 : b < 50735250 then
    if h_50735120 : b < 50735120 then
      if h_50735060 : b < 50735060 then
        if h_50735030 : b < 50735030 then
          if h_50735010 : b < 50735010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3201 b hb (by omega) (by omega)
          else
            if h_50735020 : b < 50735020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3203 b hb (by omega) (by omega)
        else
          if h_50735040 : b < 50735040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3204 b hb (by omega) (by omega)
          else
            if h_50735050 : b < 50735050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3206 b hb (by omega) (by omega)
      else
        if h_50735090 : b < 50735090 then
          if h_50735070 : b < 50735070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3207 b hb (by omega) (by omega)
          else
            if h_50735080 : b < 50735080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3209 b hb (by omega) (by omega)
        else
          if h_50735100 : b < 50735100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3210 b hb (by omega) (by omega)
          else
            if h_50735110 : b < 50735110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3212 b hb (by omega) (by omega)
    else
      if h_50735180 : b < 50735180 then
        if h_50735150 : b < 50735150 then
          if h_50735130 : b < 50735130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3213 b hb (by omega) (by omega)
          else
            if h_50735140 : b < 50735140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3215 b hb (by omega) (by omega)
        else
          if h_50735160 : b < 50735160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3216 b hb (by omega) (by omega)
          else
            if h_50735170 : b < 50735170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3218 b hb (by omega) (by omega)
      else
        if h_50735210 : b < 50735210 then
          if h_50735190 : b < 50735190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3219 b hb (by omega) (by omega)
          else
            if h_50735200 : b < 50735200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3221 b hb (by omega) (by omega)
        else
          if h_50735230 : b < 50735230 then
            if h_50735220 : b < 50735220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3223 b hb (by omega) (by omega)
          else
            if h_50735240 : b < 50735240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3225 b hb (by omega) (by omega)
  else
    if h_50735370 : b < 50735370 then
      if h_50735310 : b < 50735310 then
        if h_50735280 : b < 50735280 then
          if h_50735260 : b < 50735260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3226 b hb (by omega) (by omega)
          else
            if h_50735270 : b < 50735270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3228 b hb (by omega) (by omega)
        else
          if h_50735290 : b < 50735290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3229 b hb (by omega) (by omega)
          else
            if h_50735300 : b < 50735300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3231 b hb (by omega) (by omega)
      else
        if h_50735340 : b < 50735340 then
          if h_50735320 : b < 50735320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3232 b hb (by omega) (by omega)
          else
            if h_50735330 : b < 50735330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3234 b hb (by omega) (by omega)
        else
          if h_50735350 : b < 50735350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3235 b hb (by omega) (by omega)
          else
            if h_50735360 : b < 50735360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3237 b hb (by omega) (by omega)
    else
      if h_50735430 : b < 50735430 then
        if h_50735400 : b < 50735400 then
          if h_50735380 : b < 50735380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3238 b hb (by omega) (by omega)
          else
            if h_50735390 : b < 50735390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3240 b hb (by omega) (by omega)
        else
          if h_50735410 : b < 50735410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3241 b hb (by omega) (by omega)
          else
            if h_50735420 : b < 50735420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3243 b hb (by omega) (by omega)
      else
        if h_50735460 : b < 50735460 then
          if h_50735440 : b < 50735440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3244 b hb (by omega) (by omega)
          else
            if h_50735450 : b < 50735450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3246 b hb (by omega) (by omega)
        else
          if h_50735480 : b < 50735480 then
            if h_50735470 : b < 50735470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3248 b hb (by omega) (by omega)
          else
            if h_50735490 : b < 50735490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3250 b hb (by omega) (by omega)
