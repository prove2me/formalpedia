-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_s45
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:58:45.700012+00:00
-- url     : https://prove2.me/submissions/32a542cb-38d0-48bf-8881-10c9dd9f878a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5a.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2201
import Theorems.hex_ce.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2202
import Theorems.hex_f7.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2203
import Theorems.hex_4c.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2204
import Theorems.hex_79.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2205
import Theorems.hex_c7.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2206
import Theorems.hex_07.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2207
import Theorems.hex_8f.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2208
import Theorems.hex_5c.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2209
import Theorems.hex_27.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2210
import Theorems.hex_eb.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2211
import Theorems.hex_b8.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2212
import Theorems.hex_bd.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2213
import Theorems.hex_a0.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2214
import Theorems.hex_ff.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2215
import Theorems.hex_2a.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2216
import Theorems.hex_87.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2217
import Theorems.hex_ec.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2218
import Theorems.hex_d0.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2219
import Theorems.hex_08.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2220
import Theorems.hex_f8.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2221
import Theorems.hex_fd.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2222
import Theorems.hex_30.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2223
import Theorems.hex_9c.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2224
import Theorems.hex_dc.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2225
import Theorems.hex_ae.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2226
import Theorems.hex_18.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2227
import Theorems.hex_30.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2228
import Theorems.hex_0e.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2229
import Theorems.hex_e6.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2230
import Theorems.hex_2f.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2231
import Theorems.hex_9a.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2232
import Theorems.hex_4e.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2233
import Theorems.hex_1f.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2234
import Theorems.hex_01.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2235
import Theorems.hex_12.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2236
import Theorems.hex_9a.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2237
import Theorems.hex_c1.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2238
import Theorems.hex_77.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2239
import Theorems.hex_fe.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2240
import Theorems.hex_a5.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2241
import Theorems.hex_78.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2242
import Theorems.hex_b4.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2243
import Theorems.hex_76.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2244
import Theorems.hex_d1.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2245
import Theorems.hex_7d.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2246
import Theorems.hex_81.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2247
import Theorems.hex_62.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2248
import Theorems.hex_77.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2249
import Theorems.hex_9a.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51142000 <= b) (hhi : b < 51142500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51142250 : b < 51142250 then
    if h_51142120 : b < 51142120 then
      if h_51142060 : b < 51142060 then
        if h_51142030 : b < 51142030 then
          if h_51142010 : b < 51142010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2201 b hb (by omega) (by omega)
          else
            if h_51142020 : b < 51142020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2203 b hb (by omega) (by omega)
        else
          if h_51142040 : b < 51142040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2204 b hb (by omega) (by omega)
          else
            if h_51142050 : b < 51142050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2206 b hb (by omega) (by omega)
      else
        if h_51142090 : b < 51142090 then
          if h_51142070 : b < 51142070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2207 b hb (by omega) (by omega)
          else
            if h_51142080 : b < 51142080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2209 b hb (by omega) (by omega)
        else
          if h_51142100 : b < 51142100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2210 b hb (by omega) (by omega)
          else
            if h_51142110 : b < 51142110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2212 b hb (by omega) (by omega)
    else
      if h_51142180 : b < 51142180 then
        if h_51142150 : b < 51142150 then
          if h_51142130 : b < 51142130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2213 b hb (by omega) (by omega)
          else
            if h_51142140 : b < 51142140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2215 b hb (by omega) (by omega)
        else
          if h_51142160 : b < 51142160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2216 b hb (by omega) (by omega)
          else
            if h_51142170 : b < 51142170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2218 b hb (by omega) (by omega)
      else
        if h_51142210 : b < 51142210 then
          if h_51142190 : b < 51142190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2219 b hb (by omega) (by omega)
          else
            if h_51142200 : b < 51142200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2221 b hb (by omega) (by omega)
        else
          if h_51142230 : b < 51142230 then
            if h_51142220 : b < 51142220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2223 b hb (by omega) (by omega)
          else
            if h_51142240 : b < 51142240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2225 b hb (by omega) (by omega)
  else
    if h_51142370 : b < 51142370 then
      if h_51142310 : b < 51142310 then
        if h_51142280 : b < 51142280 then
          if h_51142260 : b < 51142260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2226 b hb (by omega) (by omega)
          else
            if h_51142270 : b < 51142270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2228 b hb (by omega) (by omega)
        else
          if h_51142290 : b < 51142290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2229 b hb (by omega) (by omega)
          else
            if h_51142300 : b < 51142300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2231 b hb (by omega) (by omega)
      else
        if h_51142340 : b < 51142340 then
          if h_51142320 : b < 51142320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2232 b hb (by omega) (by omega)
          else
            if h_51142330 : b < 51142330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2234 b hb (by omega) (by omega)
        else
          if h_51142350 : b < 51142350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2235 b hb (by omega) (by omega)
          else
            if h_51142360 : b < 51142360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2237 b hb (by omega) (by omega)
    else
      if h_51142430 : b < 51142430 then
        if h_51142400 : b < 51142400 then
          if h_51142380 : b < 51142380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2238 b hb (by omega) (by omega)
          else
            if h_51142390 : b < 51142390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2240 b hb (by omega) (by omega)
        else
          if h_51142410 : b < 51142410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2241 b hb (by omega) (by omega)
          else
            if h_51142420 : b < 51142420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2243 b hb (by omega) (by omega)
      else
        if h_51142460 : b < 51142460 then
          if h_51142440 : b < 51142440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2244 b hb (by omega) (by omega)
          else
            if h_51142450 : b < 51142450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2246 b hb (by omega) (by omega)
        else
          if h_51142480 : b < 51142480 then
            if h_51142470 : b < 51142470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2248 b hb (by omega) (by omega)
          else
            if h_51142490 : b < 51142490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2250 b hb (by omega) (by omega)
