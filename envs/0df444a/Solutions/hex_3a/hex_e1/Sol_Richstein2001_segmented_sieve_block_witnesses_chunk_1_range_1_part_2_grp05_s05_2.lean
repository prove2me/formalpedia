-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:00:52.591985+00:00
-- url     : https://prove2.me/submissions/e2953f69-0fa9-4b70-837a-be569e5747c5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bf.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0201
import Theorems.hex_ee.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0202
import Theorems.hex_0e.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0203
import Theorems.hex_4a.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0204
import Theorems.hex_86.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0205
import Theorems.hex_93.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0206
import Theorems.hex_86.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0207
import Theorems.hex_aa.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0208
import Theorems.hex_72.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0209
import Theorems.hex_d0.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0210
import Theorems.hex_0e.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0211
import Theorems.hex_bf.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0212
import Theorems.hex_e4.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0213
import Theorems.hex_fd.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0214
import Theorems.hex_03.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0215
import Theorems.hex_51.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0216
import Theorems.hex_47.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0217
import Theorems.hex_1d.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0218
import Theorems.hex_fe.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0219
import Theorems.hex_f0.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0220
import Theorems.hex_10.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0221
import Theorems.hex_92.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0222
import Theorems.hex_e3.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0223
import Theorems.hex_c8.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0224
import Theorems.hex_88.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0225
import Theorems.hex_cb.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0226
import Theorems.hex_92.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0227
import Theorems.hex_79.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0228
import Theorems.hex_ed.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0229
import Theorems.hex_52.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0230
import Theorems.hex_5a.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0231
import Theorems.hex_b2.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0232
import Theorems.hex_ed.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0233
import Theorems.hex_1e.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0234
import Theorems.hex_86.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0235
import Theorems.hex_c7.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0236
import Theorems.hex_42.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0237
import Theorems.hex_fd.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0238
import Theorems.hex_d5.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0239
import Theorems.hex_33.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0240
import Theorems.hex_e1.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0241
import Theorems.hex_48.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0242
import Theorems.hex_80.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0243
import Theorems.hex_36.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0244
import Theorems.hex_67.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0245
import Theorems.hex_8c.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0246
import Theorems.hex_73.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0247
import Theorems.hex_31.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0248
import Theorems.hex_39.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0249
import Theorems.hex_bd.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51162000 <= b) (hhi : b < 51162500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51162250 : b < 51162250 then
    if h_51162120 : b < 51162120 then
      if h_51162060 : b < 51162060 then
        if h_51162030 : b < 51162030 then
          if h_51162010 : b < 51162010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0201 b hb (by omega) (by omega)
          else
            if h_51162020 : b < 51162020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0203 b hb (by omega) (by omega)
        else
          if h_51162040 : b < 51162040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0204 b hb (by omega) (by omega)
          else
            if h_51162050 : b < 51162050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0206 b hb (by omega) (by omega)
      else
        if h_51162090 : b < 51162090 then
          if h_51162070 : b < 51162070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0207 b hb (by omega) (by omega)
          else
            if h_51162080 : b < 51162080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0209 b hb (by omega) (by omega)
        else
          if h_51162100 : b < 51162100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0210 b hb (by omega) (by omega)
          else
            if h_51162110 : b < 51162110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0212 b hb (by omega) (by omega)
    else
      if h_51162180 : b < 51162180 then
        if h_51162150 : b < 51162150 then
          if h_51162130 : b < 51162130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0213 b hb (by omega) (by omega)
          else
            if h_51162140 : b < 51162140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0215 b hb (by omega) (by omega)
        else
          if h_51162160 : b < 51162160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0216 b hb (by omega) (by omega)
          else
            if h_51162170 : b < 51162170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0218 b hb (by omega) (by omega)
      else
        if h_51162210 : b < 51162210 then
          if h_51162190 : b < 51162190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0219 b hb (by omega) (by omega)
          else
            if h_51162200 : b < 51162200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0221 b hb (by omega) (by omega)
        else
          if h_51162230 : b < 51162230 then
            if h_51162220 : b < 51162220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0223 b hb (by omega) (by omega)
          else
            if h_51162240 : b < 51162240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0225 b hb (by omega) (by omega)
  else
    if h_51162370 : b < 51162370 then
      if h_51162310 : b < 51162310 then
        if h_51162280 : b < 51162280 then
          if h_51162260 : b < 51162260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0226 b hb (by omega) (by omega)
          else
            if h_51162270 : b < 51162270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0228 b hb (by omega) (by omega)
        else
          if h_51162290 : b < 51162290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0229 b hb (by omega) (by omega)
          else
            if h_51162300 : b < 51162300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0231 b hb (by omega) (by omega)
      else
        if h_51162340 : b < 51162340 then
          if h_51162320 : b < 51162320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0232 b hb (by omega) (by omega)
          else
            if h_51162330 : b < 51162330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0234 b hb (by omega) (by omega)
        else
          if h_51162350 : b < 51162350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0235 b hb (by omega) (by omega)
          else
            if h_51162360 : b < 51162360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0237 b hb (by omega) (by omega)
    else
      if h_51162430 : b < 51162430 then
        if h_51162400 : b < 51162400 then
          if h_51162380 : b < 51162380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0238 b hb (by omega) (by omega)
          else
            if h_51162390 : b < 51162390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0240 b hb (by omega) (by omega)
        else
          if h_51162410 : b < 51162410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0241 b hb (by omega) (by omega)
          else
            if h_51162420 : b < 51162420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0243 b hb (by omega) (by omega)
      else
        if h_51162460 : b < 51162460 then
          if h_51162440 : b < 51162440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0244 b hb (by omega) (by omega)
          else
            if h_51162450 : b < 51162450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0246 b hb (by omega) (by omega)
        else
          if h_51162480 : b < 51162480 then
            if h_51162470 : b < 51162470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0248 b hb (by omega) (by omega)
          else
            if h_51162490 : b < 51162490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0250 b hb (by omega) (by omega)
