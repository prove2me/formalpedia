-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_s25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:59:18.484024+00:00
-- url     : https://prove2.me/submissions/1ead54b2-be68-4ae9-ac4c-69c34635f026

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_35.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1201
import Theorems.hex_bd.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1202
import Theorems.hex_8e.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1203
import Theorems.hex_33.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1204
import Theorems.hex_50.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1205
import Theorems.hex_27.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1206
import Theorems.hex_e5.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1207
import Theorems.hex_dc.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1208
import Theorems.hex_14.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1209
import Theorems.hex_4f.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1210
import Theorems.hex_e1.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1211
import Theorems.hex_4d.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1212
import Theorems.hex_78.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1213
import Theorems.hex_88.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1214
import Theorems.hex_08.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1215
import Theorems.hex_cc.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1216
import Theorems.hex_2f.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1217
import Theorems.hex_ca.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1218
import Theorems.hex_50.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1219
import Theorems.hex_dc.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1220
import Theorems.hex_f7.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1221
import Theorems.hex_28.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1222
import Theorems.hex_23.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1223
import Theorems.hex_1e.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1224
import Theorems.hex_b5.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1225
import Theorems.hex_54.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1226
import Theorems.hex_5e.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1227
import Theorems.hex_0d.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1228
import Theorems.hex_c0.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1229
import Theorems.hex_33.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1230
import Theorems.hex_86.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1231
import Theorems.hex_18.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1232
import Theorems.hex_f4.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1233
import Theorems.hex_31.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1234
import Theorems.hex_fc.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1235
import Theorems.hex_d0.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1236
import Theorems.hex_87.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1237
import Theorems.hex_39.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1238
import Theorems.hex_e9.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1239
import Theorems.hex_a6.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1240
import Theorems.hex_5a.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1241
import Theorems.hex_08.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1242
import Theorems.hex_50.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1243
import Theorems.hex_1e.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1244
import Theorems.hex_67.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1245
import Theorems.hex_bf.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1246
import Theorems.hex_6b.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1247
import Theorems.hex_88.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1248
import Theorems.hex_d2.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1249
import Theorems.hex_00.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51132000 <= b) (hhi : b < 51132500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51132250 : b < 51132250 then
    if h_51132120 : b < 51132120 then
      if h_51132060 : b < 51132060 then
        if h_51132030 : b < 51132030 then
          if h_51132010 : b < 51132010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1201 b hb (by omega) (by omega)
          else
            if h_51132020 : b < 51132020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1203 b hb (by omega) (by omega)
        else
          if h_51132040 : b < 51132040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1204 b hb (by omega) (by omega)
          else
            if h_51132050 : b < 51132050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1206 b hb (by omega) (by omega)
      else
        if h_51132090 : b < 51132090 then
          if h_51132070 : b < 51132070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1207 b hb (by omega) (by omega)
          else
            if h_51132080 : b < 51132080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1209 b hb (by omega) (by omega)
        else
          if h_51132100 : b < 51132100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1210 b hb (by omega) (by omega)
          else
            if h_51132110 : b < 51132110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1212 b hb (by omega) (by omega)
    else
      if h_51132180 : b < 51132180 then
        if h_51132150 : b < 51132150 then
          if h_51132130 : b < 51132130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1213 b hb (by omega) (by omega)
          else
            if h_51132140 : b < 51132140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1215 b hb (by omega) (by omega)
        else
          if h_51132160 : b < 51132160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1216 b hb (by omega) (by omega)
          else
            if h_51132170 : b < 51132170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1218 b hb (by omega) (by omega)
      else
        if h_51132210 : b < 51132210 then
          if h_51132190 : b < 51132190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1219 b hb (by omega) (by omega)
          else
            if h_51132200 : b < 51132200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1221 b hb (by omega) (by omega)
        else
          if h_51132230 : b < 51132230 then
            if h_51132220 : b < 51132220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1223 b hb (by omega) (by omega)
          else
            if h_51132240 : b < 51132240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1225 b hb (by omega) (by omega)
  else
    if h_51132370 : b < 51132370 then
      if h_51132310 : b < 51132310 then
        if h_51132280 : b < 51132280 then
          if h_51132260 : b < 51132260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1226 b hb (by omega) (by omega)
          else
            if h_51132270 : b < 51132270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1228 b hb (by omega) (by omega)
        else
          if h_51132290 : b < 51132290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1229 b hb (by omega) (by omega)
          else
            if h_51132300 : b < 51132300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1231 b hb (by omega) (by omega)
      else
        if h_51132340 : b < 51132340 then
          if h_51132320 : b < 51132320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1232 b hb (by omega) (by omega)
          else
            if h_51132330 : b < 51132330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1234 b hb (by omega) (by omega)
        else
          if h_51132350 : b < 51132350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1235 b hb (by omega) (by omega)
          else
            if h_51132360 : b < 51132360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1237 b hb (by omega) (by omega)
    else
      if h_51132430 : b < 51132430 then
        if h_51132400 : b < 51132400 then
          if h_51132380 : b < 51132380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1238 b hb (by omega) (by omega)
          else
            if h_51132390 : b < 51132390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1240 b hb (by omega) (by omega)
        else
          if h_51132410 : b < 51132410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1241 b hb (by omega) (by omega)
          else
            if h_51132420 : b < 51132420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1243 b hb (by omega) (by omega)
      else
        if h_51132460 : b < 51132460 then
          if h_51132440 : b < 51132440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1244 b hb (by omega) (by omega)
          else
            if h_51132450 : b < 51132450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1246 b hb (by omega) (by omega)
        else
          if h_51132480 : b < 51132480 then
            if h_51132470 : b < 51132470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1248 b hb (by omega) (by omega)
          else
            if h_51132490 : b < 51132490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1250 b hb (by omega) (by omega)
