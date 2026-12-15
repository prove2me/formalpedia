-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:05:09.237485+00:00
-- url     : https://prove2.me/submissions/4cbb1e4e-e086-42cf-a83b-45f2d96ef8ae

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_36.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1201
import Theorems.hex_d5.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1202
import Theorems.hex_81.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1203
import Theorems.hex_9d.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1204
import Theorems.hex_e6.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1205
import Theorems.hex_c4.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1206
import Theorems.hex_75.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1207
import Theorems.hex_31.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1208
import Theorems.hex_d9.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1209
import Theorems.hex_4b.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1210
import Theorems.hex_c6.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1211
import Theorems.hex_74.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1212
import Theorems.hex_79.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1213
import Theorems.hex_6c.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1214
import Theorems.hex_51.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1215
import Theorems.hex_1a.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1216
import Theorems.hex_d9.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1217
import Theorems.hex_30.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1218
import Theorems.hex_4f.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1219
import Theorems.hex_2f.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1220
import Theorems.hex_5e.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1221
import Theorems.hex_e1.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1222
import Theorems.hex_c0.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1223
import Theorems.hex_95.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1224
import Theorems.hex_d8.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1225
import Theorems.hex_17.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1226
import Theorems.hex_9c.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1227
import Theorems.hex_35.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1228
import Theorems.hex_c9.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1229
import Theorems.hex_19.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1230
import Theorems.hex_01.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1231
import Theorems.hex_d7.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1232
import Theorems.hex_b9.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1233
import Theorems.hex_e1.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1234
import Theorems.hex_11.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1235
import Theorems.hex_76.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1236
import Theorems.hex_98.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1237
import Theorems.hex_0c.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1238
import Theorems.hex_c8.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1239
import Theorems.hex_01.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1240
import Theorems.hex_c8.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1241
import Theorems.hex_a1.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1242
import Theorems.hex_d8.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1243
import Theorems.hex_43.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1244
import Theorems.hex_38.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1245
import Theorems.hex_c3.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1246
import Theorems.hex_2e.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1247
import Theorems.hex_8b.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1248
import Theorems.hex_ae.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1249
import Theorems.hex_46.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51812000 <= b) (hhi : b < 51812500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51812250 : b < 51812250 then
    if h_51812120 : b < 51812120 then
      if h_51812060 : b < 51812060 then
        if h_51812030 : b < 51812030 then
          if h_51812010 : b < 51812010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1201 b hb (by omega) (by omega)
          else
            if h_51812020 : b < 51812020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1203 b hb (by omega) (by omega)
        else
          if h_51812040 : b < 51812040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1204 b hb (by omega) (by omega)
          else
            if h_51812050 : b < 51812050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1206 b hb (by omega) (by omega)
      else
        if h_51812090 : b < 51812090 then
          if h_51812070 : b < 51812070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1207 b hb (by omega) (by omega)
          else
            if h_51812080 : b < 51812080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1209 b hb (by omega) (by omega)
        else
          if h_51812100 : b < 51812100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1210 b hb (by omega) (by omega)
          else
            if h_51812110 : b < 51812110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1212 b hb (by omega) (by omega)
    else
      if h_51812180 : b < 51812180 then
        if h_51812150 : b < 51812150 then
          if h_51812130 : b < 51812130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1213 b hb (by omega) (by omega)
          else
            if h_51812140 : b < 51812140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1215 b hb (by omega) (by omega)
        else
          if h_51812160 : b < 51812160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1216 b hb (by omega) (by omega)
          else
            if h_51812170 : b < 51812170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1218 b hb (by omega) (by omega)
      else
        if h_51812210 : b < 51812210 then
          if h_51812190 : b < 51812190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1219 b hb (by omega) (by omega)
          else
            if h_51812200 : b < 51812200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1221 b hb (by omega) (by omega)
        else
          if h_51812230 : b < 51812230 then
            if h_51812220 : b < 51812220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1223 b hb (by omega) (by omega)
          else
            if h_51812240 : b < 51812240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1225 b hb (by omega) (by omega)
  else
    if h_51812370 : b < 51812370 then
      if h_51812310 : b < 51812310 then
        if h_51812280 : b < 51812280 then
          if h_51812260 : b < 51812260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1226 b hb (by omega) (by omega)
          else
            if h_51812270 : b < 51812270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1228 b hb (by omega) (by omega)
        else
          if h_51812290 : b < 51812290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1229 b hb (by omega) (by omega)
          else
            if h_51812300 : b < 51812300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1231 b hb (by omega) (by omega)
      else
        if h_51812340 : b < 51812340 then
          if h_51812320 : b < 51812320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1232 b hb (by omega) (by omega)
          else
            if h_51812330 : b < 51812330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1234 b hb (by omega) (by omega)
        else
          if h_51812350 : b < 51812350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1235 b hb (by omega) (by omega)
          else
            if h_51812360 : b < 51812360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1237 b hb (by omega) (by omega)
    else
      if h_51812430 : b < 51812430 then
        if h_51812400 : b < 51812400 then
          if h_51812380 : b < 51812380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1238 b hb (by omega) (by omega)
          else
            if h_51812390 : b < 51812390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1240 b hb (by omega) (by omega)
        else
          if h_51812410 : b < 51812410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1241 b hb (by omega) (by omega)
          else
            if h_51812420 : b < 51812420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1243 b hb (by omega) (by omega)
      else
        if h_51812460 : b < 51812460 then
          if h_51812440 : b < 51812440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1244 b hb (by omega) (by omega)
          else
            if h_51812450 : b < 51812450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1246 b hb (by omega) (by omega)
        else
          if h_51812480 : b < 51812480 then
            if h_51812470 : b < 51812470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1248 b hb (by omega) (by omega)
          else
            if h_51812490 : b < 51812490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k1250 b hb (by omega) (by omega)
