-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s05
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T11:40:15.18927+00:00
-- url     : https://prove2.me/submissions/bcba07ae-8446-49f1-91f5-469bf72477a9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4a.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0201
import Theorems.hex_f8.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0202
import Theorems.hex_33.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0203
import Theorems.hex_14.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0204
import Theorems.hex_f4.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0205
import Theorems.hex_eb.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0206
import Theorems.hex_6d.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0207
import Theorems.hex_11.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0208
import Theorems.hex_13.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0209
import Theorems.hex_77.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0210
import Theorems.hex_ff.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0211
import Theorems.hex_38.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0212
import Theorems.hex_43.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0213
import Theorems.hex_1e.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0214
import Theorems.hex_e0.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0215
import Theorems.hex_b6.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0216
import Theorems.hex_09.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0217
import Theorems.hex_13.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0218
import Theorems.hex_6b.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0219
import Theorems.hex_18.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0220
import Theorems.hex_52.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0221
import Theorems.hex_69.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0222
import Theorems.hex_dc.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0223
import Theorems.hex_04.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0224
import Theorems.hex_4f.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0225
import Theorems.hex_c7.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0226
import Theorems.hex_78.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0227
import Theorems.hex_01.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0228
import Theorems.hex_80.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0229
import Theorems.hex_6e.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0230
import Theorems.hex_2b.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0231
import Theorems.hex_3c.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0232
import Theorems.hex_94.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0233
import Theorems.hex_82.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0234
import Theorems.hex_5c.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0235
import Theorems.hex_9b.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0236
import Theorems.hex_6b.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0237
import Theorems.hex_2f.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0238
import Theorems.hex_0a.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0239
import Theorems.hex_37.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0240
import Theorems.hex_fa.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0241
import Theorems.hex_ae.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0242
import Theorems.hex_b0.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0243
import Theorems.hex_33.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0244
import Theorems.hex_d4.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0245
import Theorems.hex_98.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0246
import Theorems.hex_90.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0247
import Theorems.hex_48.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0248
import Theorems.hex_d5.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0249
import Theorems.hex_29.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0250

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s05` (blocks [51282000, 51282500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51282000 <= b) (hhi : b < 51282500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51282250 with h24 | h24
  · rcases Nat.lt_or_ge b 51282130 with h12 | h12
    · rcases Nat.lt_or_ge b 51282070 with h6 | h6
      · rcases Nat.lt_or_ge b 51282040 with h3 | h3
        · rcases Nat.lt_or_ge b 51282020 with h1 | h1
          · rcases Nat.lt_or_ge b 51282010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0201 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0202 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51282030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0203 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0204 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51282060 with h5 | h5
          · rcases Nat.lt_or_ge b 51282050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0205 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0206 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0207 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51282100 with h9 | h9
        · rcases Nat.lt_or_ge b 51282090 with h8 | h8
          · rcases Nat.lt_or_ge b 51282080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0208 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0209 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0210 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51282120 with h11 | h11
          · rcases Nat.lt_or_ge b 51282110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0211 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0212 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0213 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51282190 with h18 | h18
      · rcases Nat.lt_or_ge b 51282160 with h15 | h15
        · rcases Nat.lt_or_ge b 51282150 with h14 | h14
          · rcases Nat.lt_or_ge b 51282140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0214 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0215 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0216 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51282180 with h17 | h17
          · rcases Nat.lt_or_ge b 51282170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0217 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0218 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0219 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51282220 with h21 | h21
        · rcases Nat.lt_or_ge b 51282210 with h20 | h20
          · rcases Nat.lt_or_ge b 51282200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0220 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0221 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0222 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51282240 with h23 | h23
          · rcases Nat.lt_or_ge b 51282230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0223 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0224 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0225 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51282380 with h37 | h37
    · rcases Nat.lt_or_ge b 51282320 with h31 | h31
      · rcases Nat.lt_or_ge b 51282290 with h28 | h28
        · rcases Nat.lt_or_ge b 51282270 with h26 | h26
          · rcases Nat.lt_or_ge b 51282260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0226 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0227 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51282280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0228 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0229 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51282310 with h30 | h30
          · rcases Nat.lt_or_ge b 51282300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0230 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0231 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0232 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51282350 with h34 | h34
        · rcases Nat.lt_or_ge b 51282340 with h33 | h33
          · rcases Nat.lt_or_ge b 51282330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0233 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0234 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0235 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51282370 with h36 | h36
          · rcases Nat.lt_or_ge b 51282360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0236 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0237 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0238 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51282440 with h43 | h43
      · rcases Nat.lt_or_ge b 51282410 with h40 | h40
        · rcases Nat.lt_or_ge b 51282400 with h39 | h39
          · rcases Nat.lt_or_ge b 51282390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0239 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0240 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0241 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51282430 with h42 | h42
          · rcases Nat.lt_or_ge b 51282420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0242 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0243 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0244 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51282470 with h46 | h46
        · rcases Nat.lt_or_ge b 51282460 with h45 | h45
          · rcases Nat.lt_or_ge b 51282450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0245 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0246 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0247 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51282490 with h48 | h48
          · rcases Nat.lt_or_ge b 51282480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0248 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0249 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0250 b hb (by omega) (by omega)
