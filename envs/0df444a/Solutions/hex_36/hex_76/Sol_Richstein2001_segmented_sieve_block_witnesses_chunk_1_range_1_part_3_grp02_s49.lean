-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_s49
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T01:48:34.343491+00:00
-- url     : https://prove2.me/submissions/c0fbdd80-6808-4ead-8326-88b841380bc3

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_54.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1201
import Theorems.hex_87.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1202
import Theorems.hex_15.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1203
import Theorems.hex_81.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1204
import Theorems.hex_f9.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1205
import Theorems.hex_cb.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1206
import Theorems.hex_fe.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1207
import Theorems.hex_de.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1208
import Theorems.hex_28.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1209
import Theorems.hex_fe.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1210
import Theorems.hex_29.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1211
import Theorems.hex_d0.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1212
import Theorems.hex_3e.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1213
import Theorems.hex_88.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1214
import Theorems.hex_f1.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1215
import Theorems.hex_86.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1216
import Theorems.hex_9a.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1217
import Theorems.hex_1b.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1218
import Theorems.hex_41.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1219
import Theorems.hex_cb.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1220
import Theorems.hex_42.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1221
import Theorems.hex_65.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1222
import Theorems.hex_b3.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1223
import Theorems.hex_ca.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1224
import Theorems.hex_89.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1225

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_s49` (blocks [52064000, 52064500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52064000 <= b) (hhi : b < 52064500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52064260 with h12 | h12
  · rcases Nat.lt_or_ge b 52064140 with h6 | h6
    · rcases Nat.lt_or_ge b 52064080 with h3 | h3
      · rcases Nat.lt_or_ge b 52064040 with h1 | h1
        · rcases Nat.lt_or_ge b 52064020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1201 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1202 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52064060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1203 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1204 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52064120 with h5 | h5
        · rcases Nat.lt_or_ge b 52064100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1205 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1206 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1207 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52064200 with h9 | h9
      · rcases Nat.lt_or_ge b 52064180 with h8 | h8
        · rcases Nat.lt_or_ge b 52064160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1208 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1209 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1210 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52064240 with h11 | h11
        · rcases Nat.lt_or_ge b 52064220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1211 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1212 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1213 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52064380 with h18 | h18
    · rcases Nat.lt_or_ge b 52064320 with h15 | h15
      · rcases Nat.lt_or_ge b 52064300 with h14 | h14
        · rcases Nat.lt_or_ge b 52064280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1214 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1215 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1216 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52064360 with h17 | h17
        · rcases Nat.lt_or_ge b 52064340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1217 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1218 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1219 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52064440 with h21 | h21
      · rcases Nat.lt_or_ge b 52064420 with h20 | h20
        · rcases Nat.lt_or_ge b 52064400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1220 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1221 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1222 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52064480 with h23 | h23
        · rcases Nat.lt_or_ge b 52064460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1223 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1224 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1225 b hb (by omega) (by omega)
