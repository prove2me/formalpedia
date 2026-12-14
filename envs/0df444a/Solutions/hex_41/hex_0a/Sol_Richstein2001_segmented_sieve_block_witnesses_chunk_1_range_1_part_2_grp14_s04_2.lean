-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:28:31.680133+00:00
-- url     : https://prove2.me/submissions/d943d3a9-23aa-48c8-8f40-273d29d53015

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_72.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0151
import Theorems.hex_81.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0152
import Theorems.hex_fd.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0153
import Theorems.hex_f9.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0154
import Theorems.hex_82.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0155
import Theorems.hex_ef.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0156
import Theorems.hex_3e.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0157
import Theorems.hex_1e.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0158
import Theorems.hex_35.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0159
import Theorems.hex_e1.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0160
import Theorems.hex_9b.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0161
import Theorems.hex_e6.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0162
import Theorems.hex_bf.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0163
import Theorems.hex_6c.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0164
import Theorems.hex_55.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0165
import Theorems.hex_3f.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0166
import Theorems.hex_32.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0167
import Theorems.hex_95.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0168
import Theorems.hex_88.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0169
import Theorems.hex_36.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0170
import Theorems.hex_f7.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0171
import Theorems.hex_c5.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0172
import Theorems.hex_2a.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0173
import Theorems.hex_1c.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0174
import Theorems.hex_9e.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0175
import Theorems.hex_fd.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0176
import Theorems.hex_39.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0177
import Theorems.hex_2d.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0178
import Theorems.hex_92.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0179
import Theorems.hex_65.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0180
import Theorems.hex_9d.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0181
import Theorems.hex_bd.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0182
import Theorems.hex_6d.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0183
import Theorems.hex_c2.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0184
import Theorems.hex_ea.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0185
import Theorems.hex_7a.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0186
import Theorems.hex_83.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0187
import Theorems.hex_61.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0188
import Theorems.hex_8d.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0189
import Theorems.hex_71.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0190
import Theorems.hex_3a.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0191
import Theorems.hex_e2.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0192
import Theorems.hex_fc.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0193
import Theorems.hex_4f.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0194
import Theorems.hex_57.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0195
import Theorems.hex_96.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0196
import Theorems.hex_88.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0197
import Theorems.hex_e0.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0198
import Theorems.hex_f1.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0199
import Theorems.hex_1b.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0200

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51521500 <= b) (hhi : b < 51522000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51521750 : b < 51521750 then
    if h_51521620 : b < 51521620 then
      if h_51521560 : b < 51521560 then
        if h_51521530 : b < 51521530 then
          if h_51521510 : b < 51521510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0151 b hb (by omega) (by omega)
          else
            if h_51521520 : b < 51521520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0152 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0153 b hb (by omega) (by omega)
        else
          if h_51521540 : b < 51521540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0154 b hb (by omega) (by omega)
          else
            if h_51521550 : b < 51521550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0155 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0156 b hb (by omega) (by omega)
      else
        if h_51521590 : b < 51521590 then
          if h_51521570 : b < 51521570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0157 b hb (by omega) (by omega)
          else
            if h_51521580 : b < 51521580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0158 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0159 b hb (by omega) (by omega)
        else
          if h_51521600 : b < 51521600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0160 b hb (by omega) (by omega)
          else
            if h_51521610 : b < 51521610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0161 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0162 b hb (by omega) (by omega)
    else
      if h_51521680 : b < 51521680 then
        if h_51521650 : b < 51521650 then
          if h_51521630 : b < 51521630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0163 b hb (by omega) (by omega)
          else
            if h_51521640 : b < 51521640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0164 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0165 b hb (by omega) (by omega)
        else
          if h_51521660 : b < 51521660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0166 b hb (by omega) (by omega)
          else
            if h_51521670 : b < 51521670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0167 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0168 b hb (by omega) (by omega)
      else
        if h_51521710 : b < 51521710 then
          if h_51521690 : b < 51521690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0169 b hb (by omega) (by omega)
          else
            if h_51521700 : b < 51521700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0170 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0171 b hb (by omega) (by omega)
        else
          if h_51521730 : b < 51521730 then
            if h_51521720 : b < 51521720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0172 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0173 b hb (by omega) (by omega)
          else
            if h_51521740 : b < 51521740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0174 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0175 b hb (by omega) (by omega)
  else
    if h_51521870 : b < 51521870 then
      if h_51521810 : b < 51521810 then
        if h_51521780 : b < 51521780 then
          if h_51521760 : b < 51521760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0176 b hb (by omega) (by omega)
          else
            if h_51521770 : b < 51521770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0177 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0178 b hb (by omega) (by omega)
        else
          if h_51521790 : b < 51521790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0179 b hb (by omega) (by omega)
          else
            if h_51521800 : b < 51521800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0180 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0181 b hb (by omega) (by omega)
      else
        if h_51521840 : b < 51521840 then
          if h_51521820 : b < 51521820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0182 b hb (by omega) (by omega)
          else
            if h_51521830 : b < 51521830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0183 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0184 b hb (by omega) (by omega)
        else
          if h_51521850 : b < 51521850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0185 b hb (by omega) (by omega)
          else
            if h_51521860 : b < 51521860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0186 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0187 b hb (by omega) (by omega)
    else
      if h_51521930 : b < 51521930 then
        if h_51521900 : b < 51521900 then
          if h_51521880 : b < 51521880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0188 b hb (by omega) (by omega)
          else
            if h_51521890 : b < 51521890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0189 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0190 b hb (by omega) (by omega)
        else
          if h_51521910 : b < 51521910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0191 b hb (by omega) (by omega)
          else
            if h_51521920 : b < 51521920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0192 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0193 b hb (by omega) (by omega)
      else
        if h_51521960 : b < 51521960 then
          if h_51521940 : b < 51521940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0194 b hb (by omega) (by omega)
          else
            if h_51521950 : b < 51521950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0195 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0196 b hb (by omega) (by omega)
        else
          if h_51521980 : b < 51521980 then
            if h_51521970 : b < 51521970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0197 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0198 b hb (by omega) (by omega)
          else
            if h_51521990 : b < 51521990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0199 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0200 b hb (by omega) (by omega)
