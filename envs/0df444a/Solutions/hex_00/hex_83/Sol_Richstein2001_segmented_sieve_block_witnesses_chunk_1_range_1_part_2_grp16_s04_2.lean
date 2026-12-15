-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:35:04.058752+00:00
-- url     : https://prove2.me/submissions/ebfef4cd-cfec-4f96-a349-ea8214b36aee

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_93.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0151
import Theorems.hex_c3.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0152
import Theorems.hex_49.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0153
import Theorems.hex_06.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0154
import Theorems.hex_4b.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0155
import Theorems.hex_08.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0156
import Theorems.hex_7e.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0157
import Theorems.hex_e5.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0158
import Theorems.hex_2a.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0159
import Theorems.hex_3d.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0160
import Theorems.hex_f5.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0161
import Theorems.hex_53.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0162
import Theorems.hex_a0.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0163
import Theorems.hex_db.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0164
import Theorems.hex_39.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0165
import Theorems.hex_7e.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0166
import Theorems.hex_39.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0167
import Theorems.hex_2d.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0168
import Theorems.hex_d3.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0169
import Theorems.hex_4b.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0170
import Theorems.hex_e4.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0171
import Theorems.hex_a2.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0172
import Theorems.hex_fb.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0173
import Theorems.hex_1c.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0174
import Theorems.hex_58.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0175
import Theorems.hex_c4.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0176
import Theorems.hex_56.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0177
import Theorems.hex_66.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0178
import Theorems.hex_dc.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0179
import Theorems.hex_66.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0180
import Theorems.hex_10.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0181
import Theorems.hex_47.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0182
import Theorems.hex_30.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0183
import Theorems.hex_7a.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0184
import Theorems.hex_24.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0185
import Theorems.hex_68.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0186
import Theorems.hex_0c.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0187
import Theorems.hex_aa.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0188
import Theorems.hex_48.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0189
import Theorems.hex_3d.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0190
import Theorems.hex_0c.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0191
import Theorems.hex_39.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0192
import Theorems.hex_47.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0193
import Theorems.hex_51.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0194
import Theorems.hex_a3.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0195
import Theorems.hex_91.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0196
import Theorems.hex_90.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0197
import Theorems.hex_8e.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0198
import Theorems.hex_d0.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0199
import Theorems.hex_b2.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0200

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51601500 <= b) (hhi : b < 51602000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51601750 : b < 51601750 then
    if h_51601620 : b < 51601620 then
      if h_51601560 : b < 51601560 then
        if h_51601530 : b < 51601530 then
          if h_51601510 : b < 51601510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0151 b hb (by omega) (by omega)
          else
            if h_51601520 : b < 51601520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0152 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0153 b hb (by omega) (by omega)
        else
          if h_51601540 : b < 51601540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0154 b hb (by omega) (by omega)
          else
            if h_51601550 : b < 51601550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0155 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0156 b hb (by omega) (by omega)
      else
        if h_51601590 : b < 51601590 then
          if h_51601570 : b < 51601570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0157 b hb (by omega) (by omega)
          else
            if h_51601580 : b < 51601580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0158 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0159 b hb (by omega) (by omega)
        else
          if h_51601600 : b < 51601600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0160 b hb (by omega) (by omega)
          else
            if h_51601610 : b < 51601610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0161 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0162 b hb (by omega) (by omega)
    else
      if h_51601680 : b < 51601680 then
        if h_51601650 : b < 51601650 then
          if h_51601630 : b < 51601630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0163 b hb (by omega) (by omega)
          else
            if h_51601640 : b < 51601640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0164 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0165 b hb (by omega) (by omega)
        else
          if h_51601660 : b < 51601660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0166 b hb (by omega) (by omega)
          else
            if h_51601670 : b < 51601670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0167 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0168 b hb (by omega) (by omega)
      else
        if h_51601710 : b < 51601710 then
          if h_51601690 : b < 51601690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0169 b hb (by omega) (by omega)
          else
            if h_51601700 : b < 51601700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0170 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0171 b hb (by omega) (by omega)
        else
          if h_51601730 : b < 51601730 then
            if h_51601720 : b < 51601720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0172 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0173 b hb (by omega) (by omega)
          else
            if h_51601740 : b < 51601740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0174 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0175 b hb (by omega) (by omega)
  else
    if h_51601870 : b < 51601870 then
      if h_51601810 : b < 51601810 then
        if h_51601780 : b < 51601780 then
          if h_51601760 : b < 51601760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0176 b hb (by omega) (by omega)
          else
            if h_51601770 : b < 51601770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0177 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0178 b hb (by omega) (by omega)
        else
          if h_51601790 : b < 51601790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0179 b hb (by omega) (by omega)
          else
            if h_51601800 : b < 51601800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0180 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0181 b hb (by omega) (by omega)
      else
        if h_51601840 : b < 51601840 then
          if h_51601820 : b < 51601820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0182 b hb (by omega) (by omega)
          else
            if h_51601830 : b < 51601830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0183 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0184 b hb (by omega) (by omega)
        else
          if h_51601850 : b < 51601850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0185 b hb (by omega) (by omega)
          else
            if h_51601860 : b < 51601860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0186 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0187 b hb (by omega) (by omega)
    else
      if h_51601930 : b < 51601930 then
        if h_51601900 : b < 51601900 then
          if h_51601880 : b < 51601880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0188 b hb (by omega) (by omega)
          else
            if h_51601890 : b < 51601890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0189 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0190 b hb (by omega) (by omega)
        else
          if h_51601910 : b < 51601910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0191 b hb (by omega) (by omega)
          else
            if h_51601920 : b < 51601920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0192 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0193 b hb (by omega) (by omega)
      else
        if h_51601960 : b < 51601960 then
          if h_51601940 : b < 51601940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0194 b hb (by omega) (by omega)
          else
            if h_51601950 : b < 51601950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0195 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0196 b hb (by omega) (by omega)
        else
          if h_51601980 : b < 51601980 then
            if h_51601970 : b < 51601970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0197 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0198 b hb (by omega) (by omega)
          else
            if h_51601990 : b < 51601990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0199 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0200 b hb (by omega) (by omega)
