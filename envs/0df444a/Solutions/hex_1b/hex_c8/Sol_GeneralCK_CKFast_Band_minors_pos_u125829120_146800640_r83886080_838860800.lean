-- Prove2me | solution 1 for GeneralCK.CKFast.Band.minors_pos_u125829120_146800640_r83886080_838860800
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-09-27T11:19:04.209565+00:00
-- url     : https://prove2.me/submissions/2eeb5ec5-7e4c-4818-94f2-6a2ee4575f55

import Theorems.hex_9c.hex_dd.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_128450560_r101580800_107479040
import Theorems.hex_2b.hex_df.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_128450560_r107479040_119275520
import Theorems.hex_16.hex_77.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_128450560_r119275520_131072000
import Theorems.hex_d5.hex_d8.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_128450560_r131072000_142868480
import Theorems.hex_0d.hex_33.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_128450560_r83886080_89784320
import Theorems.hex_f4.hex_15.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_128450560_r89784320_95682560
import Theorems.hex_43.hex_4c.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_128450560_r95682560_101580800
import Theorems.hex_b4.hex_9b.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r142868480_154664960
import Theorems.hex_fa.hex_4a.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r154664960_166461440
import Theorems.hex_25.hex_e9.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r166461440_178257920
import Theorems.hex_77.hex_d8.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r178257920_190054400
import Theorems.hex_ad.hex_b1.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r190054400_201850880
import Theorems.hex_ed.hex_d4.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r201850880_225443840
import Theorems.hex_87.hex_ec.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r225443840_249036800
import Theorems.hex_28.hex_4d.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r249036800_272629760
import Theorems.hex_86.hex_e9.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_131072000_r272629760_296222720
import Theorems.hex_7c.hex_93.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r296222720_319815680
import Theorems.hex_7d.hex_b6.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r319815680_343408640
import Theorems.hex_a0.hex_5b.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r343408640_367001600
import Theorems.hex_a6.hex_c4.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r367001600_390594560
import Theorems.hex_f9.hex_df.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r390594560_414187520
import Theorems.hex_af.hex_30.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r414187520_461373440
import Theorems.hex_72.hex_0a.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r461373440_508559360
import Theorems.hex_67.hex_23.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r508559360_555745280
import Theorems.hex_fc.hex_40.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r555745280_602931200
import Theorems.hex_45.hex_e4.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r602931200_650117120
import Theorems.hex_05.hex_ab.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r650117120_697303040
import Theorems.hex_45.hex_c5.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r697303040_744488960
import Theorems.hex_aa.hex_fe.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_136314880_r744488960_791674880
import Theorems.hex_2a.hex_1e.Thm_GeneralCK_CKFast_Band_minors_pos_u125829120_146800640_r791674880_838860800
import Theorems.hex_ab.hex_90.Thm_GeneralCK_CKFast_Band_minors_pos_u128450560_131072000_r101580800_107479040
import Theorems.hex_79.hex_a5.Thm_GeneralCK_CKFast_Band_minors_pos_u128450560_131072000_r107479040_119275520
import Theorems.hex_77.hex_d2.Thm_GeneralCK_CKFast_Band_minors_pos_u128450560_131072000_r119275520_131072000
import Theorems.hex_96.hex_23.Thm_GeneralCK_CKFast_Band_minors_pos_u128450560_131072000_r131072000_142868480
import Theorems.hex_e9.hex_e2.Thm_GeneralCK_CKFast_Band_minors_pos_u128450560_131072000_r83886080_89784320
import Theorems.hex_a2.hex_64.Thm_GeneralCK_CKFast_Band_minors_pos_u128450560_131072000_r89784320_95682560
import Theorems.hex_54.hex_57.Thm_GeneralCK_CKFast_Band_minors_pos_u128450560_131072000_r95682560_101580800
import Theorems.hex_bf.hex_85.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_133693440_r101580800_107479040
import Theorems.hex_b1.hex_03.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_133693440_r107479040_119275520
import Theorems.hex_25.hex_ed.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_133693440_r119275520_131072000
import Theorems.hex_82.hex_2d.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_133693440_r131072000_142868480
import Theorems.hex_c4.hex_09.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_133693440_r83886080_89784320
import Theorems.hex_c0.hex_85.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_133693440_r89784320_95682560
import Theorems.hex_83.hex_09.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_133693440_r95682560_101580800
import Theorems.hex_8d.hex_5e.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r142868480_154664960
import Theorems.hex_13.hex_ec.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r154664960_166461440
import Theorems.hex_1e.hex_80.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r166461440_178257920
import Theorems.hex_1d.hex_9d.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r178257920_190054400
import Theorems.hex_b3.hex_bd.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r190054400_201850880
import Theorems.hex_aa.hex_38.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r201850880_225443840
import Theorems.hex_38.hex_01.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r225443840_249036800
import Theorems.hex_75.hex_74.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r249036800_272629760
import Theorems.hex_2b.hex_df.Thm_GeneralCK_CKFast_Band_minors_pos_u131072000_136314880_r272629760_296222720
import Theorems.hex_32.hex_88.Thm_GeneralCK_CKFast_Band_minors_pos_u133693440_136314880_r101580800_107479040
import Theorems.hex_e9.hex_d9.Thm_GeneralCK_CKFast_Band_minors_pos_u133693440_136314880_r107479040_113377280
import Theorems.hex_39.hex_81.Thm_GeneralCK_CKFast_Band_minors_pos_u133693440_136314880_r113377280_119275520
import Theorems.hex_5c.hex_24.Thm_GeneralCK_CKFast_Band_minors_pos_u133693440_136314880_r119275520_131072000
import Theorems.hex_9d.hex_20.Thm_GeneralCK_CKFast_Band_minors_pos_u133693440_136314880_r131072000_142868480
import Theorems.hex_d9.hex_a4.Thm_GeneralCK_CKFast_Band_minors_pos_u133693440_136314880_r83886080_89784320
import Theorems.hex_22.hex_0a.Thm_GeneralCK_CKFast_Band_minors_pos_u133693440_136314880_r89784320_95682560
import Theorems.hex_21.hex_5d.Thm_GeneralCK_CKFast_Band_minors_pos_u133693440_136314880_r95682560_101580800
import Theorems.hex_2c.hex_03.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r101580800_107479040
import Theorems.hex_42.hex_21.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r107479040_113377280
import Theorems.hex_99.hex_66.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r113377280_119275520
import Theorems.hex_5f.hex_18.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r119275520_131072000
import Theorems.hex_ef.hex_0d.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r131072000_142868480
import Theorems.hex_03.hex_d5.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r142868480_154664960
import Theorems.hex_da.hex_49.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r83886080_89784320
import Theorems.hex_f4.hex_ba.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r89784320_95682560
import Theorems.hex_f4.hex_a3.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_138936320_r95682560_101580800
import Theorems.hex_e6.hex_ea.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r154664960_166461440
import Theorems.hex_90.hex_66.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r166461440_178257920
import Theorems.hex_1c.hex_e9.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r178257920_190054400
import Theorems.hex_f1.hex_d1.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r190054400_201850880
import Theorems.hex_41.hex_4c.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r201850880_213647360
import Theorems.hex_86.hex_be.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r213647360_225443840
import Theorems.hex_cd.hex_7a.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r225443840_249036800
import Theorems.hex_c9.hex_78.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r249036800_272629760
import Theorems.hex_c3.hex_32.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r272629760_296222720
import Theorems.hex_3b.hex_0b.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_141557760_r296222720_319815680
import Theorems.hex_c4.hex_d8.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r319815680_343408640
import Theorems.hex_5f.hex_70.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r343408640_367001600
import Theorems.hex_b5.hex_1e.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r367001600_390594560
import Theorems.hex_2d.hex_28.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r390594560_414187520
import Theorems.hex_7f.hex_bb.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r414187520_437780480
import Theorems.hex_20.hex_fa.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r437780480_461373440
import Theorems.hex_11.hex_6b.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r461373440_508559360
import Theorems.hex_e7.hex_8b.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r508559360_555745280
import Theorems.hex_66.hex_fa.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r555745280_602931200
import Theorems.hex_a7.hex_66.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r602931200_650117120
import Theorems.hex_07.hex_19.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r650117120_697303040
import Theorems.hex_2d.hex_9b.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r697303040_744488960
import Theorems.hex_ac.hex_69.Thm_GeneralCK_CKFast_Band_minors_pos_u136314880_146800640_r744488960_791674880
import Theorems.hex_23.hex_cc.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r101580800_107479040
import Theorems.hex_03.hex_6d.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r107479040_113377280
import Theorems.hex_ba.hex_f8.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r113377280_119275520
import Theorems.hex_35.hex_6a.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r119275520_131072000
import Theorems.hex_81.hex_30.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r131072000_142868480
import Theorems.hex_09.hex_9a.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r142868480_154664960
import Theorems.hex_c6.hex_8d.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r83886080_89784320
import Theorems.hex_c4.hex_5f.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r89784320_95682560
import Theorems.hex_ba.hex_bf.Thm_GeneralCK_CKFast_Band_minors_pos_u138936320_141557760_r95682560_101580800
import Theorems.hex_37.hex_fa.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r101580800_107479040
import Theorems.hex_51.hex_56.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r107479040_113377280
import Theorems.hex_69.hex_6a.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r113377280_119275520
import Theorems.hex_58.hex_7f.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r119275520_131072000
import Theorems.hex_8b.hex_b6.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r131072000_142868480
import Theorems.hex_c2.hex_20.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r142868480_154664960
import Theorems.hex_9d.hex_03.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r83886080_89784320
import Theorems.hex_35.hex_a7.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r89784320_95682560
import Theorems.hex_65.hex_e7.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_144179200_r95682560_101580800
import Theorems.hex_9e.hex_8a.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r154664960_166461440
import Theorems.hex_b1.hex_31.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r166461440_178257920
import Theorems.hex_88.hex_14.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r178257920_190054400
import Theorems.hex_1f.hex_04.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r190054400_201850880
import Theorems.hex_f0.hex_ee.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r201850880_213647360
import Theorems.hex_8d.hex_21.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r213647360_225443840
import Theorems.hex_37.hex_77.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r225443840_249036800
import Theorems.hex_4a.hex_59.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r249036800_272629760
import Theorems.hex_88.hex_54.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r272629760_296222720
import Theorems.hex_a7.hex_3a.Thm_GeneralCK_CKFast_Band_minors_pos_u141557760_146800640_r296222720_319815680
import Theorems.hex_08.hex_18.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r101580800_107479040
import Theorems.hex_cd.hex_d8.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r107479040_113377280
import Theorems.hex_68.hex_5c.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r113377280_119275520
import Theorems.hex_43.hex_6b.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r119275520_131072000
import Theorems.hex_4d.hex_55.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r131072000_142868480
import Theorems.hex_ad.hex_ce.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r142868480_154664960
import Theorems.hex_ba.hex_d4.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r83886080_89784320
import Theorems.hex_ff.hex_83.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r89784320_95682560
import Theorems.hex_8e.hex_44.Thm_GeneralCK_CKFast_Band_minors_pos_u144179200_146800640_r95682560_101580800

theorem solution : ∀ u rho : ℝ, u ∈ Set.Icc (3/20 : ℝ) (7/40 : ℝ) →
    rho ∈ Set.Icc (1/10 : ℝ) (1 : ℝ) → rho < 1 →
      0 < GeneralCK.Correction.Mleft (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) ∧
      0 < GeneralCK.Correction.Mdet (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) := by
  intro u rho hu hr hr1
  rcases le_or_gt rho (11/20 : ℝ) with h | h
  · have hr : rho ∈ Set.Icc (1/10 : ℝ) (11/20 : ℝ) := ⟨hr.1, h⟩
    rcases le_or_gt rho (13/40 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (13/40 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (17/80 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (1/10 : ℝ) (17/80 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (5/32 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (1/10 : ℝ) (5/32 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (41/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (1/10 : ℝ) (41/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (49/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/20 : ℝ) (49/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u125829120_128450560_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u125829120_128450560_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (49/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u128450560_131072000_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u128450560_131072000_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (49/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/20 : ℝ) (49/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u125829120_128450560_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u125829120_128450560_r101580800_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (49/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u128450560_131072000_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u128450560_131072000_r101580800_107479040 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (51/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (5/32 : ℝ) (51/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u131072000_133693440_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u131072000_133693440_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (51/320 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u133693440_136314880_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u133693440_136314880_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (51/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (5/32 : ℝ) (51/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u131072000_133693440_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u131072000_133693440_r101580800_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (51/320 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u133693440_136314880_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u133693440_136314880_r101580800_107479040 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (41/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (49/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/20 : ℝ) (49/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u125829120_128450560_r107479040_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (49/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u128450560_131072000_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (49/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/20 : ℝ) (49/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u125829120_128450560_r119275520_131072000 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (49/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u128450560_131072000_r119275520_131072000 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (51/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (5/32 : ℝ) (51/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u131072000_133693440_r107479040_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (51/320 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (173/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (41/320 : ℝ) (173/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u133693440_136314880_r107479040_113377280 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (173/1280 : ℝ) (91/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u133693440_136314880_r113377280_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (51/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (5/32 : ℝ) (51/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u131072000_133693440_r119275520_131072000 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (51/320 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u133693440_136314880_r119275520_131072000 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (41/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (1/10 : ℝ) (41/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (53/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (13/80 : ℝ) (53/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (53/320 : ℝ) (27/160 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (53/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (13/80 : ℝ) (53/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r101580800_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (53/320 : ℝ) (27/160 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r101580800_107479040 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (11/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (27/160 : ℝ) (11/64 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (11/64 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (11/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (27/160 : ℝ) (11/64 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r101580800_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (11/64 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r101580800_107479040 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (41/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (53/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (13/80 : ℝ) (53/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (173/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (41/320 : ℝ) (173/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r107479040_113377280 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (173/1280 : ℝ) (91/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r113377280_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (53/320 : ℝ) (27/160 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (173/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (41/320 : ℝ) (173/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r107479040_113377280 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (173/1280 : ℝ) (91/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r113377280_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (53/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (13/80 : ℝ) (53/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r119275520_131072000 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (53/320 : ℝ) (27/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r119275520_131072000 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (11/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (27/160 : ℝ) (11/64 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (173/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (41/320 : ℝ) (173/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r107479040_113377280 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (173/1280 : ℝ) (91/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r113377280_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (11/64 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (173/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (41/320 : ℝ) (173/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r107479040_113377280 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (173/1280 : ℝ) (91/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r113377280_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (11/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (27/160 : ℝ) (11/64 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r119275520_131072000 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (11/64 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r119275520_131072000 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (5/32 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (59/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (5/32 : ℝ) (59/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (49/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (3/20 : ℝ) (49/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u125829120_128450560_r131072000_142868480 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (49/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u128450560_131072000_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r142868480_154664960 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (51/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (5/32 : ℝ) (51/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u131072000_133693440_r131072000_142868480 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (51/320 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u133693440_136314880_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r142868480_154664960 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (59/320 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r166461440_178257920 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r166461440_178257920 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (59/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (5/32 : ℝ) (59/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (53/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (13/80 : ℝ) (53/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r131072000_142868480 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (53/320 : ℝ) (27/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (53/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (13/80 : ℝ) (53/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u136314880_138936320_r142868480_154664960 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (53/320 : ℝ) (27/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u138936320_141557760_r142868480_154664960 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (11/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (27/160 : ℝ) (11/64 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r131072000_142868480 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (11/64 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (11/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (27/160 : ℝ) (11/64 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u141557760_144179200_r142868480_154664960 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (11/64 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u144179200_146800640_r142868480_154664960 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (59/320 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r166461440_178257920 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r166461440_178257920 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (17/80 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (43/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (17/80 : ℝ) (43/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (77/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/80 : ℝ) (77/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (29/128 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/80 : ℝ) (29/128 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r178257920_190054400 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (29/128 : ℝ) (77/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r190054400_201850880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (29/128 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/80 : ℝ) (29/128 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r178257920_190054400 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (29/128 : ℝ) (77/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r190054400_201850880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (77/320 : ℝ) (43/160 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r201850880_225443840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r201850880_225443840 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (77/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/80 : ℝ) (77/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (29/128 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/80 : ℝ) (29/128 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r178257920_190054400 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (29/128 : ℝ) (77/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r190054400_201850880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (29/128 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/80 : ℝ) (29/128 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r178257920_190054400 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (29/128 : ℝ) (77/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r190054400_201850880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (77/320 : ℝ) (43/160 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (163/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (77/320 : ℝ) (163/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r201850880_213647360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (163/640 : ℝ) (43/160 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r213647360_225443840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (163/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (77/320 : ℝ) (163/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r201850880_213647360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (163/640 : ℝ) (43/160 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r213647360_225443840 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (43/160 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (19/64 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (43/160 : ℝ) (19/64 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r225443840_249036800 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r225443840_249036800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (19/64 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r249036800_272629760 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r249036800_272629760 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (19/64 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (43/160 : ℝ) (19/64 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r225443840_249036800 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r225443840_249036800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (19/64 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r249036800_272629760 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r249036800_272629760 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (13/40 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (7/16 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (13/40 : ℝ) (7/16 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (61/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (13/40 : ℝ) (61/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (113/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (13/40 : ℝ) (113/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (5/32 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (3/20 : ℝ) (5/32 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u125829120_131072000_r272629760_296222720 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (5/32 : ℝ) (13/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u131072000_136314880_r272629760_296222720 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (113/320 : ℝ) (61/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r296222720_319815680 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (113/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (13/40 : ℝ) (113/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r272629760_296222720 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r272629760_296222720 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (113/320 : ℝ) (61/160 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (27/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (13/80 : ℝ) (27/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u136314880_141557760_r296222720_319815680 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (27/160 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u141557760_146800640_r296222720_319815680 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (61/160 : ℝ) (7/16 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (131/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/160 : ℝ) (131/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r319815680_343408640 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (131/320 : ℝ) (7/16 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r343408640_367001600 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (131/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/160 : ℝ) (131/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r319815680_343408640 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (131/320 : ℝ) (7/16 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r343408640_367001600 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (7/16 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (79/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (7/16 : ℝ) (79/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (149/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (7/16 : ℝ) (149/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r367001600_390594560 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (149/320 : ℝ) (79/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r390594560_414187520 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (149/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (7/16 : ℝ) (149/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r367001600_390594560 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (149/320 : ℝ) (79/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r390594560_414187520 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (79/160 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r414187520_461373440 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (167/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (79/160 : ℝ) (167/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r414187520_437780480 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (167/320 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r437780480_461373440 u rho hu hr hr1
  · have hr : rho ∈ Set.Icc (11/20 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
    rcases le_or_gt rho (31/40 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (11/20 : ℝ) (31/40 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (53/80 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (11/20 : ℝ) (53/80 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (97/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (11/20 : ℝ) (97/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r461373440_508559360 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r461373440_508559360 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (97/160 : ℝ) (53/80 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r508559360_555745280 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r508559360_555745280 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (53/80 : ℝ) (31/40 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (23/32 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (53/80 : ℝ) (23/32 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r555745280_602931200 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r555745280_602931200 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (23/32 : ℝ) (31/40 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r602931200_650117120 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r602931200_650117120 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (31/40 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (71/80 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (31/40 : ℝ) (71/80 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (133/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (31/40 : ℝ) (133/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r650117120_697303040 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r650117120_697303040 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (133/160 : ℝ) (71/80 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r697303040_744488960 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r697303040_744488960 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (71/80 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (151/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (71/80 : ℝ) (151/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (13/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (3/20 : ℝ) (13/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u125829120_136314880_r744488960_791674880 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (13/80 : ℝ) (7/40 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u136314880_146800640_r744488960_791674880 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (151/160 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u125829120_146800640_r791674880_838860800 u rho hu hr hr1
