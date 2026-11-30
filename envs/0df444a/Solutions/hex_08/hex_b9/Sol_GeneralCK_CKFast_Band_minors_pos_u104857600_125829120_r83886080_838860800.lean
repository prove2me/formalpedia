-- Prove2me | solution 1 for GeneralCK.CKFast.Band.minors_pos_u104857600_125829120_r83886080_838860800
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-09-27T11:17:04.310925+00:00
-- url     : https://prove2.me/submissions/42f19447-7713-4ad8-aa15-dc9d105d8131

import Theorems.hex_f1.hex_0e.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_107479040_r107479040_119275520
import Theorems.hex_7d.hex_98.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_107479040_r119275520_131072000
import Theorems.hex_d4.hex_61.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_107479040_r83886080_89784320
import Theorems.hex_eb.hex_b7.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_107479040_r89784320_95682560
import Theorems.hex_09.hex_c4.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_107479040_r95682560_107479040
import Theorems.hex_ec.hex_93.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_110100480_r131072000_142868480
import Theorems.hex_6d.hex_b1.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_110100480_r142868480_154664960
import Theorems.hex_f1.hex_9b.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_110100480_r154664960_166461440
import Theorems.hex_f0.hex_4c.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_110100480_r166461440_178257920
import Theorems.hex_08.hex_1d.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_110100480_r178257920_201850880
import Theorems.hex_92.hex_bc.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_110100480_r201850880_225443840
import Theorems.hex_11.hex_eb.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_110100480_r225443840_249036800
import Theorems.hex_02.hex_66.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_110100480_r249036800_272629760
import Theorems.hex_3b.hex_3d.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r272629760_296222720
import Theorems.hex_2f.hex_e2.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r296222720_319815680
import Theorems.hex_3d.hex_55.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r319815680_343408640
import Theorems.hex_f8.hex_82.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r343408640_367001600
import Theorems.hex_ea.hex_e0.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r367001600_414187520
import Theorems.hex_6c.hex_25.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r414187520_461373440
import Theorems.hex_5b.hex_b5.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r461373440_508559360
import Theorems.hex_39.hex_2a.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r508559360_555745280
import Theorems.hex_42.hex_f4.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r555745280_602931200
import Theorems.hex_64.hex_76.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_115343360_r602931200_650117120
import Theorems.hex_22.hex_79.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_125829120_r650117120_697303040
import Theorems.hex_65.hex_45.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_125829120_r697303040_744488960
import Theorems.hex_e2.hex_00.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_125829120_r744488960_791674880
import Theorems.hex_8a.hex_a6.Thm_GeneralCK_CKFast_Band_minors_pos_u104857600_125829120_r791674880_838860800
import Theorems.hex_de.hex_b2.Thm_GeneralCK_CKFast_Band_minors_pos_u107479040_110100480_r107479040_119275520
import Theorems.hex_f6.hex_d3.Thm_GeneralCK_CKFast_Band_minors_pos_u107479040_110100480_r119275520_131072000
import Theorems.hex_44.hex_2e.Thm_GeneralCK_CKFast_Band_minors_pos_u107479040_110100480_r83886080_89784320
import Theorems.hex_78.hex_2f.Thm_GeneralCK_CKFast_Band_minors_pos_u107479040_110100480_r89784320_95682560
import Theorems.hex_ba.hex_d5.Thm_GeneralCK_CKFast_Band_minors_pos_u107479040_110100480_r95682560_107479040
import Theorems.hex_c0.hex_c6.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_112721920_r107479040_119275520
import Theorems.hex_aa.hex_da.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_112721920_r119275520_131072000
import Theorems.hex_68.hex_90.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_112721920_r83886080_89784320
import Theorems.hex_77.hex_b7.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_112721920_r89784320_95682560
import Theorems.hex_db.hex_e8.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_112721920_r95682560_107479040
import Theorems.hex_a1.hex_43.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_115343360_r131072000_142868480
import Theorems.hex_ef.hex_21.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_115343360_r142868480_154664960
import Theorems.hex_55.hex_28.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_115343360_r154664960_166461440
import Theorems.hex_26.hex_73.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_115343360_r166461440_178257920
import Theorems.hex_1a.hex_79.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_115343360_r178257920_201850880
import Theorems.hex_29.hex_ef.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_115343360_r201850880_225443840
import Theorems.hex_cb.hex_18.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_115343360_r225443840_249036800
import Theorems.hex_3a.hex_d9.Thm_GeneralCK_CKFast_Band_minors_pos_u110100480_115343360_r249036800_272629760
import Theorems.hex_9b.hex_6a.Thm_GeneralCK_CKFast_Band_minors_pos_u112721920_115343360_r107479040_119275520
import Theorems.hex_bf.hex_b1.Thm_GeneralCK_CKFast_Band_minors_pos_u112721920_115343360_r119275520_131072000
import Theorems.hex_0c.hex_a7.Thm_GeneralCK_CKFast_Band_minors_pos_u112721920_115343360_r83886080_89784320
import Theorems.hex_11.hex_2d.Thm_GeneralCK_CKFast_Band_minors_pos_u112721920_115343360_r89784320_95682560
import Theorems.hex_15.hex_57.Thm_GeneralCK_CKFast_Band_minors_pos_u112721920_115343360_r95682560_107479040
import Theorems.hex_04.hex_b2.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_117964800_r107479040_119275520
import Theorems.hex_2d.hex_e2.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_117964800_r119275520_131072000
import Theorems.hex_22.hex_0b.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_117964800_r83886080_89784320
import Theorems.hex_8a.hex_75.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_117964800_r89784320_95682560
import Theorems.hex_be.hex_fd.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_117964800_r95682560_107479040
import Theorems.hex_ea.hex_a4.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r131072000_142868480
import Theorems.hex_b8.hex_0f.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r142868480_154664960
import Theorems.hex_16.hex_9e.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r154664960_166461440
import Theorems.hex_ed.hex_c5.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r166461440_178257920
import Theorems.hex_c6.hex_cd.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r178257920_190054400
import Theorems.hex_e6.hex_a6.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r190054400_201850880
import Theorems.hex_b5.hex_56.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r201850880_225443840
import Theorems.hex_d3.hex_6a.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r225443840_249036800
import Theorems.hex_7c.hex_b0.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_120586240_r249036800_272629760
import Theorems.hex_3b.hex_18.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r272629760_296222720
import Theorems.hex_27.hex_14.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r296222720_319815680
import Theorems.hex_ec.hex_f3.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r319815680_343408640
import Theorems.hex_32.hex_b7.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r343408640_367001600
import Theorems.hex_60.hex_2b.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r367001600_390594560
import Theorems.hex_30.hex_42.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r390594560_414187520
import Theorems.hex_2c.hex_20.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r414187520_461373440
import Theorems.hex_30.hex_ef.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r461373440_508559360
import Theorems.hex_7c.hex_ed.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r508559360_555745280
import Theorems.hex_ea.hex_4f.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r555745280_602931200
import Theorems.hex_8a.hex_02.Thm_GeneralCK_CKFast_Band_minors_pos_u115343360_125829120_r602931200_650117120
import Theorems.hex_68.hex_91.Thm_GeneralCK_CKFast_Band_minors_pos_u117964800_120586240_r101580800_107479040
import Theorems.hex_64.hex_36.Thm_GeneralCK_CKFast_Band_minors_pos_u117964800_120586240_r107479040_119275520
import Theorems.hex_bc.hex_2e.Thm_GeneralCK_CKFast_Band_minors_pos_u117964800_120586240_r119275520_131072000
import Theorems.hex_d1.hex_c4.Thm_GeneralCK_CKFast_Band_minors_pos_u117964800_120586240_r83886080_89784320
import Theorems.hex_11.hex_f1.Thm_GeneralCK_CKFast_Band_minors_pos_u117964800_120586240_r89784320_95682560
import Theorems.hex_2d.hex_34.Thm_GeneralCK_CKFast_Band_minors_pos_u117964800_120586240_r95682560_101580800
import Theorems.hex_95.hex_97.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_123207680_r101580800_107479040
import Theorems.hex_21.hex_a4.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_123207680_r107479040_119275520
import Theorems.hex_56.hex_38.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_123207680_r119275520_131072000
import Theorems.hex_42.hex_f4.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_123207680_r131072000_142868480
import Theorems.hex_32.hex_59.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_123207680_r83886080_89784320
import Theorems.hex_22.hex_1b.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_123207680_r89784320_95682560
import Theorems.hex_3e.hex_9a.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_123207680_r95682560_101580800
import Theorems.hex_bb.hex_d7.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_125829120_r142868480_154664960
import Theorems.hex_ae.hex_67.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_125829120_r154664960_166461440
import Theorems.hex_f7.hex_87.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_125829120_r166461440_178257920
import Theorems.hex_51.hex_b0.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_125829120_r178257920_190054400
import Theorems.hex_9f.hex_26.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_125829120_r190054400_201850880
import Theorems.hex_69.hex_13.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_125829120_r201850880_225443840
import Theorems.hex_f8.hex_7e.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_125829120_r225443840_249036800
import Theorems.hex_1f.hex_9b.Thm_GeneralCK_CKFast_Band_minors_pos_u120586240_125829120_r249036800_272629760
import Theorems.hex_a4.hex_91.Thm_GeneralCK_CKFast_Band_minors_pos_u123207680_125829120_r101580800_107479040
import Theorems.hex_a3.hex_1b.Thm_GeneralCK_CKFast_Band_minors_pos_u123207680_125829120_r107479040_119275520
import Theorems.hex_16.hex_57.Thm_GeneralCK_CKFast_Band_minors_pos_u123207680_125829120_r119275520_131072000
import Theorems.hex_c0.hex_a3.Thm_GeneralCK_CKFast_Band_minors_pos_u123207680_125829120_r131072000_142868480
import Theorems.hex_86.hex_c1.Thm_GeneralCK_CKFast_Band_minors_pos_u123207680_125829120_r83886080_89784320
import Theorems.hex_9f.hex_45.Thm_GeneralCK_CKFast_Band_minors_pos_u123207680_125829120_r89784320_95682560
import Theorems.hex_86.hex_49.Thm_GeneralCK_CKFast_Band_minors_pos_u123207680_125829120_r95682560_101580800

theorem solution : ∀ u rho : ℝ, u ∈ Set.Icc (1/8 : ℝ) (3/20 : ℝ) →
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
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (41/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (1/10 : ℝ) (41/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (21/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/8 : ℝ) (21/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (41/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (1/8 : ℝ) (41/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u104857600_107479040_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u104857600_107479040_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (41/320 : ℝ) (21/160 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u107479040_110100480_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u107479040_110100480_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (41/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (1/8 : ℝ) (41/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u104857600_107479040_r95682560_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (41/320 : ℝ) (21/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u107479040_110100480_r95682560_107479040 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (21/160 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (43/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (21/160 : ℝ) (43/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u110100480_112721920_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u110100480_112721920_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (43/320 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u112721920_115343360_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u112721920_115343360_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (43/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (21/160 : ℝ) (43/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u110100480_112721920_r95682560_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (43/320 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u112721920_115343360_r95682560_107479040 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (41/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (21/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/8 : ℝ) (21/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (41/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (1/8 : ℝ) (41/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u104857600_107479040_r107479040_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (41/320 : ℝ) (21/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u107479040_110100480_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (41/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (1/8 : ℝ) (41/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u104857600_107479040_r119275520_131072000 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (41/320 : ℝ) (21/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u107479040_110100480_r119275520_131072000 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (21/160 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (43/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (21/160 : ℝ) (43/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u110100480_112721920_r107479040_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (43/320 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u112721920_115343360_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (43/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (21/160 : ℝ) (43/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u110100480_112721920_r119275520_131072000 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (43/320 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u112721920_115343360_r119275520_131072000 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (41/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (1/10 : ℝ) (41/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (23/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (11/80 : ℝ) (23/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (9/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (11/80 : ℝ) (9/64 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u115343360_117964800_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u115343360_117964800_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (9/64 : ℝ) (23/160 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u117964800_120586240_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u117964800_120586240_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (9/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (11/80 : ℝ) (9/64 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u115343360_117964800_r95682560_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (9/64 : ℝ) (23/160 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u117964800_120586240_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u117964800_120586240_r101580800_107479040 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (23/160 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (73/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (1/10 : ℝ) (73/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (47/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (23/160 : ℝ) (47/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u120586240_123207680_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u120586240_123207680_r89784320_95682560 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (47/320 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (137/1280 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (1/10 : ℝ) (137/1280 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u123207680_125829120_r83886080_89784320 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (137/1280 : ℝ) (73/640 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u123207680_125829120_r89784320_95682560 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (73/640 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (47/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (23/160 : ℝ) (47/320 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u120586240_123207680_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u120586240_123207680_r101580800_107479040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (47/320 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (31/256 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (73/640 : ℝ) (31/256 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u123207680_125829120_r95682560_101580800 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (31/256 : ℝ) (41/320 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u123207680_125829120_r101580800_107479040 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (41/320 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (23/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (11/80 : ℝ) (23/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (9/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (11/80 : ℝ) (9/64 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u115343360_117964800_r107479040_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (9/64 : ℝ) (23/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u117964800_120586240_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (9/64 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (11/80 : ℝ) (9/64 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u115343360_117964800_r119275520_131072000 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (9/64 : ℝ) (23/160 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u117964800_120586240_r119275520_131072000 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (23/160 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (91/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (41/320 : ℝ) (91/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (47/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (23/160 : ℝ) (47/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u120586240_123207680_r107479040_119275520 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (47/320 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u123207680_125829120_r107479040_119275520 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (91/640 : ℝ) (5/32 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (47/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (23/160 : ℝ) (47/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u120586240_123207680_r119275520_131072000 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (47/320 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u123207680_125829120_r119275520_131072000 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (5/32 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (59/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (5/32 : ℝ) (59/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (21/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/8 : ℝ) (21/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u104857600_110100480_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u104857600_110100480_r142868480_154664960 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (21/160 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u110100480_115343360_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u110100480_115343360_r142868480_154664960 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (59/320 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (21/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/8 : ℝ) (21/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u104857600_110100480_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u104857600_110100480_r166461440_178257920 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (21/160 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u110100480_115343360_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u110100480_115343360_r166461440_178257920 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (59/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (5/32 : ℝ) (59/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (23/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (11/80 : ℝ) (23/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r142868480_154664960 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (23/160 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (109/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (5/32 : ℝ) (109/640 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (47/320 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (23/160 : ℝ) (47/320 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u120586240_123207680_r131072000_142868480 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (47/320 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u123207680_125829120_r131072000_142868480 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (109/640 : ℝ) (59/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u120586240_125829120_r142868480_154664960 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (59/320 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (23/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (11/80 : ℝ) (23/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r166461440_178257920 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (23/160 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (127/640 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (59/320 : ℝ) (127/640 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u120586240_125829120_r154664960_166461440 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (127/640 : ℝ) (17/80 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u120586240_125829120_r166461440_178257920 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (17/80 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (43/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (17/80 : ℝ) (43/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (77/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/80 : ℝ) (77/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (21/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/8 : ℝ) (21/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u104857600_110100480_r178257920_201850880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (21/160 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u110100480_115343360_r178257920_201850880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (77/320 : ℝ) (43/160 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (21/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/8 : ℝ) (21/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u104857600_110100480_r201850880_225443840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (21/160 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u110100480_115343360_r201850880_225443840 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (77/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/80 : ℝ) (77/320 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (23/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (11/80 : ℝ) (23/160 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (29/128 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/80 : ℝ) (29/128 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r178257920_190054400 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (29/128 : ℝ) (77/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r190054400_201850880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (23/160 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (29/128 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/80 : ℝ) (29/128 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u120586240_125829120_r178257920_190054400 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (29/128 : ℝ) (77/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u120586240_125829120_r190054400_201850880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (77/320 : ℝ) (43/160 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (23/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (11/80 : ℝ) (23/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r201850880_225443840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (23/160 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u120586240_125829120_r201850880_225443840 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (43/160 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (19/64 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (43/160 : ℝ) (19/64 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (21/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/8 : ℝ) (21/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u104857600_110100480_r225443840_249036800 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (21/160 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u110100480_115343360_r225443840_249036800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (19/64 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (21/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (1/8 : ℝ) (21/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u104857600_110100480_r249036800_272629760 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (21/160 : ℝ) (11/80 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u110100480_115343360_r249036800_272629760 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (19/64 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (43/160 : ℝ) (19/64 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (23/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (11/80 : ℝ) (23/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r225443840_249036800 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (23/160 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u120586240_125829120_r225443840_249036800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (19/64 : ℝ) (13/40 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (23/160 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (11/80 : ℝ) (23/160 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u115343360_120586240_r249036800_272629760 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (23/160 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u120586240_125829120_r249036800_272629760 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (13/40 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (7/16 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (13/40 : ℝ) (7/16 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (61/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (13/40 : ℝ) (61/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (113/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (13/40 : ℝ) (113/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r272629760_296222720 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (113/320 : ℝ) (61/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r296222720_319815680 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (113/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (13/40 : ℝ) (113/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r272629760_296222720 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (113/320 : ℝ) (61/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r296222720_319815680 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (61/160 : ℝ) (7/16 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (131/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/160 : ℝ) (131/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r319815680_343408640 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (131/320 : ℝ) (7/16 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r343408640_367001600 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (131/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/160 : ℝ) (131/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r319815680_343408640 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (131/320 : ℝ) (7/16 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r343408640_367001600 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (7/16 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (79/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (7/16 : ℝ) (79/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r367001600_414187520 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (149/320 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (7/16 : ℝ) (149/320 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r367001600_390594560 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (149/320 : ℝ) (79/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r390594560_414187520 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (79/160 : ℝ) (11/20 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r414187520_461373440 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r414187520_461373440 u rho hu hr hr1
  · have hr : rho ∈ Set.Icc (11/20 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
    rcases le_or_gt rho (31/40 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (11/20 : ℝ) (31/40 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (53/80 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (11/20 : ℝ) (53/80 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (97/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (11/20 : ℝ) (97/160 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r461373440_508559360 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r461373440_508559360 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (97/160 : ℝ) (53/80 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r508559360_555745280 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r508559360_555745280 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (53/80 : ℝ) (31/40 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (23/32 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (53/80 : ℝ) (23/32 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r555745280_602931200 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r555745280_602931200 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (23/32 : ℝ) (31/40 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (11/80 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (1/8 : ℝ) (11/80 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u104857600_115343360_r602931200_650117120 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (11/80 : ℝ) (3/20 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u115343360_125829120_r602931200_650117120 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (31/40 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (71/80 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (31/40 : ℝ) (71/80 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (133/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (31/40 : ℝ) (133/160 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u104857600_125829120_r650117120_697303040 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (133/160 : ℝ) (71/80 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u104857600_125829120_r697303040_744488960 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (71/80 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (151/160 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (71/80 : ℝ) (151/160 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u104857600_125829120_r744488960_791674880 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (151/160 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u104857600_125829120_r791674880_838860800 u rho hu hr hr1
