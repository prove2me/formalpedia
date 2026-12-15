-- Prove2me | solution 2 for RH1E6S02.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:48.584002+00:00
-- url     : https://prove2.me/submissions/aad54277-5980-4b5b-bbbd-a4baafd6a2d0

import Definitions.hex_3e.hex_79.Def_ArdaRH65K_DlvpTheta
import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_6f.hex_34.Def_ArdaRH65K_RS4_Sound
import Definitions.hex_85.hex_b3.Def_ArdaRH65K_RS5_Band
import Definitions.hex_d6.hex_40.Def_ArdaRH65K_RS5_Sound
import Definitions.hex_84.hex_73.Def_ArdaRH65K_RS5_Z
import Definitions.hex_c4.hex_e4.Def_ArdaRH65K_RSTheta
import Definitions.hex_7b.hex_b2.Def_ArdaRH65K_RS_B2
import Definitions.hex_94.hex_66.Def_ArdaRH65K_RS_B3
import Definitions.hex_36.hex_65.Def_ArdaRH65K_RS_B3Sharp
import Definitions.hex_be.hex_37.Def_ArdaRH65K_RS_C0
import Definitions.hex_6f.hex_a3.Def_ArdaRH65K_RS_Entire
import Definitions.hex_a3.hex_b6.Def_ArdaRH65K_RS_Fold
import Definitions.hex_ef.hex_bd.Def_ArdaRH65K_RS_Kernel
import Definitions.hex_17.hex_42.Def_ArdaRH65K_RS_Mellin
import Definitions.hex_e7.hex_0f.Def_ArdaRH65K_RS_Strip
import Definitions.hex_27.hex_51.Def_ArdaRH65K_ThetaConverge
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_f3.hex_3d.Def_ArdaRS_Band
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_a0.hex_9c.Def_ArdaRS_Dyadic
import Definitions.hex_f5.hex_55.Def_ArdaRS_DyadicOps
import Definitions.hex_de.hex_af.Def_ArdaRS_Evaluator
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_3a.hex_c0.Thm_RH1E6S02_group_000
import Theorems.hex_89.hex_ff.Thm_RH1E6S02_group_001
import Theorems.hex_ca.hex_a5.Thm_RH1E6S02_group_002
import Theorems.hex_17.hex_12.Thm_RH1E6S02_group_003
import Theorems.hex_52.hex_a5.Thm_RH1E6S02_group_004
import Theorems.hex_bb.hex_3f.Thm_RH1E6S02_group_005
import Theorems.hex_02.hex_03.Thm_RH1E6S02_group_006
import Theorems.hex_2b.hex_f7.Thm_RH1E6S02_group_007
import Theorems.hex_ad.hex_1b.Thm_RH1E6S02_group_008
import Theorems.hex_28.hex_6f.Thm_RH1E6S02_group_009
import Theorems.hex_76.hex_c3.Thm_RH1E6S02_group_010
import Theorems.hex_ba.hex_b5.Thm_RH1E6S02_group_011
import Theorems.hex_f5.hex_62.Thm_RH1E6S02_group_012
import Theorems.hex_3b.hex_7a.Thm_RH1E6S02_group_013
import Theorems.hex_f0.hex_13.Thm_RH1E6S02_group_014
import Theorems.hex_0e.hex_dd.Thm_RH1E6S02_group_015
import Theorems.hex_61.hex_03.Thm_RH1E6S02_group_016
import Theorems.hex_07.hex_e3.Thm_RH1E6S02_group_017
import Theorems.hex_17.hex_ce.Thm_RH1E6S02_group_018
import Theorems.hex_f0.hex_a0.Thm_RH1E6S02_group_019
import Theorems.hex_d6.hex_48.Thm_RH1E6S02_group_020
import Theorems.hex_08.hex_e7.Thm_RH1E6S02_group_021
import Theorems.hex_42.hex_67.Thm_RH1E6S02_group_022
import Theorems.hex_b1.hex_02.Thm_RH1E6S02_group_023
import Theorems.hex_3a.hex_fe.Thm_RH1E6S02_group_024
import Theorems.hex_f4.hex_52.Thm_RH1E6S02_group_025
import Theorems.hex_7f.hex_22.Thm_RH1E6S02_group_026
import Theorems.hex_f8.hex_22.Thm_RH1E6S02_group_027
import Theorems.hex_d4.hex_ea.Thm_RH1E6S02_group_028
import Theorems.hex_a8.hex_df.Thm_RH1E6S02_group_029
import Theorems.hex_2c.hex_b1.Thm_RH1E6S02_group_030
import Theorems.hex_fc.hex_92.Thm_RH1E6S02_group_031
import Theorems.hex_57.hex_91.Thm_RH1E6S02_group_032
import Theorems.hex_a9.hex_70.Thm_RH1E6S02_group_033
import Theorems.hex_3f.hex_a4.Thm_RH1E6S02_group_034
import Theorems.hex_06.hex_98.Thm_RH1E6S02_group_035
import Theorems.hex_09.hex_44.Thm_RH1E6S02_group_036
import Theorems.hex_f1.hex_d4.Thm_RH1E6S02_group_037
import Theorems.hex_6f.hex_66.Thm_RH1E6S02_group_038
import Theorems.hex_d2.hex_ed.Thm_RH1E6S02_group_039
import Theorems.hex_e0.hex_54.Thm_RH1E6S02_group_040
import Theorems.hex_72.hex_e8.Thm_RH1E6S02_group_041
import Theorems.hex_19.hex_53.Thm_RH1E6S02_group_042
import Theorems.hex_92.hex_45.Thm_RH1E6S02_group_043
import Theorems.hex_43.hex_a2.Thm_RH1E6S02_group_044
import Theorems.hex_7e.hex_ed.Thm_RH1E6S02_group_045
import Theorems.hex_7e.hex_8d.Thm_RH1E6S02_group_046
import Theorems.hex_c4.hex_42.Thm_RH1E6S02_group_047
import Theorems.hex_f4.hex_e4.Thm_RH1E6S02_group_048
import Theorems.hex_e9.hex_a8.Thm_RH1E6S02_group_049
import Theorems.hex_2e.hex_14.Thm_RH1E6S02_group_050
import Theorems.hex_d0.hex_6f.Thm_RH1E6S02_group_051
import Theorems.hex_a6.hex_47.Thm_RH1E6S02_group_052
import Theorems.hex_36.hex_e7.Thm_RH1E6S02_group_053
import Theorems.hex_70.hex_2b.Thm_RH1E6S02_group_054
import Theorems.hex_5b.hex_c3.Thm_RH1E6S02_group_055
import Theorems.hex_1d.hex_9b.Thm_RH1E6S02_group_056
import Theorems.hex_a1.hex_05.Thm_RH1E6S02_group_057
import Theorems.hex_99.hex_f5.Thm_RH1E6S02_group_058
import Theorems.hex_a6.hex_71.Thm_RH1E6S02_group_059
import Theorems.hex_23.hex_ea.Thm_RH1E6S02_group_060
import Theorems.hex_3b.hex_82.Thm_RH1E6S02_group_061
import Theorems.hex_49.hex_36.Thm_RH1E6S02_group_062
import Theorems.hex_57.hex_e9.Thm_RH1E6S02_group_063
import Theorems.hex_e0.hex_b8.Thm_RH1E6S02_group_064
import Theorems.hex_87.hex_de.Thm_RH1E6S02_group_065
import Theorems.hex_1a.hex_3e.Thm_RH1E6S02_group_066
import Theorems.hex_38.hex_34.Thm_RH1E6S02_group_067
import Theorems.hex_4d.hex_c7.Thm_RH1E6S02_group_068
import Theorems.hex_96.hex_56.Thm_RH1E6S02_group_069
import Theorems.hex_33.hex_31.Thm_RH1E6S02_group_070
import Theorems.hex_d7.hex_c4.Thm_RH1E6S02_group_071
import Theorems.hex_c3.hex_1c.Thm_RH1E6S02_group_072
import Theorems.hex_ea.hex_0c.Thm_RH1E6S02_group_073
import Theorems.hex_77.hex_21.Thm_RH1E6S02_group_074
import Theorems.hex_e3.hex_e1.Thm_RH1E6S02_group_075
import Theorems.hex_2a.hex_ba.Thm_RH1E6S02_group_076
import Theorems.hex_ec.hex_31.Thm_RH1E6S02_group_077
import Theorems.hex_23.hex_dc.Thm_RH1E6S02_group_078
import Theorems.hex_0b.hex_68.Thm_RH1E6S02_group_079
import Theorems.hex_d6.hex_65.Thm_RH1E6S02_group_080
import Theorems.hex_57.hex_4b.Thm_RH1E6S02_group_081
import Theorems.hex_21.hex_37.Thm_RH1E6S02_part_082_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((13107200000 : ℝ) / 65536) ((16384000000 : ℝ) / 65536) 83428 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_000 RH1E6S02.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_002 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_003 RH1E6S02.group_004))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_005 RH1E6S02.group_006) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_007 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_008 RH1E6S02.group_009)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_010 RH1E6S02.group_011) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_012 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_013 RH1E6S02.group_014))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_015 RH1E6S02.group_016) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_017 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_018 RH1E6S02.group_019))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_020 RH1E6S02.group_021) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_022 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_023 RH1E6S02.group_024))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_025 RH1E6S02.group_026) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_027 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_028 RH1E6S02.group_029)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_030 RH1E6S02.group_031) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_032 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_033 RH1E6S02.group_034))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_035 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_036 RH1E6S02.group_037)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_038 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_039 RH1E6S02.group_040)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_041 RH1E6S02.group_042) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_043 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_044 RH1E6S02.group_045))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_046 RH1E6S02.group_047) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_048 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_049 RH1E6S02.group_050)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_051 RH1E6S02.group_052) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_053 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_054 RH1E6S02.group_055))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_056 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_057 RH1E6S02.group_058)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_059 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_060 RH1E6S02.group_061))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_062 RH1E6S02.group_063) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_064 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_065 RH1E6S02.group_066))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_067 RH1E6S02.group_068) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_069 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_070 RH1E6S02.group_071)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_072 RH1E6S02.group_073) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_074 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_075 RH1E6S02.group_076))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_077 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_078 RH1E6S02.group_079)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_080 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S02.group_081 RH1E6S02.part_082_0)))))))
