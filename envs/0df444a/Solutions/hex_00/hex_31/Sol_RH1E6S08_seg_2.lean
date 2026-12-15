-- Prove2me | solution 2 for RH1E6S08.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:48.579419+00:00
-- url     : https://prove2.me/submissions/4bf2d639-fc1c-4b58-bfda-562918914d2c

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
import Theorems.hex_10.hex_11.Thm_RH1E6S08_group_000
import Theorems.hex_13.hex_37.Thm_RH1E6S08_group_001
import Theorems.hex_cd.hex_3c.Thm_RH1E6S08_group_002
import Theorems.hex_63.hex_5c.Thm_RH1E6S08_group_003
import Theorems.hex_cd.hex_18.Thm_RH1E6S08_group_004
import Theorems.hex_5c.hex_01.Thm_RH1E6S08_group_005
import Theorems.hex_f2.hex_71.Thm_RH1E6S08_group_006
import Theorems.hex_ed.hex_2c.Thm_RH1E6S08_group_007
import Theorems.hex_2a.hex_58.Thm_RH1E6S08_group_008
import Theorems.hex_cf.hex_48.Thm_RH1E6S08_group_009
import Theorems.hex_68.hex_a1.Thm_RH1E6S08_group_010
import Theorems.hex_c6.hex_d9.Thm_RH1E6S08_group_011
import Theorems.hex_83.hex_29.Thm_RH1E6S08_group_012
import Theorems.hex_15.hex_5e.Thm_RH1E6S08_group_013
import Theorems.hex_68.hex_9e.Thm_RH1E6S08_group_014
import Theorems.hex_3e.hex_b6.Thm_RH1E6S08_group_015
import Theorems.hex_a7.hex_c5.Thm_RH1E6S08_group_016
import Theorems.hex_85.hex_c4.Thm_RH1E6S08_group_017
import Theorems.hex_e6.hex_b7.Thm_RH1E6S08_group_018
import Theorems.hex_a8.hex_cd.Thm_RH1E6S08_group_019
import Theorems.hex_9e.hex_b9.Thm_RH1E6S08_group_020
import Theorems.hex_8a.hex_ee.Thm_RH1E6S08_group_021
import Theorems.hex_9b.hex_22.Thm_RH1E6S08_group_022
import Theorems.hex_dc.hex_2c.Thm_RH1E6S08_group_023
import Theorems.hex_cd.hex_07.Thm_RH1E6S08_group_024
import Theorems.hex_a6.hex_81.Thm_RH1E6S08_group_025
import Theorems.hex_0d.hex_9c.Thm_RH1E6S08_group_026
import Theorems.hex_65.hex_d2.Thm_RH1E6S08_group_027
import Theorems.hex_75.hex_79.Thm_RH1E6S08_group_028
import Theorems.hex_16.hex_e2.Thm_RH1E6S08_group_029
import Theorems.hex_47.hex_4d.Thm_RH1E6S08_group_030
import Theorems.hex_fe.hex_65.Thm_RH1E6S08_group_031
import Theorems.hex_58.hex_09.Thm_RH1E6S08_group_032
import Theorems.hex_d1.hex_15.Thm_RH1E6S08_group_033
import Theorems.hex_42.hex_51.Thm_RH1E6S08_group_034
import Theorems.hex_92.hex_d9.Thm_RH1E6S08_group_035
import Theorems.hex_33.hex_8a.Thm_RH1E6S08_group_036
import Theorems.hex_0b.hex_c1.Thm_RH1E6S08_group_037
import Theorems.hex_13.hex_ce.Thm_RH1E6S08_group_038
import Theorems.hex_79.hex_7e.Thm_RH1E6S08_group_039
import Theorems.hex_7e.hex_65.Thm_RH1E6S08_group_040
import Theorems.hex_78.hex_b5.Thm_RH1E6S08_group_041
import Theorems.hex_e8.hex_8c.Thm_RH1E6S08_group_042
import Theorems.hex_8e.hex_71.Thm_RH1E6S08_group_043
import Theorems.hex_42.hex_e9.Thm_RH1E6S08_group_044
import Theorems.hex_00.hex_5d.Thm_RH1E6S08_group_045
import Theorems.hex_7a.hex_12.Thm_RH1E6S08_group_046
import Theorems.hex_56.hex_77.Thm_RH1E6S08_group_047
import Theorems.hex_4d.hex_a8.Thm_RH1E6S08_group_048
import Theorems.hex_7a.hex_76.Thm_RH1E6S08_group_049
import Theorems.hex_38.hex_08.Thm_RH1E6S08_group_050
import Theorems.hex_64.hex_02.Thm_RH1E6S08_group_051
import Theorems.hex_4c.hex_03.Thm_RH1E6S08_group_052
import Theorems.hex_16.hex_4b.Thm_RH1E6S08_group_053
import Theorems.hex_bc.hex_b5.Thm_RH1E6S08_group_054
import Theorems.hex_26.hex_3d.Thm_RH1E6S08_group_055
import Theorems.hex_a9.hex_81.Thm_RH1E6S08_group_056
import Theorems.hex_8e.hex_2d.Thm_RH1E6S08_group_057
import Theorems.hex_a3.hex_8f.Thm_RH1E6S08_group_058
import Theorems.hex_4b.hex_09.Thm_RH1E6S08_group_059
import Theorems.hex_8d.hex_19.Thm_RH1E6S08_group_060
import Theorems.hex_d7.hex_d5.Thm_RH1E6S08_group_061
import Theorems.hex_89.hex_3d.Thm_RH1E6S08_group_062
import Theorems.hex_4b.hex_9e.Thm_RH1E6S08_group_063
import Theorems.hex_85.hex_27.Thm_RH1E6S08_group_064
import Theorems.hex_44.hex_e5.Thm_RH1E6S08_group_065
import Theorems.hex_ad.hex_97.Thm_RH1E6S08_group_066
import Theorems.hex_1d.hex_3d.Thm_RH1E6S08_group_067
import Theorems.hex_04.hex_f6.Thm_RH1E6S08_group_068
import Theorems.hex_86.hex_25.Thm_RH1E6S08_group_069
import Theorems.hex_cf.hex_9c.Thm_RH1E6S08_group_070
import Theorems.hex_45.hex_b9.Thm_RH1E6S08_group_071
import Theorems.hex_b3.hex_a2.Thm_RH1E6S08_group_072
import Theorems.hex_f8.hex_ce.Thm_RH1E6S08_group_073
import Theorems.hex_d5.hex_7e.Thm_RH1E6S08_group_074
import Theorems.hex_ce.hex_76.Thm_RH1E6S08_group_075
import Theorems.hex_ef.hex_d2.Thm_RH1E6S08_group_076
import Theorems.hex_ac.hex_85.Thm_RH1E6S08_group_077
import Theorems.hex_5b.hex_00.Thm_RH1E6S08_group_078
import Theorems.hex_09.hex_9c.Thm_RH1E6S08_group_079
import Theorems.hex_df.hex_b0.Thm_RH1E6S08_group_080
import Theorems.hex_65.hex_cf.Thm_RH1E6S08_group_081
import Theorems.hex_23.hex_d3.Thm_RH1E6S08_group_082
import Theorems.hex_40.hex_69.Thm_RH1E6S08_group_083
import Theorems.hex_e1.hex_79.Thm_RH1E6S08_group_084
import Theorems.hex_74.hex_6f.Thm_RH1E6S08_group_085
import Theorems.hex_a8.hex_30.Thm_RH1E6S08_group_086
import Theorems.hex_61.hex_6e.Thm_RH1E6S08_group_087
import Theorems.hex_ac.hex_92.Thm_RH1E6S08_group_088

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((32768000000 : ℝ) / 65536) ((36044800000 : ℝ) / 65536) 90183 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_000 RH1E6S08.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_002 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_003 RH1E6S08.group_004))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_005 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_006 RH1E6S08.group_007)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_008 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_009 RH1E6S08.group_010)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_011 RH1E6S08.group_012) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_013 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_014 RH1E6S08.group_015))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_016 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_017 RH1E6S08.group_018)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_019 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_020 RH1E6S08.group_021))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_022 RH1E6S08.group_023) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_024 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_025 RH1E6S08.group_026))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_027 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_028 RH1E6S08.group_029)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_030 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_031 RH1E6S08.group_032)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_033 RH1E6S08.group_034) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_035 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_036 RH1E6S08.group_037))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_038 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_039 RH1E6S08.group_040)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_041 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_042 RH1E6S08.group_043)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_044 RH1E6S08.group_045) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_046 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_047 RH1E6S08.group_048))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_049 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_050 RH1E6S08.group_051)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_052 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_053 RH1E6S08.group_054)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_055 RH1E6S08.group_056) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_057 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_058 RH1E6S08.group_059))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_060 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_061 RH1E6S08.group_062)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_063 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_064 RH1E6S08.group_065))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_066 RH1E6S08.group_067) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_068 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_069 RH1E6S08.group_070))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_071 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_072 RH1E6S08.group_073)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_074 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_075 RH1E6S08.group_076)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_077 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_078 RH1E6S08.group_079)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_080 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_081 RH1E6S08.group_082))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_083 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_084 RH1E6S08.group_085)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_086 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S08.group_087 RH1E6S08.group_088)))))))
