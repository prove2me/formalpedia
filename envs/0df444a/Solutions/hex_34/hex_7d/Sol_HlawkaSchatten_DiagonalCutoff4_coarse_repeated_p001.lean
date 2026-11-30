-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:28:19.902575+00:00
-- url     : https://prove2.me/submissions/34edda31-c467-44cb-b2e2-1a8295021816

import Theorems.hex_50.hex_22.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b000
import Theorems.hex_ee.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b001
import Theorems.hex_b4.hex_ed.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b002
import Theorems.hex_34.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b003
import Theorems.hex_00.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b004
import Theorems.hex_22.hex_4e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b005
import Theorems.hex_c1.hex_ae.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b006
import Theorems.hex_53.hex_ae.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b007
import Theorems.hex_d8.hex_e2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b008
import Theorems.hex_98.hex_30.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b009
import Theorems.hex_c5.hex_7a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b010
import Theorems.hex_76.hex_2f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b011
import Theorems.hex_84.hex_6f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b012
import Theorems.hex_30.hex_4a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b013
import Theorems.hex_b1.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b014
import Theorems.hex_ba.hex_0c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b015
import Theorems.hex_d4.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b016
import Theorems.hex_76.hex_5b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b017
import Theorems.hex_6e.hex_95.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b018
import Theorems.hex_5d.hex_92.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b019
import Theorems.hex_e1.hex_2f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b020
import Theorems.hex_d9.hex_e1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b021
import Theorems.hex_22.hex_bf.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b022
import Theorems.hex_e1.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b023
import Theorems.hex_ba.hex_78.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b024
import Theorems.hex_4a.hex_52.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b025
import Theorems.hex_7d.hex_c5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b026
import Theorems.hex_a8.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b027
import Theorems.hex_67.hex_c3.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b028
import Theorems.hex_68.hex_5c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b029
import Theorems.hex_99.hex_5e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b030
import Theorems.hex_53.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b031
import Theorems.hex_13.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b032
import Theorems.hex_6f.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b033
import Theorems.hex_0d.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b034
import Theorems.hex_82.hex_26.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b035
import Theorems.hex_81.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b036
import Theorems.hex_b1.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b037
import Theorems.hex_fc.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b038
import Theorems.hex_ad.hex_65.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b039
import Theorems.hex_90.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b040
import Theorems.hex_36.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b041
import Theorems.hex_02.hex_82.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b042
import Theorems.hex_5d.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b043
import Theorems.hex_13.hex_dd.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b044
import Theorems.hex_85.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b045
import Theorems.hex_62.hex_97.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b046
import Theorems.hex_0d.hex_ad.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b047
import Theorems.hex_75.hex_ac.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b048
import Theorems.hex_64.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b049
import Theorems.hex_1f.hex_0c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b050
import Theorems.hex_2a.hex_45.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b051
import Theorems.hex_75.hex_1a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b052
import Theorems.hex_7d.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b053
import Theorems.hex_89.hex_45.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b054
import Theorems.hex_06.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b055
import Theorems.hex_cc.hex_d6.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b056
import Theorems.hex_a4.hex_ea.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b057
import Theorems.hex_a3.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b058
import Theorems.hex_15.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b059
import Theorems.hex_12.hex_1d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b060
import Theorems.hex_19.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b061
import Theorems.hex_e6.hex_14.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b062
import Theorems.hex_e7.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b063
import Theorems.hex_61.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b064
import Theorems.hex_0b.hex_66.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b065
import Theorems.hex_a2.hex_35.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b066
import Theorems.hex_4b.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b067
import Theorems.hex_48.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b068
import Theorems.hex_4c.hex_be.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b069
import Theorems.hex_d4.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b070
import Theorems.hex_a8.hex_08.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b071
import Theorems.hex_d3.hex_66.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b072
import Theorems.hex_a7.hex_12.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b073
import Theorems.hex_c7.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b074
import Theorems.hex_04.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b075
import Theorems.hex_57.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b076
import Theorems.hex_e7.hex_8a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b077
import Theorems.hex_13.hex_7b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b078
import Theorems.hex_ad.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b079
import Theorems.hex_88.hex_49.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b080
import Theorems.hex_cd.hex_c3.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b081
import Theorems.hex_f4.hex_89.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b082
import Theorems.hex_6d.hex_58.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b083
import Theorems.hex_29.hex_df.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b084
import Theorems.hex_60.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b085
import Theorems.hex_60.hex_8c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b086
import Theorems.hex_51.hex_ea.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b087
import Theorems.hex_a4.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b088
import Theorems.hex_a5.hex_69.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b089
import Theorems.hex_3d.hex_4f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b090
import Theorems.hex_5e.hex_21.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b091
import Theorems.hex_46.hex_cf.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b092
import Theorems.hex_7c.hex_a6.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b093
import Theorems.hex_22.hex_86.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b094
import Theorems.hex_26.hex_44.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b095
import Theorems.hex_ac.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b096
import Theorems.hex_ab.hex_e1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b097
import Theorems.hex_91.hex_ec.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b098
import Theorems.hex_e5.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b099
import Theorems.hex_4f.hex_f5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b100
import Theorems.hex_32.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b101
import Theorems.hex_ce.hex_8a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b102
import Theorems.hex_b1.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b103
import Theorems.hex_11.hex_2e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b104
import Theorems.hex_4c.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b105
import Theorems.hex_9a.hex_14.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b106
import Theorems.hex_b7.hex_de.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b107
import Theorems.hex_62.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b108
import Theorems.hex_35.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b109
import Theorems.hex_46.hex_ce.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b110
import Theorems.hex_b9.hex_30.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b111
import Theorems.hex_7b.hex_9d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b112
import Theorems.hex_c1.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b113
import Theorems.hex_35.hex_04.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b114
import Theorems.hex_e6.hex_4f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b115
import Theorems.hex_a0.hex_81.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b116
import Theorems.hex_31.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b117
import Theorems.hex_de.hex_bf.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b118
import Theorems.hex_50.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b119
import Theorems.hex_cf.hex_86.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b120
import Theorems.hex_f2.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b121
import Theorems.hex_01.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b122
import Theorems.hex_b0.hex_7b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b123
import Theorems.hex_a6.hex_df.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b124
import Theorems.hex_42.hex_c7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b125
import Theorems.hex_01.hex_8f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b126
import Theorems.hex_12.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b127
import Theorems.hex_d9.hex_81.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b128
import Theorems.hex_71.hex_21.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b129
import Theorems.hex_d7.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b130
import Theorems.hex_33.hex_ec.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b131
import Theorems.hex_5a.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b132
import Theorems.hex_7b.hex_44.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_repeated_p001 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) :
    ∀ X orders signs, OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X orders signs → Function.Injective (fun j => orders j 0) := by
  have hex : ∀ c : Fin 323, ∀ X, OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c) → False := by
    intro c X hX
    by_cases hb0 : c.val < 3
    · exact coarse_repeated_p001_b000 p hpa hpb c (by omega) hb0 X hX
    by_cases hb1 : c.val < 6
    · exact coarse_repeated_p001_b001 p hpa hpb c (by omega) hb1 X hX
    by_cases hb2 : c.val < 9
    · exact coarse_repeated_p001_b002 p hpa hpb c (by omega) hb2 X hX
    by_cases hb3 : c.val < 12
    · exact coarse_repeated_p001_b003 p hpa hpb c (by omega) hb3 X hX
    by_cases hb4 : c.val < 15
    · exact coarse_repeated_p001_b004 p hpa hpb c (by omega) hb4 X hX
    by_cases hb5 : c.val < 18
    · exact coarse_repeated_p001_b005 p hpa hpb c (by omega) hb5 X hX
    by_cases hb6 : c.val < 21
    · exact coarse_repeated_p001_b006 p hpa hpb c (by omega) hb6 X hX
    by_cases hb7 : c.val < 24
    · exact coarse_repeated_p001_b007 p hpa hpb c (by omega) hb7 X hX
    by_cases hb8 : c.val < 27
    · exact coarse_repeated_p001_b008 p hpa hpb c (by omega) hb8 X hX
    by_cases hb9 : c.val < 30
    · exact coarse_repeated_p001_b009 p hpa hpb c (by omega) hb9 X hX
    by_cases hb10 : c.val < 33
    · exact coarse_repeated_p001_b010 p hpa hpb c (by omega) hb10 X hX
    by_cases hb11 : c.val < 36
    · exact coarse_repeated_p001_b011 p hpa hpb c (by omega) hb11 X hX
    by_cases hb12 : c.val < 39
    · exact coarse_repeated_p001_b012 p hpa hpb c (by omega) hb12 X hX
    by_cases hb13 : c.val < 42
    · exact coarse_repeated_p001_b013 p hpa hpb c (by omega) hb13 X hX
    by_cases hb14 : c.val < 45
    · exact coarse_repeated_p001_b014 p hpa hpb c (by omega) hb14 X hX
    by_cases hb15 : c.val < 48
    · exact coarse_repeated_p001_b015 p hpa hpb c (by omega) hb15 X hX
    by_cases hb16 : c.val < 51
    · exact coarse_repeated_p001_b016 p hpa hpb c (by omega) hb16 X hX
    by_cases hb17 : c.val < 54
    · exact coarse_repeated_p001_b017 p hpa hpb c (by omega) hb17 X hX
    by_cases hb18 : c.val < 57
    · exact coarse_repeated_p001_b018 p hpa hpb c (by omega) hb18 X hX
    by_cases hb19 : c.val < 60
    · exact coarse_repeated_p001_b019 p hpa hpb c (by omega) hb19 X hX
    by_cases hb20 : c.val < 63
    · exact coarse_repeated_p001_b020 p hpa hpb c (by omega) hb20 X hX
    by_cases hb21 : c.val < 66
    · exact coarse_repeated_p001_b021 p hpa hpb c (by omega) hb21 X hX
    by_cases hb22 : c.val < 68
    · exact coarse_repeated_p001_b022 p hpa hpb c (by omega) hb22 X hX
    by_cases hb23 : c.val < 70
    · exact coarse_repeated_p001_b023 p hpa hpb c (by omega) hb23 X hX
    by_cases hb24 : c.val < 73
    · exact coarse_repeated_p001_b024 p hpa hpb c (by omega) hb24 X hX
    by_cases hb25 : c.val < 75
    · exact coarse_repeated_p001_b025 p hpa hpb c (by omega) hb25 X hX
    by_cases hb26 : c.val < 78
    · exact coarse_repeated_p001_b026 p hpa hpb c (by omega) hb26 X hX
    by_cases hb27 : c.val < 81
    · exact coarse_repeated_p001_b027 p hpa hpb c (by omega) hb27 X hX
    by_cases hb28 : c.val < 84
    · exact coarse_repeated_p001_b028 p hpa hpb c (by omega) hb28 X hX
    by_cases hb29 : c.val < 87
    · exact coarse_repeated_p001_b029 p hpa hpb c (by omega) hb29 X hX
    by_cases hb30 : c.val < 90
    · exact coarse_repeated_p001_b030 p hpa hpb c (by omega) hb30 X hX
    by_cases hb31 : c.val < 93
    · exact coarse_repeated_p001_b031 p hpa hpb c (by omega) hb31 X hX
    by_cases hb32 : c.val < 96
    · exact coarse_repeated_p001_b032 p hpa hpb c (by omega) hb32 X hX
    by_cases hb33 : c.val < 99
    · exact coarse_repeated_p001_b033 p hpa hpb c (by omega) hb33 X hX
    by_cases hb34 : c.val < 102
    · exact coarse_repeated_p001_b034 p hpa hpb c (by omega) hb34 X hX
    by_cases hb35 : c.val < 104
    · exact coarse_repeated_p001_b035 p hpa hpb c (by omega) hb35 X hX
    by_cases hb36 : c.val < 106
    · exact coarse_repeated_p001_b036 p hpa hpb c (by omega) hb36 X hX
    by_cases hb37 : c.val < 109
    · exact coarse_repeated_p001_b037 p hpa hpb c (by omega) hb37 X hX
    by_cases hb38 : c.val < 112
    · exact coarse_repeated_p001_b038 p hpa hpb c (by omega) hb38 X hX
    by_cases hb39 : c.val < 115
    · exact coarse_repeated_p001_b039 p hpa hpb c (by omega) hb39 X hX
    by_cases hb40 : c.val < 118
    · exact coarse_repeated_p001_b040 p hpa hpb c (by omega) hb40 X hX
    by_cases hb41 : c.val < 121
    · exact coarse_repeated_p001_b041 p hpa hpb c (by omega) hb41 X hX
    by_cases hb42 : c.val < 124
    · exact coarse_repeated_p001_b042 p hpa hpb c (by omega) hb42 X hX
    by_cases hb43 : c.val < 127
    · exact coarse_repeated_p001_b043 p hpa hpb c (by omega) hb43 X hX
    by_cases hb44 : c.val < 130
    · exact coarse_repeated_p001_b044 p hpa hpb c (by omega) hb44 X hX
    by_cases hb45 : c.val < 133
    · exact coarse_repeated_p001_b045 p hpa hpb c (by omega) hb45 X hX
    by_cases hb46 : c.val < 136
    · exact coarse_repeated_p001_b046 p hpa hpb c (by omega) hb46 X hX
    by_cases hb47 : c.val < 139
    · exact coarse_repeated_p001_b047 p hpa hpb c (by omega) hb47 X hX
    by_cases hb48 : c.val < 142
    · exact coarse_repeated_p001_b048 p hpa hpb c (by omega) hb48 X hX
    by_cases hb49 : c.val < 145
    · exact coarse_repeated_p001_b049 p hpa hpb c (by omega) hb49 X hX
    by_cases hb50 : c.val < 148
    · exact coarse_repeated_p001_b050 p hpa hpb c (by omega) hb50 X hX
    by_cases hb51 : c.val < 151
    · exact coarse_repeated_p001_b051 p hpa hpb c (by omega) hb51 X hX
    by_cases hb52 : c.val < 154
    · exact coarse_repeated_p001_b052 p hpa hpb c (by omega) hb52 X hX
    by_cases hb53 : c.val < 157
    · exact coarse_repeated_p001_b053 p hpa hpb c (by omega) hb53 X hX
    by_cases hb54 : c.val < 160
    · exact coarse_repeated_p001_b054 p hpa hpb c (by omega) hb54 X hX
    by_cases hb55 : c.val < 162
    · exact coarse_repeated_p001_b055 p hpa hpb c (by omega) hb55 X hX
    by_cases hb56 : c.val < 164
    · exact coarse_repeated_p001_b056 p hpa hpb c (by omega) hb56 X hX
    by_cases hb57 : c.val < 167
    · exact coarse_repeated_p001_b057 p hpa hpb c (by omega) hb57 X hX
    by_cases hb58 : c.val < 169
    · exact coarse_repeated_p001_b058 p hpa hpb c (by omega) hb58 X hX
    by_cases hb59 : c.val < 170
    · exact coarse_repeated_p001_b059 p hpa hpb c (by omega) hb59 X hX
    by_cases hb60 : c.val < 172
    · exact coarse_repeated_p001_b060 p hpa hpb c (by omega) hb60 X hX
    by_cases hb61 : c.val < 175
    · exact coarse_repeated_p001_b061 p hpa hpb c (by omega) hb61 X hX
    by_cases hb62 : c.val < 178
    · exact coarse_repeated_p001_b062 p hpa hpb c (by omega) hb62 X hX
    by_cases hb63 : c.val < 181
    · exact coarse_repeated_p001_b063 p hpa hpb c (by omega) hb63 X hX
    by_cases hb64 : c.val < 182
    · exact coarse_repeated_p001_b064 p hpa hpb c (by omega) hb64 X hX
    by_cases hb65 : c.val < 183
    · exact coarse_repeated_p001_b065 p hpa hpb c (by omega) hb65 X hX
    by_cases hb66 : c.val < 184
    · exact coarse_repeated_p001_b066 p hpa hpb c (by omega) hb66 X hX
    by_cases hb67 : c.val < 186
    · exact coarse_repeated_p001_b067 p hpa hpb c (by omega) hb67 X hX
    by_cases hb68 : c.val < 189
    · exact coarse_repeated_p001_b068 p hpa hpb c (by omega) hb68 X hX
    by_cases hb69 : c.val < 192
    · exact coarse_repeated_p001_b069 p hpa hpb c (by omega) hb69 X hX
    by_cases hb70 : c.val < 195
    · exact coarse_repeated_p001_b070 p hpa hpb c (by omega) hb70 X hX
    by_cases hb71 : c.val < 198
    · exact coarse_repeated_p001_b071 p hpa hpb c (by omega) hb71 X hX
    by_cases hb72 : c.val < 201
    · exact coarse_repeated_p001_b072 p hpa hpb c (by omega) hb72 X hX
    by_cases hb73 : c.val < 204
    · exact coarse_repeated_p001_b073 p hpa hpb c (by omega) hb73 X hX
    by_cases hb74 : c.val < 207
    · exact coarse_repeated_p001_b074 p hpa hpb c (by omega) hb74 X hX
    by_cases hb75 : c.val < 210
    · exact coarse_repeated_p001_b075 p hpa hpb c (by omega) hb75 X hX
    by_cases hb76 : c.val < 213
    · exact coarse_repeated_p001_b076 p hpa hpb c (by omega) hb76 X hX
    by_cases hb77 : c.val < 215
    · exact coarse_repeated_p001_b077 p hpa hpb c (by omega) hb77 X hX
    by_cases hb78 : c.val < 218
    · exact coarse_repeated_p001_b078 p hpa hpb c (by omega) hb78 X hX
    by_cases hb79 : c.val < 220
    · exact coarse_repeated_p001_b079 p hpa hpb c (by omega) hb79 X hX
    by_cases hb80 : c.val < 223
    · exact coarse_repeated_p001_b080 p hpa hpb c (by omega) hb80 X hX
    by_cases hb81 : c.val < 225
    · exact coarse_repeated_p001_b081 p hpa hpb c (by omega) hb81 X hX
    by_cases hb82 : c.val < 227
    · exact coarse_repeated_p001_b082 p hpa hpb c (by omega) hb82 X hX
    by_cases hb83 : c.val < 230
    · exact coarse_repeated_p001_b083 p hpa hpb c (by omega) hb83 X hX
    by_cases hb84 : c.val < 232
    · exact coarse_repeated_p001_b084 p hpa hpb c (by omega) hb84 X hX
    by_cases hb85 : c.val < 233
    · exact coarse_repeated_p001_b085 p hpa hpb c (by omega) hb85 X hX
    by_cases hb86 : c.val < 234
    · exact coarse_repeated_p001_b086 p hpa hpb c (by omega) hb86 X hX
    by_cases hb87 : c.val < 236
    · exact coarse_repeated_p001_b087 p hpa hpb c (by omega) hb87 X hX
    by_cases hb88 : c.val < 239
    · exact coarse_repeated_p001_b088 p hpa hpb c (by omega) hb88 X hX
    by_cases hb89 : c.val < 242
    · exact coarse_repeated_p001_b089 p hpa hpb c (by omega) hb89 X hX
    by_cases hb90 : c.val < 244
    · exact coarse_repeated_p001_b090 p hpa hpb c (by omega) hb90 X hX
    by_cases hb91 : c.val < 245
    · exact coarse_repeated_p001_b091 p hpa hpb c (by omega) hb91 X hX
    by_cases hb92 : c.val < 246
    · exact coarse_repeated_p001_b092 p hpa hpb c (by omega) hb92 X hX
    by_cases hb93 : c.val < 247
    · exact coarse_repeated_p001_b093 p hpa hpb c (by omega) hb93 X hX
    by_cases hb94 : c.val < 248
    · exact coarse_repeated_p001_b094 p hpa hpb c (by omega) hb94 X hX
    by_cases hb95 : c.val < 249
    · exact coarse_repeated_p001_b095 p hpa hpb c (by omega) hb95 X hX
    by_cases hb96 : c.val < 251
    · exact coarse_repeated_p001_b096 p hpa hpb c (by omega) hb96 X hX
    by_cases hb97 : c.val < 254
    · exact coarse_repeated_p001_b097 p hpa hpb c (by omega) hb97 X hX
    by_cases hb98 : c.val < 257
    · exact coarse_repeated_p001_b098 p hpa hpb c (by omega) hb98 X hX
    by_cases hb99 : c.val < 260
    · exact coarse_repeated_p001_b099 p hpa hpb c (by omega) hb99 X hX
    by_cases hb100 : c.val < 263
    · exact coarse_repeated_p001_b100 p hpa hpb c (by omega) hb100 X hX
    by_cases hb101 : c.val < 266
    · exact coarse_repeated_p001_b101 p hpa hpb c (by omega) hb101 X hX
    by_cases hb102 : c.val < 269
    · exact coarse_repeated_p001_b102 p hpa hpb c (by omega) hb102 X hX
    by_cases hb103 : c.val < 271
    · exact coarse_repeated_p001_b103 p hpa hpb c (by omega) hb103 X hX
    by_cases hb104 : c.val < 272
    · exact coarse_repeated_p001_b104 p hpa hpb c (by omega) hb104 X hX
    by_cases hb105 : c.val < 273
    · exact coarse_repeated_p001_b105 p hpa hpb c (by omega) hb105 X hX
    by_cases hb106 : c.val < 274
    · exact coarse_repeated_p001_b106 p hpa hpb c (by omega) hb106 X hX
    by_cases hb107 : c.val < 276
    · exact coarse_repeated_p001_b107 p hpa hpb c (by omega) hb107 X hX
    by_cases hb108 : c.val < 279
    · exact coarse_repeated_p001_b108 p hpa hpb c (by omega) hb108 X hX
    by_cases hb109 : c.val < 281
    · exact coarse_repeated_p001_b109 p hpa hpb c (by omega) hb109 X hX
    by_cases hb110 : c.val < 282
    · exact coarse_repeated_p001_b110 p hpa hpb c (by omega) hb110 X hX
    by_cases hb111 : c.val < 283
    · exact coarse_repeated_p001_b111 p hpa hpb c (by omega) hb111 X hX
    by_cases hb112 : c.val < 284
    · exact coarse_repeated_p001_b112 p hpa hpb c (by omega) hb112 X hX
    by_cases hb113 : c.val < 286
    · exact coarse_repeated_p001_b113 p hpa hpb c (by omega) hb113 X hX
    by_cases hb114 : c.val < 289
    · exact coarse_repeated_p001_b114 p hpa hpb c (by omega) hb114 X hX
    by_cases hb115 : c.val < 292
    · exact coarse_repeated_p001_b115 p hpa hpb c (by omega) hb115 X hX
    by_cases hb116 : c.val < 295
    · exact coarse_repeated_p001_b116 p hpa hpb c (by omega) hb116 X hX
    by_cases hb117 : c.val < 298
    · exact coarse_repeated_p001_b117 p hpa hpb c (by omega) hb117 X hX
    by_cases hb118 : c.val < 301
    · exact coarse_repeated_p001_b118 p hpa hpb c (by omega) hb118 X hX
    by_cases hb119 : c.val < 303
    · exact coarse_repeated_p001_b119 p hpa hpb c (by omega) hb119 X hX
    by_cases hb120 : c.val < 305
    · exact coarse_repeated_p001_b120 p hpa hpb c (by omega) hb120 X hX
    by_cases hb121 : c.val < 307
    · exact coarse_repeated_p001_b121 p hpa hpb c (by omega) hb121 X hX
    by_cases hb122 : c.val < 308
    · exact coarse_repeated_p001_b122 p hpa hpb c (by omega) hb122 X hX
    by_cases hb123 : c.val < 309
    · exact coarse_repeated_p001_b123 p hpa hpb c (by omega) hb123 X hX
    by_cases hb124 : c.val < 310
    · exact coarse_repeated_p001_b124 p hpa hpb c (by omega) hb124 X hX
    by_cases hb125 : c.val < 312
    · exact coarse_repeated_p001_b125 p hpa hpb c (by omega) hb125 X hX
    by_cases hb126 : c.val < 315
    · exact coarse_repeated_p001_b126 p hpa hpb c (by omega) hb126 X hX
    by_cases hb127 : c.val < 317
    · exact coarse_repeated_p001_b127 p hpa hpb c (by omega) hb127 X hX
    by_cases hb128 : c.val < 318
    · exact coarse_repeated_p001_b128 p hpa hpb c (by omega) hb128 X hX
    by_cases hb129 : c.val < 319
    · exact coarse_repeated_p001_b129 p hpa hpb c (by omega) hb129 X hX
    by_cases hb130 : c.val < 320
    · exact coarse_repeated_p001_b130 p hpa hpb c (by omega) hb130 X hX
    by_cases hb131 : c.val < 321
    · exact coarse_repeated_p001_b131 p hpa hpb c (by omega) hb131 X hX
    exact coarse_repeated_p001_b132 p hpa hpb c (by omega) (by omega) X hX
  exact ordered_main_injective_of_cases p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) hex

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) :
    ∀ X orders signs, OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X orders signs → Function.Injective (fun j => orders j 0) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001 p hpa hpb

#print axioms solution
