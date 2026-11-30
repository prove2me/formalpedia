-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p010
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:57:53.325315+00:00
-- url     : https://prove2.me/submissions/a7032ab8-d79d-424a-8a47-d2fa3190b019

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_52.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_chart_weaken_parameters
import Theorems.hex_66.hex_d8.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b000
import Theorems.hex_99.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b001
import Theorems.hex_62.hex_ab.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b002
import Theorems.hex_3d.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b003
import Theorems.hex_46.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b004
import Theorems.hex_fd.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b005
import Theorems.hex_ea.hex_0b.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b006
import Theorems.hex_d9.hex_ed.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b007
import Theorems.hex_a7.hex_83.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b008
import Theorems.hex_7b.hex_02.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b009
import Theorems.hex_2a.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b010
import Theorems.hex_9d.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b011
import Theorems.hex_93.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b012
import Theorems.hex_0e.hex_5c.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b013
import Theorems.hex_b7.hex_62.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b014
import Theorems.hex_02.hex_4a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b015
import Theorems.hex_5f.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b016
import Theorems.hex_a2.hex_9b.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b017
import Theorems.hex_7e.hex_0e.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b018
import Theorems.hex_96.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b019
import Theorems.hex_01.hex_88.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b020
import Theorems.hex_9a.hex_90.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b021
import Theorems.hex_55.hex_69.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b022
import Theorems.hex_bf.hex_78.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b023
import Theorems.hex_9e.hex_e9.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b024
import Theorems.hex_c1.hex_8a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b025
import Theorems.hex_f6.hex_5b.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b026
import Theorems.hex_ac.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b027
import Theorems.hex_64.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b028
import Theorems.hex_af.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b029
import Theorems.hex_0c.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b030
import Theorems.hex_fa.hex_a2.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b031
import Theorems.hex_ef.hex_46.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b032
import Theorems.hex_e5.hex_20.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b033
import Theorems.hex_43.hex_81.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b034
import Theorems.hex_a3.hex_20.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b035
import Theorems.hex_91.hex_f2.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b036
import Theorems.hex_4f.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b037
import Theorems.hex_cb.hex_12.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b038
import Theorems.hex_e1.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b039
import Theorems.hex_4c.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b040
import Theorems.hex_af.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b041
import Theorems.hex_36.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b042
import Theorems.hex_19.hex_17.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b043
import Theorems.hex_2d.hex_ec.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b044
import Theorems.hex_61.hex_de.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b045
import Theorems.hex_a9.hex_6e.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b046
import Theorems.hex_56.hex_22.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b047
import Theorems.hex_1f.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b048
import Theorems.hex_79.hex_57.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b049
import Theorems.hex_68.hex_7d.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b050
import Theorems.hex_8b.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b051
import Theorems.hex_cb.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b052
import Theorems.hex_7e.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b053
import Theorems.hex_8e.hex_8d.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b054
import Theorems.hex_89.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b055
import Theorems.hex_96.hex_7a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b056
import Theorems.hex_a9.hex_7e.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b057
import Theorems.hex_0e.hex_b8.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b058
import Theorems.hex_7d.hex_91.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b059
import Theorems.hex_48.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b060
import Theorems.hex_a3.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b061
import Theorems.hex_04.hex_06.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b062
import Theorems.hex_fe.hex_6b.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b063
import Theorems.hex_2e.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b064
import Theorems.hex_ad.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b065
import Theorems.hex_42.hex_c5.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b066
import Theorems.hex_d3.hex_07.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b067
import Theorems.hex_ba.hex_7a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b068
import Theorems.hex_26.hex_9c.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b069
import Theorems.hex_7d.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b070
import Theorems.hex_37.hex_af.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b071
import Theorems.hex_92.hex_8f.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b072
import Theorems.hex_12.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b073
import Theorems.hex_f7.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b074
import Theorems.hex_25.hex_52.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b075
import Theorems.hex_34.hex_93.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b076
import Theorems.hex_e1.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b077
import Theorems.hex_6d.hex_3a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b078
import Theorems.hex_88.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b079
import Theorems.hex_24.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b080
import Theorems.hex_6b.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b081
import Theorems.hex_e3.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b082
import Theorems.hex_31.hex_f6.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b083
import Theorems.hex_65.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b084
import Theorems.hex_52.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b085
import Theorems.hex_b0.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b086
import Theorems.hex_bc.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b087
import Theorems.hex_ce.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b088
import Theorems.hex_74.hex_3d.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b089
import Theorems.hex_f1.hex_ba.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b090
import Theorems.hex_37.hex_92.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b091
import Theorems.hex_cd.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b092
import Theorems.hex_60.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b093
import Theorems.hex_78.hex_30.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b094
import Theorems.hex_e6.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b095
import Theorems.hex_95.hex_ad.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b096
import Theorems.hex_43.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b097
import Theorems.hex_9d.hex_ec.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b098
import Theorems.hex_18.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b099
import Theorems.hex_8e.hex_44.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b100
import Theorems.hex_47.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b101
import Theorems.hex_be.hex_d7.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b102
import Theorems.hex_24.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b103
import Theorems.hex_c8.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b104
import Theorems.hex_39.hex_81.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b105
import Theorems.hex_00.hex_74.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b106
import Theorems.hex_fc.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b107
import Theorems.hex_7b.hex_44.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_repeated_p010 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (43/8 : ℝ)) :
    ∀ X orders signs, OrderedChart p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) X orders signs → Function.Injective (fun j => orders j 0) := by
  have hex : ∀ c : Fin 323, ∀ X, OrderedChart p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c) → False := by
    intro c X hX
    by_cases hb0 : c.val < 3
    · exact supportfree_repeated_b000 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb1 : c.val < 6
    · exact supportfree_repeated_b001 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb2 : c.val < 9
    · exact supportfree_repeated_b002 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb3 : c.val < 12
    · exact supportfree_repeated_b003 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb4 : c.val < 15
    · exact supportfree_repeated_b004 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb5 : c.val < 18
    · exact supportfree_repeated_b005 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb6 : c.val < 21
    · exact supportfree_repeated_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb7 : c.val < 24
    · exact supportfree_repeated_b007 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb8 : c.val < 27
    · exact supportfree_repeated_b008 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb9 : c.val < 30
    · exact supportfree_repeated_b009 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb10 : c.val < 33
    · exact supportfree_repeated_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb11 : c.val < 36
    · exact supportfree_repeated_b011 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb12 : c.val < 39
    · exact supportfree_repeated_b012 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb13 : c.val < 42
    · exact supportfree_repeated_b013 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb14 : c.val < 45
    · exact supportfree_repeated_b014 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb15 : c.val < 48
    · exact supportfree_repeated_b015 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb16 : c.val < 51
    · exact supportfree_repeated_b016 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb17 : c.val < 54
    · exact supportfree_repeated_b017 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb18 : c.val < 57
    · exact supportfree_repeated_b018 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb19 : c.val < 60
    · exact supportfree_repeated_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb20 : c.val < 63
    · exact supportfree_repeated_b020 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb21 : c.val < 66
    · exact supportfree_repeated_b021 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb22 : c.val < 69
    · exact supportfree_repeated_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb23 : c.val < 72
    · exact supportfree_repeated_b023 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb24 : c.val < 75
    · exact supportfree_repeated_b024 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb25 : c.val < 78
    · exact supportfree_repeated_b025 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb26 : c.val < 81
    · exact supportfree_repeated_b026 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb27 : c.val < 84
    · exact supportfree_repeated_b027 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb28 : c.val < 87
    · exact supportfree_repeated_b028 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb29 : c.val < 90
    · exact supportfree_repeated_b029 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb30 : c.val < 93
    · exact supportfree_repeated_b030 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb31 : c.val < 96
    · exact supportfree_repeated_b031 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb32 : c.val < 99
    · exact supportfree_repeated_b032 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb33 : c.val < 102
    · exact supportfree_repeated_b033 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb34 : c.val < 105
    · exact supportfree_repeated_b034 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb35 : c.val < 108
    · exact supportfree_repeated_b035 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb36 : c.val < 111
    · exact supportfree_repeated_b036 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb37 : c.val < 114
    · exact supportfree_repeated_b037 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb38 : c.val < 117
    · exact supportfree_repeated_b038 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb39 : c.val < 120
    · exact supportfree_repeated_b039 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb40 : c.val < 123
    · exact supportfree_repeated_b040 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb41 : c.val < 126
    · exact supportfree_repeated_b041 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb42 : c.val < 129
    · exact supportfree_repeated_b042 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb43 : c.val < 132
    · exact supportfree_repeated_b043 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb44 : c.val < 135
    · exact supportfree_repeated_b044 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb45 : c.val < 138
    · exact supportfree_repeated_b045 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb46 : c.val < 141
    · exact supportfree_repeated_b046 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb47 : c.val < 144
    · exact supportfree_repeated_b047 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb48 : c.val < 147
    · exact supportfree_repeated_b048 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb49 : c.val < 150
    · exact supportfree_repeated_b049 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb50 : c.val < 153
    · exact supportfree_repeated_b050 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb51 : c.val < 156
    · exact supportfree_repeated_b051 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb52 : c.val < 159
    · exact supportfree_repeated_b052 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb53 : c.val < 162
    · exact supportfree_repeated_b053 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb54 : c.val < 165
    · exact supportfree_repeated_b054 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb55 : c.val < 168
    · exact supportfree_repeated_b055 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb56 : c.val < 171
    · exact supportfree_repeated_b056 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb57 : c.val < 174
    · exact supportfree_repeated_b057 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb58 : c.val < 177
    · exact supportfree_repeated_b058 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb59 : c.val < 180
    · exact supportfree_repeated_b059 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb60 : c.val < 183
    · exact supportfree_repeated_b060 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb61 : c.val < 186
    · exact supportfree_repeated_b061 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb62 : c.val < 189
    · exact supportfree_repeated_b062 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb63 : c.val < 192
    · exact supportfree_repeated_b063 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb64 : c.val < 195
    · exact supportfree_repeated_b064 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb65 : c.val < 198
    · exact supportfree_repeated_b065 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb66 : c.val < 201
    · exact supportfree_repeated_b066 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb67 : c.val < 204
    · exact supportfree_repeated_b067 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb68 : c.val < 207
    · exact supportfree_repeated_b068 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb69 : c.val < 210
    · exact supportfree_repeated_b069 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb70 : c.val < 213
    · exact supportfree_repeated_b070 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb71 : c.val < 216
    · exact supportfree_repeated_b071 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb72 : c.val < 219
    · exact supportfree_repeated_b072 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb73 : c.val < 222
    · exact supportfree_repeated_b073 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb74 : c.val < 225
    · exact supportfree_repeated_b074 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb75 : c.val < 228
    · exact supportfree_repeated_b075 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb76 : c.val < 231
    · exact supportfree_repeated_b076 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb77 : c.val < 234
    · exact supportfree_repeated_b077 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb78 : c.val < 237
    · exact supportfree_repeated_b078 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb79 : c.val < 240
    · exact supportfree_repeated_b079 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb80 : c.val < 243
    · exact supportfree_repeated_b080 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb81 : c.val < 246
    · exact supportfree_repeated_b081 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb82 : c.val < 249
    · exact supportfree_repeated_b082 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb83 : c.val < 252
    · exact supportfree_repeated_b083 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb84 : c.val < 255
    · exact supportfree_repeated_b084 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb85 : c.val < 258
    · exact supportfree_repeated_b085 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb86 : c.val < 261
    · exact supportfree_repeated_b086 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb87 : c.val < 264
    · exact supportfree_repeated_b087 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb88 : c.val < 267
    · exact supportfree_repeated_b088 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb89 : c.val < 270
    · exact supportfree_repeated_b089 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb90 : c.val < 273
    · exact supportfree_repeated_b090 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb91 : c.val < 276
    · exact supportfree_repeated_b091 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb92 : c.val < 279
    · exact supportfree_repeated_b092 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb93 : c.val < 282
    · exact supportfree_repeated_b093 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb94 : c.val < 285
    · exact supportfree_repeated_b094 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb95 : c.val < 288
    · exact supportfree_repeated_b095 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb96 : c.val < 291
    · exact supportfree_repeated_b096 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb97 : c.val < 294
    · exact supportfree_repeated_b097 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb98 : c.val < 297
    · exact supportfree_repeated_b098 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb99 : c.val < 300
    · exact supportfree_repeated_b099 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb100 : c.val < 303
    · exact supportfree_repeated_b100 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb101 : c.val < 306
    · exact supportfree_repeated_b101 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb102 : c.val < 309
    · exact supportfree_repeated_b102 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb103 : c.val < 312
    · exact supportfree_repeated_b103 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb104 : c.val < 315
    · exact supportfree_repeated_b104 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb105 : c.val < 318
    · exact supportfree_repeated_b105 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb106 : c.val < 321
    · exact supportfree_repeated_b106 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    exact supportfree_repeated_b107 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
  exact ordered_main_injective_of_cases p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) hex

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (43/8 : ℝ)) :
    ∀ X orders signs, OrderedChart p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) X orders signs → Function.Injective (fun j => orders j 0) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p010 p hpa hpb

#print axioms solution
