-- Prove2me | solution 1 for sudoku16_xor_84_remaining_70_normalized_cases_after_the_fifteen_panel_family
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:29:11.810631+00:00
-- url     : https://prove2.me/submissions/66115cfe-df8d-45e9-8481-4d9661dcbf25
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_57.hex_1f.Thm_sudoku16_xor_84_normalized_weight_0_is_excluded
import Theorems.hex_e4.hex_08.Thm_sudoku16_xor_84_normalized_weight_1_is_excluded
import Theorems.hex_f8.hex_ef.Thm_sudoku16_xor_84_normalized_weight_2_is_excluded
import Theorems.hex_b8.hex_4f.Thm_sudoku16_xor_84_normalized_weight_3_is_excluded
import Theorems.hex_e7.hex_5d.Thm_sudoku16_xor_84_normalized_weight_4_is_excluded
import Theorems.hex_ad.hex_54.Thm_sudoku16_xor_84_normalized_weight_5_is_excluded
import Theorems.hex_b7.hex_3d.Thm_sudoku16_xor_84_normalized_weight_6_is_excluded
import Theorems.hex_75.hex_72.Thm_sudoku16_xor_84_normalized_weight_7_is_excluded
import Theorems.hex_9e.hex_aa.Thm_sudoku16_xor_84_normalized_weight_8_is_excluded
import Theorems.hex_13.hex_85.Thm_sudoku16_xor_84_normalized_weight_9_is_excluded
import Theorems.hex_03.hex_f7.Thm_sudoku16_xor_84_normalized_weight_10_is_excluded
import Theorems.hex_c1.hex_6f.Thm_sudoku16_xor_84_normalized_weight_11_is_excluded
import Theorems.hex_97.hex_13.Thm_sudoku16_xor_84_normalized_weight_14_is_excluded
import Theorems.hex_92.hex_96.Thm_sudoku16_xor_84_normalized_weight_15_is_excluded
import Theorems.hex_d9.hex_37.Thm_sudoku16_xor_84_normalized_weight_16_is_excluded
import Theorems.hex_30.hex_c7.Thm_sudoku16_xor_84_normalized_weight_17_is_excluded
import Theorems.hex_c3.hex_d6.Thm_sudoku16_xor_84_normalized_weight_18_is_excluded
import Theorems.hex_63.hex_65.Thm_sudoku16_xor_84_normalized_weight_19_is_excluded
import Theorems.hex_a1.hex_16.Thm_sudoku16_xor_84_normalized_weight_20_is_excluded
import Theorems.hex_78.hex_8b.Thm_sudoku16_xor_84_normalized_weight_21_is_excluded
import Theorems.hex_8d.hex_9f.Thm_sudoku16_xor_84_normalized_weight_22_is_excluded
import Theorems.hex_95.hex_2c.Thm_sudoku16_xor_84_normalized_weight_23_is_excluded
import Theorems.hex_ad.hex_97.Thm_sudoku16_xor_84_normalized_weight_24_is_excluded
import Theorems.hex_6e.hex_54.Thm_sudoku16_xor_84_normalized_weight_25_is_excluded
import Theorems.hex_a5.hex_c0.Thm_sudoku16_xor_84_normalized_weight_26_is_excluded
import Theorems.hex_5b.hex_9f.Thm_sudoku16_xor_84_normalized_weight_27_is_excluded
import Theorems.hex_74.hex_92.Thm_sudoku16_xor_84_normalized_weight_28_is_excluded
import Theorems.hex_01.hex_9c.Thm_sudoku16_xor_84_normalized_weight_29_is_excluded
import Theorems.hex_19.hex_84.Thm_sudoku16_xor_84_normalized_weight_30_is_excluded
import Theorems.hex_61.hex_ca.Thm_sudoku16_xor_84_normalized_weight_31_is_excluded
import Theorems.hex_5b.hex_88.Thm_sudoku16_xor_84_normalized_weight_32_is_excluded
import Theorems.hex_b5.hex_70.Thm_sudoku16_xor_84_normalized_weight_33_is_excluded
import Theorems.hex_5e.hex_b8.Thm_sudoku16_xor_84_normalized_weight_34_is_excluded
import Theorems.hex_e2.hex_17.Thm_sudoku16_xor_84_normalized_weight_35_is_excluded
import Theorems.hex_e5.hex_1d.Thm_sudoku16_xor_84_normalized_weight_36_is_excluded
import Theorems.hex_3c.hex_4d.Thm_sudoku16_xor_84_normalized_weight_37_is_excluded
import Theorems.hex_94.hex_ad.Thm_sudoku16_xor_84_normalized_weight_38_is_excluded
import Theorems.hex_84.hex_f0.Thm_sudoku16_xor_84_normalized_weight_39_is_excluded
import Theorems.hex_51.hex_12.Thm_sudoku16_xor_84_normalized_weight_41_is_excluded
import Theorems.hex_2e.hex_40.Thm_sudoku16_xor_84_normalized_weight_42_is_excluded
import Theorems.hex_59.hex_36.Thm_sudoku16_xor_84_normalized_weight_43_is_excluded
import Theorems.hex_04.hex_85.Thm_sudoku16_xor_84_normalized_weight_44_is_excluded
import Theorems.hex_0a.hex_03.Thm_sudoku16_xor_84_normalized_weight_45_is_excluded
import Theorems.hex_9b.hex_42.Thm_sudoku16_xor_84_normalized_weight_46_is_excluded
import Theorems.hex_89.hex_37.Thm_sudoku16_xor_84_normalized_weight_47_is_excluded
import Theorems.hex_aa.hex_40.Thm_sudoku16_xor_84_normalized_weight_48_is_excluded
import Theorems.hex_64.hex_ff.Thm_sudoku16_xor_84_normalized_weight_49_is_excluded
import Theorems.hex_42.hex_5e.Thm_sudoku16_xor_84_normalized_weight_50_is_excluded
import Theorems.hex_00.hex_66.Thm_sudoku16_xor_84_normalized_weight_51_is_excluded
import Theorems.hex_2e.hex_1c.Thm_sudoku16_xor_84_normalized_weight_52_is_excluded
import Theorems.hex_aa.hex_a6.Thm_sudoku16_xor_84_normalized_weight_53_is_excluded
import Theorems.hex_27.hex_3a.Thm_sudoku16_xor_84_normalized_weight_54_is_excluded
import Theorems.hex_1f.hex_92.Thm_sudoku16_xor_84_normalized_weight_55_is_excluded
import Theorems.hex_d9.hex_77.Thm_sudoku16_xor_84_normalized_weight_57_is_excluded
import Theorems.hex_d3.hex_74.Thm_sudoku16_xor_84_normalized_weight_58_is_excluded
import Theorems.hex_41.hex_7e.Thm_sudoku16_xor_84_normalized_weight_59_is_excluded
import Theorems.hex_7e.hex_43.Thm_sudoku16_xor_84_normalized_weight_60_is_excluded
import Theorems.hex_10.hex_9a.Thm_sudoku16_xor_84_normalized_weight_61_is_excluded
import Theorems.hex_c8.hex_d4.Thm_sudoku16_xor_84_normalized_weight_62_is_excluded
import Theorems.hex_31.hex_a6.Thm_sudoku16_xor_84_restricted_opposite_weight_12_is_excluded
import Theorems.hex_ba.hex_ca.Thm_sudoku16_xor_84_restricted_opposite_weight_13_is_excluded
import Theorems.hex_84.hex_e3.Thm_sudoku16_xor_84_restricted_opposite_weight_40_is_excluded
import Theorems.hex_b8.hex_0d.Thm_sudoku16_xor_84_weight_56_opposite_orientation_0_is_excluded
import Theorems.hex_22.hex_91.Thm_sudoku16_xor_84_weight_56_opposite_orientation_1_is_excluded
import Theorems.hex_5b.hex_ee.Thm_sudoku16_xor_84_weight_56_opposite_orientation_2_is_excluded
import Theorems.hex_44.hex_b7.Thm_sudoku16_xor_84_weight_56_opposite_orientation_3_is_excluded
import Theorems.hex_e3.hex_4b.Thm_sudoku16_xor_84_weight_56_opposite_orientation_4_is_excluded
import Theorems.hex_0f.hex_63.Thm_sudoku16_xor_84_weight_56_opposite_orientation_5_is_excluded
import Theorems.hex_7d.hex_b3.Thm_sudoku16_xor_84_weight_56_opposite_orientation_6_is_excluded
import Theorems.hex_5c.hex_75.Thm_sudoku16_xor_84_weight_56_opposite_orientation_7_is_excluded
import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
import Mathlib.Tactic.FinCases
set_option maxHeartbeats 0
private theorem coverRemaining
    (h0 : sudoku16_xor_84_normalized_case 0)
    (h1 : sudoku16_xor_84_normalized_case 1)
    (h2 : sudoku16_xor_84_normalized_case 2)
    (h3 : sudoku16_xor_84_normalized_case 3)
    (h4 : sudoku16_xor_84_normalized_case 4)
    (h5 : sudoku16_xor_84_normalized_case 5)
    (h6 : sudoku16_xor_84_normalized_case 6)
    (h7 : sudoku16_xor_84_normalized_case 7)
    (h8 : sudoku16_xor_84_normalized_case 8)
    (h9 : sudoku16_xor_84_normalized_case 9)
    (h10 : sudoku16_xor_84_normalized_case 10)
    (h11 : sudoku16_xor_84_normalized_case 11)
    (h12 : sudoku16_xor_84_normalized_case 12)
    (h13 : sudoku16_xor_84_normalized_case 13)
    (h14 : sudoku16_xor_84_normalized_case 14)
    (h15 : sudoku16_xor_84_normalized_case 15)
    (h16 : sudoku16_xor_84_normalized_case 16)
    (h17 : sudoku16_xor_84_normalized_case 17)
    (h18 : sudoku16_xor_84_normalized_case 18)
    (h19 : sudoku16_xor_84_normalized_case 19)
    (h20 : sudoku16_xor_84_normalized_case 20)
    (h21 : sudoku16_xor_84_normalized_case 21)
    (h22 : sudoku16_xor_84_normalized_case 22)
    (h23 : sudoku16_xor_84_normalized_case 23)
    (h24 : sudoku16_xor_84_normalized_case 24)
    (h25 : sudoku16_xor_84_normalized_case 25)
    (h26 : sudoku16_xor_84_normalized_case 26)
    (h27 : sudoku16_xor_84_normalized_case 27)
    (h28 : sudoku16_xor_84_normalized_case 28)
    (h29 : sudoku16_xor_84_normalized_case 29)
    (h30 : sudoku16_xor_84_normalized_case 30)
    (h31 : sudoku16_xor_84_normalized_case 31)
    (h32 : sudoku16_xor_84_normalized_case 32)
    (h33 : sudoku16_xor_84_normalized_case 33)
    (h34 : sudoku16_xor_84_normalized_case 34)
    (h35 : sudoku16_xor_84_normalized_case 35)
    (h36 : sudoku16_xor_84_normalized_case 36)
    (h37 : sudoku16_xor_84_normalized_case 37)
    (h38 : sudoku16_xor_84_normalized_case 38)
    (h39 : sudoku16_xor_84_normalized_case 39)
    (h40 : sudoku16_xor_84_normalized_case 40)
    (h41 : sudoku16_xor_84_normalized_case 41)
    (h42 : sudoku16_xor_84_normalized_case 42)
    (h43 : sudoku16_xor_84_normalized_case 43)
    (h44 : sudoku16_xor_84_normalized_case 44)
    (h45 : sudoku16_xor_84_normalized_case 45)
    (h46 : sudoku16_xor_84_normalized_case 46)
    (h47 : sudoku16_xor_84_normalized_case 47)
    (h48 : sudoku16_xor_84_normalized_case 48)
    (h49 : sudoku16_xor_84_normalized_case 49)
    (h50 : sudoku16_xor_84_normalized_case 50)
    (h51 : sudoku16_xor_84_normalized_case 51)
    (h52 : sudoku16_xor_84_normalized_case 52)
    (h53 : sudoku16_xor_84_normalized_case 53)
    (h54 : sudoku16_xor_84_normalized_case 54)
    (h55 : sudoku16_xor_84_normalized_case 55)
    (h56 : sudoku16_xor_84_normalized_case 56)
    (h57 : sudoku16_xor_84_normalized_case 57)
    (h58 : sudoku16_xor_84_normalized_case 58)
    (h60 : sudoku16_xor_84_normalized_case 60)
    (h61 : sudoku16_xor_84_normalized_case 61)
    (h62 : sudoku16_xor_84_normalized_case 62)
    (h63 : sudoku16_xor_84_normalized_case 63)
    (h64 : sudoku16_xor_84_normalized_case 64)
    (h65 : sudoku16_xor_84_normalized_case 65)
    (h66 : sudoku16_xor_84_normalized_case 66)
    (h67 : sudoku16_xor_84_normalized_case 67)
    (h68 : sudoku16_xor_84_normalized_case 68)
    (h69 : sudoku16_xor_84_normalized_case 69)
    (h70 : sudoku16_xor_84_normalized_case 70) : ∀ i : Fin 71, i ≠ 59 → sudoku16_xor_84_normalized_case i := by
  intro i hi
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55
  · exact h56
  · exact h57
  · exact h58
  · exact (hi rfl).elim
  · exact h60
  · exact h61
  · exact h62
  · exact h63
  · exact h64
  · exact h65
  · exact h66
  · exact h67
  · exact h68
  · exact h69
  · exact h70
theorem solution : ∀ i : Fin 71, i ≠ 59 → sudoku16_xor_84_normalized_case i := coverRemaining
  sudoku16_xor_84_normalized_weight_0_is_excluded
  sudoku16_xor_84_normalized_weight_1_is_excluded
  sudoku16_xor_84_normalized_weight_2_is_excluded
  sudoku16_xor_84_normalized_weight_3_is_excluded
  sudoku16_xor_84_normalized_weight_4_is_excluded
  sudoku16_xor_84_normalized_weight_5_is_excluded
  sudoku16_xor_84_normalized_weight_6_is_excluded
  sudoku16_xor_84_normalized_weight_7_is_excluded
  sudoku16_xor_84_normalized_weight_8_is_excluded
  sudoku16_xor_84_normalized_weight_9_is_excluded
  sudoku16_xor_84_normalized_weight_10_is_excluded
  sudoku16_xor_84_normalized_weight_11_is_excluded
  sudoku16_xor_84_normalized_weight_14_is_excluded
  sudoku16_xor_84_normalized_weight_15_is_excluded
  sudoku16_xor_84_normalized_weight_16_is_excluded
  sudoku16_xor_84_normalized_weight_17_is_excluded
  sudoku16_xor_84_normalized_weight_18_is_excluded
  sudoku16_xor_84_normalized_weight_19_is_excluded
  sudoku16_xor_84_normalized_weight_20_is_excluded
  sudoku16_xor_84_normalized_weight_21_is_excluded
  sudoku16_xor_84_normalized_weight_22_is_excluded
  sudoku16_xor_84_normalized_weight_23_is_excluded
  sudoku16_xor_84_normalized_weight_24_is_excluded
  sudoku16_xor_84_normalized_weight_25_is_excluded
  sudoku16_xor_84_normalized_weight_26_is_excluded
  sudoku16_xor_84_normalized_weight_27_is_excluded
  sudoku16_xor_84_normalized_weight_28_is_excluded
  sudoku16_xor_84_normalized_weight_29_is_excluded
  sudoku16_xor_84_normalized_weight_30_is_excluded
  sudoku16_xor_84_normalized_weight_31_is_excluded
  sudoku16_xor_84_normalized_weight_32_is_excluded
  sudoku16_xor_84_normalized_weight_33_is_excluded
  sudoku16_xor_84_normalized_weight_34_is_excluded
  sudoku16_xor_84_normalized_weight_35_is_excluded
  sudoku16_xor_84_normalized_weight_36_is_excluded
  sudoku16_xor_84_normalized_weight_37_is_excluded
  sudoku16_xor_84_normalized_weight_38_is_excluded
  sudoku16_xor_84_normalized_weight_39_is_excluded
  sudoku16_xor_84_normalized_weight_41_is_excluded
  sudoku16_xor_84_normalized_weight_42_is_excluded
  sudoku16_xor_84_normalized_weight_43_is_excluded
  sudoku16_xor_84_normalized_weight_44_is_excluded
  sudoku16_xor_84_normalized_weight_45_is_excluded
  sudoku16_xor_84_normalized_weight_46_is_excluded
  sudoku16_xor_84_normalized_weight_47_is_excluded
  sudoku16_xor_84_normalized_weight_48_is_excluded
  sudoku16_xor_84_normalized_weight_49_is_excluded
  sudoku16_xor_84_normalized_weight_50_is_excluded
  sudoku16_xor_84_normalized_weight_51_is_excluded
  sudoku16_xor_84_normalized_weight_52_is_excluded
  sudoku16_xor_84_normalized_weight_53_is_excluded
  sudoku16_xor_84_normalized_weight_54_is_excluded
  sudoku16_xor_84_normalized_weight_55_is_excluded
  sudoku16_xor_84_normalized_weight_57_is_excluded
  sudoku16_xor_84_normalized_weight_58_is_excluded
  sudoku16_xor_84_normalized_weight_59_is_excluded
  sudoku16_xor_84_normalized_weight_60_is_excluded
  sudoku16_xor_84_normalized_weight_61_is_excluded
  sudoku16_xor_84_normalized_weight_62_is_excluded
  sudoku16_xor_84_restricted_opposite_weight_12_is_excluded
  sudoku16_xor_84_restricted_opposite_weight_13_is_excluded
  sudoku16_xor_84_restricted_opposite_weight_40_is_excluded
  sudoku16_xor_84_weight_56_opposite_orientation_0_is_excluded
  sudoku16_xor_84_weight_56_opposite_orientation_1_is_excluded
  sudoku16_xor_84_weight_56_opposite_orientation_2_is_excluded
  sudoku16_xor_84_weight_56_opposite_orientation_3_is_excluded
  sudoku16_xor_84_weight_56_opposite_orientation_4_is_excluded
  sudoku16_xor_84_weight_56_opposite_orientation_5_is_excluded
  sudoku16_xor_84_weight_56_opposite_orientation_6_is_excluded
  sudoku16_xor_84_weight_56_opposite_orientation_7_is_excluded
