-- Prove2me | solution 1 for sudoku16_xor_fifteen_panel_initial_constraints_are_inconsistent
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T10:07:14.795936+00:00
-- url     : https://prove2.me/submissions/e5d998df-f5ec-4791-b6be-1b08b0a85ac7

import Theorems.hex_c9.hex_a5.Thm_sudoku16_xor_fifteen_panel_deductions_11023_15118
import Theorems.hex_5f.hex_bd.Thm_sudoku16_xor_fifteen_panel_deductions_15119_19214
import Theorems.hex_1b.hex_98.Thm_sudoku16_xor_fifteen_panel_deductions_19215_23310
import Theorems.hex_1e.hex_05.Thm_sudoku16_xor_fifteen_panel_deductions_23311_27406
import Theorems.hex_f4.hex_38.Thm_sudoku16_xor_fifteen_panel_deductions_27407_31502
import Theorems.hex_7f.hex_e1.Thm_sudoku16_xor_fifteen_panel_deductions_31503_35598
import Theorems.hex_dd.hex_64.Thm_sudoku16_xor_fifteen_panel_deductions_35599_39694
import Theorems.hex_70.hex_ae.Thm_sudoku16_xor_fifteen_panel_deductions_39695_43790
import Theorems.hex_a2.hex_54.Thm_sudoku16_xor_fifteen_panel_deductions_43791_47886
import Theorems.hex_dd.hex_2d.Thm_sudoku16_xor_fifteen_panel_deductions_47887_51982
import Theorems.hex_19.hex_00.Thm_sudoku16_xor_fifteen_panel_deductions_51983_56078
import Theorems.hex_21.hex_01.Thm_sudoku16_xor_fifteen_panel_deductions_56079_60174
import Theorems.hex_56.hex_cb.Thm_sudoku16_xor_fifteen_panel_deductions_60175_64270
import Theorems.hex_df.hex_2e.Thm_sudoku16_xor_fifteen_panel_deductions_64271_68366
import Theorems.hex_92.hex_35.Thm_sudoku16_xor_fifteen_panel_deductions_68367_72462
import Theorems.hex_b7.hex_92.Thm_sudoku16_xor_fifteen_panel_deductions_72463_76558
import Theorems.hex_64.hex_e1.Thm_sudoku16_xor_fifteen_panel_deductions_76559_80654
import Theorems.hex_1e.hex_c5.Thm_sudoku16_xor_fifteen_panel_deductions_80655_84750
import Theorems.hex_ea.hex_29.Thm_sudoku16_xor_fifteen_panel_deductions_84751_88846
import Theorems.hex_bc.hex_48.Thm_sudoku16_xor_fifteen_panel_deductions_88847_92942
import Theorems.hex_16.hex_61.Thm_sudoku16_xor_fifteen_panel_deductions_92943_97038
import Theorems.hex_a4.hex_4e.Thm_sudoku16_xor_fifteen_panel_deductions_97039_101134
import Theorems.hex_f1.hex_09.Thm_sudoku16_xor_fifteen_panel_deductions_101135_105230
import Theorems.hex_b1.hex_37.Thm_sudoku16_xor_fifteen_panel_deductions_105231_109326
import Theorems.hex_38.hex_b5.Thm_sudoku16_xor_fifteen_panel_deductions_109327_113422
import Theorems.hex_2f.hex_72.Thm_sudoku16_xor_fifteen_panel_deductions_113423_117518
import Theorems.hex_8e.hex_00.Thm_sudoku16_xor_fifteen_panel_deductions_117519_121614
import Theorems.hex_ee.hex_ee.Thm_sudoku16_xor_fifteen_panel_deductions_121615_125710
import Theorems.hex_8c.hex_f2.Thm_sudoku16_xor_fifteen_panel_deductions_125711_129806
import Theorems.hex_42.hex_5f.Thm_sudoku16_xor_fifteen_panel_deductions_129807_133902
import Theorems.hex_a6.hex_af.Thm_sudoku16_xor_fifteen_panel_deductions_133903_137998
import Theorems.hex_a4.hex_a3.Thm_sudoku16_xor_fifteen_panel_deductions_137999_142094
import Theorems.hex_e4.hex_ec.Thm_sudoku16_xor_fifteen_panel_deductions_142095_146190
import Theorems.hex_bb.hex_13.Thm_sudoku16_xor_fifteen_panel_deductions_146191_150286
import Theorems.hex_c8.hex_47.Thm_sudoku16_xor_fifteen_panel_deductions_150287_154382
import Theorems.hex_54.hex_d2.Thm_sudoku16_xor_fifteen_panel_deductions_154383_158478
import Theorems.hex_e1.hex_ed.Thm_sudoku16_xor_fifteen_panel_deductions_158479_162574
import Theorems.hex_30.hex_19.Thm_sudoku16_xor_fifteen_panel_deductions_162575_166670
import Theorems.hex_cd.hex_1a.Thm_sudoku16_xor_fifteen_panel_deductions_166671_170766
import Theorems.hex_38.hex_ea.Thm_sudoku16_xor_fifteen_panel_deductions_170767_174862
import Theorems.hex_a7.hex_43.Thm_sudoku16_xor_fifteen_panel_deductions_174863_178958
import Theorems.hex_57.hex_7c.Thm_sudoku16_xor_fifteen_panel_deductions_178959_183054
import Theorems.hex_7c.hex_ba.Thm_sudoku16_xor_fifteen_panel_deductions_183055_187150
import Theorems.hex_b7.hex_9b.Thm_sudoku16_xor_fifteen_panel_deductions_187151_191246
import Theorems.hex_d2.hex_25.Thm_sudoku16_xor_fifteen_panel_deductions_191247_195342
import Theorems.hex_36.hex_78.Thm_sudoku16_xor_fifteen_panel_deductions_195343_199438
import Theorems.hex_92.hex_af.Thm_sudoku16_xor_fifteen_panel_deductions_199439_203534
import Theorems.hex_f8.hex_70.Thm_sudoku16_xor_fifteen_panel_deductions_203535_207630
import Theorems.hex_78.hex_b8.Thm_sudoku16_xor_fifteen_panel_deductions_207631_211726
import Theorems.hex_76.hex_05.Thm_sudoku16_xor_fifteen_panel_deductions_211727_215822
import Theorems.hex_3c.hex_06.Thm_sudoku16_xor_fifteen_panel_deductions_215823_219918
import Theorems.hex_1a.hex_06.Thm_sudoku16_xor_fifteen_panel_deductions_219919_224014
import Theorems.hex_0e.hex_09.Thm_sudoku16_xor_fifteen_panel_deductions_224015_228110
import Theorems.hex_ed.hex_a7.Thm_sudoku16_xor_fifteen_panel_deductions_228111_232206
import Theorems.hex_f6.hex_1f.Thm_sudoku16_xor_fifteen_panel_deductions_232207_236302
import Theorems.hex_87.hex_f5.Thm_sudoku16_xor_fifteen_panel_deductions_236303_240398
import Theorems.hex_3f.hex_20.Thm_sudoku16_xor_fifteen_panel_deductions_240399_244494
import Theorems.hex_97.hex_fb.Thm_sudoku16_xor_fifteen_panel_deductions_244495_245101
import Definitions.hex_4b.hex_70.Def_sudoku16_xor_fifteen_panel_clause_satisfied
set_option maxHeartbeats 0
private theorem assembled
  (batch0 : ∀ truth : Nat → Prop, (∀ i < 11023, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 15119, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch1 : ∀ truth : Nat → Prop, (∀ i < 15119, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 19215, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch2 : ∀ truth : Nat → Prop, (∀ i < 19215, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 23311, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch3 : ∀ truth : Nat → Prop, (∀ i < 23311, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 27407, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch4 : ∀ truth : Nat → Prop, (∀ i < 27407, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 31503, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch5 : ∀ truth : Nat → Prop, (∀ i < 31503, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 35599, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch6 : ∀ truth : Nat → Prop, (∀ i < 35599, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 39695, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch7 : ∀ truth : Nat → Prop, (∀ i < 39695, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 43791, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch8 : ∀ truth : Nat → Prop, (∀ i < 43791, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 47887, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch9 : ∀ truth : Nat → Prop, (∀ i < 47887, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 51983, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch10 : ∀ truth : Nat → Prop, (∀ i < 51983, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 56079, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch11 : ∀ truth : Nat → Prop, (∀ i < 56079, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 60175, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch12 : ∀ truth : Nat → Prop, (∀ i < 60175, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 64271, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch13 : ∀ truth : Nat → Prop, (∀ i < 64271, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 68367, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch14 : ∀ truth : Nat → Prop, (∀ i < 68367, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 72463, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch15 : ∀ truth : Nat → Prop, (∀ i < 72463, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 76559, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch16 : ∀ truth : Nat → Prop, (∀ i < 76559, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 80655, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch17 : ∀ truth : Nat → Prop, (∀ i < 80655, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 84751, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch18 : ∀ truth : Nat → Prop, (∀ i < 84751, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 88847, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch19 : ∀ truth : Nat → Prop, (∀ i < 88847, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 92943, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch20 : ∀ truth : Nat → Prop, (∀ i < 92943, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 97039, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch21 : ∀ truth : Nat → Prop, (∀ i < 97039, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 101135, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch22 : ∀ truth : Nat → Prop, (∀ i < 101135, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 105231, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch23 : ∀ truth : Nat → Prop, (∀ i < 105231, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 109327, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch24 : ∀ truth : Nat → Prop, (∀ i < 109327, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 113423, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch25 : ∀ truth : Nat → Prop, (∀ i < 113423, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 117519, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch26 : ∀ truth : Nat → Prop, (∀ i < 117519, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 121615, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch27 : ∀ truth : Nat → Prop, (∀ i < 121615, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 125711, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch28 : ∀ truth : Nat → Prop, (∀ i < 125711, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 129807, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch29 : ∀ truth : Nat → Prop, (∀ i < 129807, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 133903, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch30 : ∀ truth : Nat → Prop, (∀ i < 133903, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 137999, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch31 : ∀ truth : Nat → Prop, (∀ i < 137999, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 142095, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch32 : ∀ truth : Nat → Prop, (∀ i < 142095, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 146191, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch33 : ∀ truth : Nat → Prop, (∀ i < 146191, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 150287, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch34 : ∀ truth : Nat → Prop, (∀ i < 150287, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 154383, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch35 : ∀ truth : Nat → Prop, (∀ i < 154383, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 158479, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch36 : ∀ truth : Nat → Prop, (∀ i < 158479, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 162575, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch37 : ∀ truth : Nat → Prop, (∀ i < 162575, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 166671, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch38 : ∀ truth : Nat → Prop, (∀ i < 166671, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 170767, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch39 : ∀ truth : Nat → Prop, (∀ i < 170767, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 174863, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch40 : ∀ truth : Nat → Prop, (∀ i < 174863, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 178959, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch41 : ∀ truth : Nat → Prop, (∀ i < 178959, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 183055, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch42 : ∀ truth : Nat → Prop, (∀ i < 183055, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 187151, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch43 : ∀ truth : Nat → Prop, (∀ i < 187151, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 191247, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch44 : ∀ truth : Nat → Prop, (∀ i < 191247, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 195343, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch45 : ∀ truth : Nat → Prop, (∀ i < 195343, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 199439, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch46 : ∀ truth : Nat → Prop, (∀ i < 199439, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 203535, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch47 : ∀ truth : Nat → Prop, (∀ i < 203535, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 207631, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch48 : ∀ truth : Nat → Prop, (∀ i < 207631, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 211727, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch49 : ∀ truth : Nat → Prop, (∀ i < 211727, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 215823, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch50 : ∀ truth : Nat → Prop, (∀ i < 215823, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 219919, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch51 : ∀ truth : Nat → Prop, (∀ i < 219919, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 224015, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch52 : ∀ truth : Nat → Prop, (∀ i < 224015, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 228111, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch53 : ∀ truth : Nat → Prop, (∀ i < 228111, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 232207, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch54 : ∀ truth : Nat → Prop, (∀ i < 232207, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 236303, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch55 : ∀ truth : Nat → Prop, (∀ i < 236303, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 240399, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch56 : ∀ truth : Nat → Prop, (∀ i < 240399, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 244495, sudoku16_xor_fifteen_panel_clause_satisfied truth i)
  (batch57 : ∀ truth : Nat → Prop, (∀ i < 244495, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → ∀ i < 245102, sudoku16_xor_fifteen_panel_clause_satisfied truth i) : ∀ truth : Nat → Prop, (∀ i < 11023, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → False := by
  intro truth start
  have prefix0 := batch0 truth start
  have prefix1 := batch1 truth prefix0
  have prefix2 := batch2 truth prefix1
  have prefix3 := batch3 truth prefix2
  have prefix4 := batch4 truth prefix3
  have prefix5 := batch5 truth prefix4
  have prefix6 := batch6 truth prefix5
  have prefix7 := batch7 truth prefix6
  have prefix8 := batch8 truth prefix7
  have prefix9 := batch9 truth prefix8
  have prefix10 := batch10 truth prefix9
  have prefix11 := batch11 truth prefix10
  have prefix12 := batch12 truth prefix11
  have prefix13 := batch13 truth prefix12
  have prefix14 := batch14 truth prefix13
  have prefix15 := batch15 truth prefix14
  have prefix16 := batch16 truth prefix15
  have prefix17 := batch17 truth prefix16
  have prefix18 := batch18 truth prefix17
  have prefix19 := batch19 truth prefix18
  have prefix20 := batch20 truth prefix19
  have prefix21 := batch21 truth prefix20
  have prefix22 := batch22 truth prefix21
  have prefix23 := batch23 truth prefix22
  have prefix24 := batch24 truth prefix23
  have prefix25 := batch25 truth prefix24
  have prefix26 := batch26 truth prefix25
  have prefix27 := batch27 truth prefix26
  have prefix28 := batch28 truth prefix27
  have prefix29 := batch29 truth prefix28
  have prefix30 := batch30 truth prefix29
  have prefix31 := batch31 truth prefix30
  have prefix32 := batch32 truth prefix31
  have prefix33 := batch33 truth prefix32
  have prefix34 := batch34 truth prefix33
  have prefix35 := batch35 truth prefix34
  have prefix36 := batch36 truth prefix35
  have prefix37 := batch37 truth prefix36
  have prefix38 := batch38 truth prefix37
  have prefix39 := batch39 truth prefix38
  have prefix40 := batch40 truth prefix39
  have prefix41 := batch41 truth prefix40
  have prefix42 := batch42 truth prefix41
  have prefix43 := batch43 truth prefix42
  have prefix44 := batch44 truth prefix43
  have prefix45 := batch45 truth prefix44
  have prefix46 := batch46 truth prefix45
  have prefix47 := batch47 truth prefix46
  have prefix48 := batch48 truth prefix47
  have prefix49 := batch49 truth prefix48
  have prefix50 := batch50 truth prefix49
  have prefix51 := batch51 truth prefix50
  have prefix52 := batch52 truth prefix51
  have prefix53 := batch53 truth prefix52
  have prefix54 := batch54 truth prefix53
  have prefix55 := batch55 truth prefix54
  have prefix56 := batch56 truth prefix55
  have prefix57 := batch57 truth prefix56
  obtain ⟨v,hv,bit,_⟩ := prefix57 245101 (by decide)
  have empty : Xor84Case.get 245101=0 := by decide +kernel
  rw [empty] at bit
  simp at bit
theorem solution : ∀ truth : Nat → Prop, (∀ i < 11023, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → False :=
  assembled
    sudoku16_xor_fifteen_panel_deductions_11023_15118
    sudoku16_xor_fifteen_panel_deductions_15119_19214
    sudoku16_xor_fifteen_panel_deductions_19215_23310
    sudoku16_xor_fifteen_panel_deductions_23311_27406
    sudoku16_xor_fifteen_panel_deductions_27407_31502
    sudoku16_xor_fifteen_panel_deductions_31503_35598
    sudoku16_xor_fifteen_panel_deductions_35599_39694
    sudoku16_xor_fifteen_panel_deductions_39695_43790
    sudoku16_xor_fifteen_panel_deductions_43791_47886
    sudoku16_xor_fifteen_panel_deductions_47887_51982
    sudoku16_xor_fifteen_panel_deductions_51983_56078
    sudoku16_xor_fifteen_panel_deductions_56079_60174
    sudoku16_xor_fifteen_panel_deductions_60175_64270
    sudoku16_xor_fifteen_panel_deductions_64271_68366
    sudoku16_xor_fifteen_panel_deductions_68367_72462
    sudoku16_xor_fifteen_panel_deductions_72463_76558
    sudoku16_xor_fifteen_panel_deductions_76559_80654
    sudoku16_xor_fifteen_panel_deductions_80655_84750
    sudoku16_xor_fifteen_panel_deductions_84751_88846
    sudoku16_xor_fifteen_panel_deductions_88847_92942
    sudoku16_xor_fifteen_panel_deductions_92943_97038
    sudoku16_xor_fifteen_panel_deductions_97039_101134
    sudoku16_xor_fifteen_panel_deductions_101135_105230
    sudoku16_xor_fifteen_panel_deductions_105231_109326
    sudoku16_xor_fifteen_panel_deductions_109327_113422
    sudoku16_xor_fifteen_panel_deductions_113423_117518
    sudoku16_xor_fifteen_panel_deductions_117519_121614
    sudoku16_xor_fifteen_panel_deductions_121615_125710
    sudoku16_xor_fifteen_panel_deductions_125711_129806
    sudoku16_xor_fifteen_panel_deductions_129807_133902
    sudoku16_xor_fifteen_panel_deductions_133903_137998
    sudoku16_xor_fifteen_panel_deductions_137999_142094
    sudoku16_xor_fifteen_panel_deductions_142095_146190
    sudoku16_xor_fifteen_panel_deductions_146191_150286
    sudoku16_xor_fifteen_panel_deductions_150287_154382
    sudoku16_xor_fifteen_panel_deductions_154383_158478
    sudoku16_xor_fifteen_panel_deductions_158479_162574
    sudoku16_xor_fifteen_panel_deductions_162575_166670
    sudoku16_xor_fifteen_panel_deductions_166671_170766
    sudoku16_xor_fifteen_panel_deductions_170767_174862
    sudoku16_xor_fifteen_panel_deductions_174863_178958
    sudoku16_xor_fifteen_panel_deductions_178959_183054
    sudoku16_xor_fifteen_panel_deductions_183055_187150
    sudoku16_xor_fifteen_panel_deductions_187151_191246
    sudoku16_xor_fifteen_panel_deductions_191247_195342
    sudoku16_xor_fifteen_panel_deductions_195343_199438
    sudoku16_xor_fifteen_panel_deductions_199439_203534
    sudoku16_xor_fifteen_panel_deductions_203535_207630
    sudoku16_xor_fifteen_panel_deductions_207631_211726
    sudoku16_xor_fifteen_panel_deductions_211727_215822
    sudoku16_xor_fifteen_panel_deductions_215823_219918
    sudoku16_xor_fifteen_panel_deductions_219919_224014
    sudoku16_xor_fifteen_panel_deductions_224015_228110
    sudoku16_xor_fifteen_panel_deductions_228111_232206
    sudoku16_xor_fifteen_panel_deductions_232207_236302
    sudoku16_xor_fifteen_panel_deductions_236303_240398
    sudoku16_xor_fifteen_panel_deductions_240399_244494
    sudoku16_xor_fifteen_panel_deductions_244495_245101
