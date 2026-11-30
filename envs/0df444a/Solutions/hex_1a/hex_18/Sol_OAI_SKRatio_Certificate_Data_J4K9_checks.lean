-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J4K9.checks
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T01:10:42.105507+00:00
-- url     : https://prove2.me/submissions/4be0b5ec-62c1-4054-b23f-9deab6f2d080

import Mathlib
import Definitions.hex_6b.hex_ce.Def_OAIQ024S011
import Definitions.hex_32.hex_d8.Def_OAIQ024S015
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016
import Theorems.hex_34.hex_2a.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_12
import Theorems.hex_e1.hex_24.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_13
import Theorems.hex_fb.hex_cc.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_14
import Theorems.hex_2b.hex_66.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_15
import Theorems.hex_c4.hex_96.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_16
import Theorems.hex_95.hex_ca.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_17
import Theorems.hex_bf.hex_4f.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_18
import Theorems.hex_f0.hex_0a.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_19
import Theorems.hex_06.hex_3f.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_20
import Theorems.hex_68.hex_f1.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_21
import Theorems.hex_e1.hex_d5.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_22
import Theorems.hex_55.hex_06.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_23
import Theorems.hex_48.hex_8b.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_24
import Theorems.hex_f9.hex_9d.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_25
import Theorems.hex_e2.hex_ad.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_26
import Theorems.hex_8b.hex_58.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_27
import Theorems.hex_8f.hex_c6.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_28
import Theorems.hex_df.hex_28.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_29
import Theorems.hex_2c.hex_28.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_30
import Theorems.hex_26.hex_2b.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_31
import Theorems.hex_ce.hex_41.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_32
import Theorems.hex_01.hex_ed.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_33
import Theorems.hex_7f.hex_20.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_34
import Theorems.hex_56.hex_1c.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_35
import Theorems.hex_77.hex_21.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_36
import Theorems.hex_ec.hex_ae.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_37
import Theorems.hex_cb.hex_8b.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_38
import Theorems.hex_b3.hex_ea.Thm_OAI_SKRatio_Certificate_Data_J4K9_check_39

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ4K9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J4K9

lemma check_0 : expression.check (-10+(0:ℚ)*(10*(1/20))) (1/20) 10 (blocks 0) = true := by decide +kernel
lemma check_1 : expression.check (-10+(1:ℚ)*(10*(1/20))) (1/20) 10 (blocks 1) = true := by decide +kernel
lemma check_2 : expression.check (-10+(2:ℚ)*(10*(1/20))) (1/20) 10 (blocks 2) = true := by decide +kernel
lemma check_3 : expression.check (-10+(3:ℚ)*(10*(1/20))) (1/20) 10 (blocks 3) = true := by decide +kernel
lemma check_4 : expression.check (-10+(4:ℚ)*(10*(1/20))) (1/20) 10 (blocks 4) = true := by decide +kernel
lemma check_5 : expression.check (-10+(5:ℚ)*(10*(1/20))) (1/20) 10 (blocks 5) = true := by decide +kernel
lemma check_6 : expression.check (-10+(6:ℚ)*(10*(1/20))) (1/20) 10 (blocks 6) = true := by decide +kernel
lemma check_7 : expression.check (-10+(7:ℚ)*(10*(1/20))) (1/20) 10 (blocks 7) = true := by decide +kernel
lemma check_8 : expression.check (-10+(8:ℚ)*(10*(1/20))) (1/20) 10 (blocks 8) = true := by decide +kernel
lemma check_9 : expression.check (-10+(9:ℚ)*(10*(1/20))) (1/20) 10 (blocks 9) = true := by decide +kernel
lemma check_10 : expression.check (-10+(10:ℚ)*(10*(1/20))) (1/20) 10 (blocks 10) = true := by decide +kernel
lemma check_11 : expression.check (-10+(11:ℚ)*(10*(1/20))) (1/20) 10 (blocks 11) = true := by decide +kernel

lemma checks_oai (i : ℕ) (hi : i < 40) :
    expression.check (-10+(i:ℚ)*(10*(1/20))) (1/20) 10 (blocks i) = true := by
  interval_cases i
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39

end SKRatio.Certificate.Data.J4K9

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J4K9.checks_oai := @OAI.SKRatio.Certificate.Data.J4K9.checks_oai
