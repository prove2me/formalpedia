-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow13_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:40.091873+00:00
-- url     : https://prove2.me/submissions/e218fb83-6574-4041-9f07-a77162658a3e

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_ad.hex_18.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_0_e
import Theorems.hex_e5.hex_f0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_1_e
import Theorems.hex_4d.hex_9e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_2_e
import Theorems.hex_c9.hex_39.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_3_e
import Theorems.hex_4a.hex_38.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_4_e
import Theorems.hex_9e.hex_4e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_5_e
import Theorems.hex_e8.hex_6b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_6_e
import Theorems.hex_11.hex_9e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_7_e
import Theorems.hex_01.hex_e1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_8_e
import Theorems.hex_65.hex_8b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_9_e
import Theorems.hex_a6.hex_38.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_10_e
import Theorems.hex_8c.hex_17.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_11_e
import Theorems.hex_fa.hex_c0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_12_e
import Theorems.hex_88.hex_cc.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_13_e
import Theorems.hex_fb.hex_d2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_14_e
import Theorems.hex_32.hex_11.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_15_e
import Theorems.hex_f2.hex_95.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_16_e
import Theorems.hex_67.hex_e6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_17_e
import Theorems.hex_8e.hex_39.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_18_e
import Theorems.hex_3e.hex_cf.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_19_e
import Theorems.hex_ca.hex_cf.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_20_e
import Theorems.hex_fe.hex_a2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_21_e
import Theorems.hex_c3.hex_d4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_22_e
import Theorems.hex_11.hex_b4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_23_e
import Theorems.hex_20.hex_4c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_24_e
import Theorems.hex_55.hex_21.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_25_e
import Theorems.hex_aa.hex_62.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_13_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow13_e_oai : ∀ j : Fin 27, Z 13 j =
    ∑ k, lowerUnit entries k 13 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_13_0_e
  · exact entry_13_1_e
  · exact entry_13_2_e
  · exact entry_13_3_e
  · exact entry_13_4_e
  · exact entry_13_5_e
  · exact entry_13_6_e
  · exact entry_13_7_e
  · exact entry_13_8_e
  · exact entry_13_9_e
  · exact entry_13_10_e
  · exact entry_13_11_e
  · exact entry_13_12_e
  · exact entry_13_13_e
  · exact entry_13_14_e
  · exact entry_13_15_e
  · exact entry_13_16_e
  · exact entry_13_17_e
  · exact entry_13_18_e
  · exact entry_13_19_e
  · exact entry_13_20_e
  · exact entry_13_21_e
  · exact entry_13_22_e
  · exact entry_13_23_e
  · exact entry_13_24_e
  · exact entry_13_25_e
  · exact entry_13_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow13_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow13_e_oai
