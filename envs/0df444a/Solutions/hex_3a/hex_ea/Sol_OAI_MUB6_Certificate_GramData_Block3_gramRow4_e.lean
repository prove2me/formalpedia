-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow4_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:38.820963+00:00
-- url     : https://prove2.me/submissions/70baab4a-e6cd-454d-9524-0a208d3a71ec

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_80.hex_ea.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_0_e
import Theorems.hex_86.hex_58.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_1_e
import Theorems.hex_cb.hex_3f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_2_e
import Theorems.hex_72.hex_ae.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_3_e
import Theorems.hex_a5.hex_84.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_4_e
import Theorems.hex_e5.hex_d1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_5_e
import Theorems.hex_29.hex_b4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_6_e
import Theorems.hex_46.hex_d1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_7_e
import Theorems.hex_3b.hex_87.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_8_e
import Theorems.hex_80.hex_3a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_9_e
import Theorems.hex_aa.hex_e6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_10_e
import Theorems.hex_0f.hex_f6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_11_e
import Theorems.hex_5a.hex_12.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_12_e
import Theorems.hex_d7.hex_b2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_13_e
import Theorems.hex_a3.hex_e5.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_14_e
import Theorems.hex_8e.hex_77.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_15_e
import Theorems.hex_3d.hex_b6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_16_e
import Theorems.hex_b5.hex_73.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_17_e
import Theorems.hex_b4.hex_9c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_18_e
import Theorems.hex_04.hex_39.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_19_e
import Theorems.hex_4d.hex_a1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_20_e
import Theorems.hex_3b.hex_8a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_21_e
import Theorems.hex_73.hex_f2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_22_e
import Theorems.hex_44.hex_69.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_23_e
import Theorems.hex_d1.hex_e4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_24_e
import Theorems.hex_43.hex_ca.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_25_e
import Theorems.hex_f9.hex_bf.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_4_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow4_e_oai : ∀ j : Fin 27, Z 4 j =
    ∑ k, lowerUnit entries k 4 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_4_0_e
  · exact entry_4_1_e
  · exact entry_4_2_e
  · exact entry_4_3_e
  · exact entry_4_4_e
  · exact entry_4_5_e
  · exact entry_4_6_e
  · exact entry_4_7_e
  · exact entry_4_8_e
  · exact entry_4_9_e
  · exact entry_4_10_e
  · exact entry_4_11_e
  · exact entry_4_12_e
  · exact entry_4_13_e
  · exact entry_4_14_e
  · exact entry_4_15_e
  · exact entry_4_16_e
  · exact entry_4_17_e
  · exact entry_4_18_e
  · exact entry_4_19_e
  · exact entry_4_20_e
  · exact entry_4_21_e
  · exact entry_4_22_e
  · exact entry_4_23_e
  · exact entry_4_24_e
  · exact entry_4_25_e
  · exact entry_4_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow4_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow4_e_oai
