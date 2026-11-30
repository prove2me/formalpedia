-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow11_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:37.068983+00:00
-- url     : https://prove2.me/submissions/eb9297ae-18d0-4a44-96ff-555545847f5e

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_62.hex_81.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_0_e
import Theorems.hex_08.hex_e0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_1_e
import Theorems.hex_4e.hex_a4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_2_e
import Theorems.hex_62.hex_4a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_3_e
import Theorems.hex_77.hex_5a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_4_e
import Theorems.hex_b1.hex_a9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_5_e
import Theorems.hex_5b.hex_c4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_6_e
import Theorems.hex_b2.hex_6b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_7_e
import Theorems.hex_e7.hex_04.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_8_e
import Theorems.hex_98.hex_a7.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_9_e
import Theorems.hex_dd.hex_14.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_10_e
import Theorems.hex_88.hex_61.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_11_e
import Theorems.hex_dd.hex_0b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_12_e
import Theorems.hex_e5.hex_bf.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_13_e
import Theorems.hex_25.hex_1b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_14_e
import Theorems.hex_fb.hex_ae.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_15_e
import Theorems.hex_3d.hex_11.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_16_e
import Theorems.hex_65.hex_55.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_17_e
import Theorems.hex_49.hex_ea.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_18_e
import Theorems.hex_9f.hex_91.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_19_e
import Theorems.hex_37.hex_00.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_20_e
import Theorems.hex_fc.hex_4f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_21_e
import Theorems.hex_b1.hex_c4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_22_e
import Theorems.hex_4b.hex_f9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_23_e
import Theorems.hex_1a.hex_dc.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_24_e
import Theorems.hex_c8.hex_e8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_25_e
import Theorems.hex_0b.hex_78.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_11_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow11_e_oai : ∀ j : Fin 27, Z 11 j =
    ∑ k, lowerUnit entries k 11 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_11_0_e
  · exact entry_11_1_e
  · exact entry_11_2_e
  · exact entry_11_3_e
  · exact entry_11_4_e
  · exact entry_11_5_e
  · exact entry_11_6_e
  · exact entry_11_7_e
  · exact entry_11_8_e
  · exact entry_11_9_e
  · exact entry_11_10_e
  · exact entry_11_11_e
  · exact entry_11_12_e
  · exact entry_11_13_e
  · exact entry_11_14_e
  · exact entry_11_15_e
  · exact entry_11_16_e
  · exact entry_11_17_e
  · exact entry_11_18_e
  · exact entry_11_19_e
  · exact entry_11_20_e
  · exact entry_11_21_e
  · exact entry_11_22_e
  · exact entry_11_23_e
  · exact entry_11_24_e
  · exact entry_11_25_e
  · exact entry_11_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow11_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow11_e_oai
