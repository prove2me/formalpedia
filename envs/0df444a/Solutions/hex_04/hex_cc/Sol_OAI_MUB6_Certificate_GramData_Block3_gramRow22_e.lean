-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow22_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:43.373918+00:00
-- url     : https://prove2.me/submissions/6c7b3330-4e90-44f1-a8aa-eb28e4098001

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_e0.hex_0e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_0_e
import Theorems.hex_33.hex_69.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_1_e
import Theorems.hex_2b.hex_cd.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_2_e
import Theorems.hex_91.hex_7c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_3_e
import Theorems.hex_05.hex_a6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_4_e
import Theorems.hex_01.hex_9a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_5_e
import Theorems.hex_19.hex_0b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_6_e
import Theorems.hex_9e.hex_e3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_7_e
import Theorems.hex_a3.hex_da.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_8_e
import Theorems.hex_a4.hex_ad.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_9_e
import Theorems.hex_49.hex_9c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_10_e
import Theorems.hex_88.hex_69.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_11_e
import Theorems.hex_3e.hex_91.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_12_e
import Theorems.hex_e1.hex_40.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_13_e
import Theorems.hex_ec.hex_0f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_14_e
import Theorems.hex_e7.hex_0e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_15_e
import Theorems.hex_dc.hex_2c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_16_e
import Theorems.hex_11.hex_15.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_17_e
import Theorems.hex_ca.hex_9c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_18_e
import Theorems.hex_f6.hex_be.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_19_e
import Theorems.hex_72.hex_fd.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_20_e
import Theorems.hex_28.hex_45.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_21_e
import Theorems.hex_52.hex_16.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_22_e
import Theorems.hex_af.hex_3c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_23_e
import Theorems.hex_7e.hex_35.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_24_e
import Theorems.hex_ca.hex_ad.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_25_e
import Theorems.hex_26.hex_15.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_22_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow22_e_oai : ∀ j : Fin 27, Z 22 j =
    ∑ k, lowerUnit entries k 22 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_22_0_e
  · exact entry_22_1_e
  · exact entry_22_2_e
  · exact entry_22_3_e
  · exact entry_22_4_e
  · exact entry_22_5_e
  · exact entry_22_6_e
  · exact entry_22_7_e
  · exact entry_22_8_e
  · exact entry_22_9_e
  · exact entry_22_10_e
  · exact entry_22_11_e
  · exact entry_22_12_e
  · exact entry_22_13_e
  · exact entry_22_14_e
  · exact entry_22_15_e
  · exact entry_22_16_e
  · exact entry_22_17_e
  · exact entry_22_18_e
  · exact entry_22_19_e
  · exact entry_22_20_e
  · exact entry_22_21_e
  · exact entry_22_22_e
  · exact entry_22_23_e
  · exact entry_22_24_e
  · exact entry_22_25_e
  · exact entry_22_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow22_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow22_e_oai
