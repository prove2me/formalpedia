-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.entry_14_16_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T08:59:54.787834+00:00
-- url     : https://prove2.me/submissions/fe9e902f-7536-495d-9af8-57ef01036de7

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramData_Block3Check16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem entry_14_16_e_oai : Z 14 16 =
    ∑ k : Fin 27, lowerUnit entries k 14 * D k * lowerUnit entries k 16 := by
  decide +kernel

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.entry_14_16_e_oai := @OAI.MUB6.Certificate.GramData.Block3.entry_14_16_e_oai
