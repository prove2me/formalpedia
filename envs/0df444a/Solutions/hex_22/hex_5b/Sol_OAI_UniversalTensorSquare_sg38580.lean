-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg38580
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T16:27:01.441981+00:00
-- url     : https://prove2.me/submissions/a8515b8c-0da3-424d-9020-326c91d7cf11

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5d.hex_36.Thm_OAI_UniversalTensorSquare_sg17464
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes95
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 95. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg38580_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,7,4,4,4,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20508 sg17464

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg38580_oai := @OAI.UniversalTensorSquare.sg38580_oai
