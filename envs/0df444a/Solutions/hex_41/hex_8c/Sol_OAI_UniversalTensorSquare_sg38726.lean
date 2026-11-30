-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg38726
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T16:43:42.154902+00:00
-- url     : https://prove2.me/submissions/d8b6ff4a-9f0a-48bd-9625-65a47f4407d0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_26.Thm_OAI_UniversalTensorSquare_sg17474
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507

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

lemma sg38726_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,7,5,2,2,2,2,2,1] := by
  exact rowSquare_join (by decide) sg20507 sg17474

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg38726_oai := @OAI.UniversalTensorSquare.sg38726_oai
