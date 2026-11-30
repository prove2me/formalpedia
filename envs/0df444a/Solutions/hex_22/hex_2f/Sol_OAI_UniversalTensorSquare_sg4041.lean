-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg4041
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T15:28:25.642485+00:00
-- url     : https://prove2.me/submissions/50a72685-44e1-49f0-8c53-c20913afa778

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_c2.hex_4c.Thm_OAI_UniversalTensorSquare_sg759

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 8. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg4041_oai : RowSquare [6,3,3,3,1] [4,4,3,3,2] := by
  exact rowSquare_join (by decide) sg67 sg759

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg4041_oai := @OAI.UniversalTensorSquare.sg4041_oai
