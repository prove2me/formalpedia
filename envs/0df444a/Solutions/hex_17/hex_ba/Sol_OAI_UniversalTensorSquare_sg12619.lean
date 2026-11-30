-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg12619
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:48:27.768139+00:00
-- url     : https://prove2.me/submissions/94e0d104-526b-4e5d-94aa-9d44c0109a76

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ab.hex_69.Thm_OAI_UniversalTensorSquare_sg4167
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes30
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 30. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg12619_oai : RowSquare [7,5,3,2,1,1,1,1,1,1,1,1] [4,3,3,3,3,3,3,3] := by
  exact rowSquare_join (by decide) sg587 sg4167

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg12619_oai := @OAI.UniversalTensorSquare.sg12619_oai
