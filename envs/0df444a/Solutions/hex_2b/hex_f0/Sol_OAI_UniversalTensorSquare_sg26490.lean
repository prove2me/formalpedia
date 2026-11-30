-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg26490
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:15:39.751205+00:00
-- url     : https://prove2.me/submissions/689d783c-a833-41f5-8fd6-71d557abfdc2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_00.Thm_OAI_UniversalTensorSquare_sg11468
import Theorems.hex_40.hex_66.Thm_OAI_UniversalTensorSquare_sg6954

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes64
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 64. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg26490_oai : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,6,3,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg6954 sg11468

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg26490_oai := @OAI.UniversalTensorSquare.sg26490_oai
