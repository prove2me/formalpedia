-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg15128
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-14T06:24:13.516127+00:00
-- url     : https://prove2.me/submissions/09211a28-b20b-4065-9f7a-a89977060015

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_0b.Thm_OAI_UniversalTensorSquare_sg2274
import Theorems.hex_85.hex_b2.Thm_OAI_UniversalTensorSquare_sg4377

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes36
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 36. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg15128_oai : RowSquare [6,6,3,2,2,1,1,1,1,1,1,1,1,1,1] [6,6,5,3,3,3,2,1] := by
  exact rowSquare_join (by decide) sg2274 sg4377

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg15128_oai := @OAI.UniversalTensorSquare.sg15128_oai
