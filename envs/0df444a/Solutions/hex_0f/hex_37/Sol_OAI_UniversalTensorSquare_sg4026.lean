-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg4026
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T15:18:08.561208+00:00
-- url     : https://prove2.me/submissions/d57ec22f-01bf-4229-9cf0-6583f4b9e844

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_1e.hex_3d.Thm_OAI_UniversalTensorSquare_sg891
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

lemma sg4026_oai : RowSquare [6,3,2,1,1,1,1,1] [3,3,3,3,2,2] := by
  exact rowSquare_join (by decide) sg74 sg891

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg4026_oai := @OAI.UniversalTensorSquare.sg4026_oai
