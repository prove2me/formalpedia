-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg942
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T22:51:53.976227+00:00
-- url     : https://prove2.me/submissions/d3a49317-e22e-4c4a-b038-4c1756fcea6c

import Mathlib
import Definitions.hex_3a.hex_91.Def_OAIQ259US002
import Definitions.hex_39.hex_f4.Def_OAIQ259US003
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_fc.hex_ad.Thm_OAI_UniversalTensorSquare_rowSquare_compact

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLeaves5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Leaves 5. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sgCert942 : solveCompact 10 (.full [6,4]) (.full [4,3,1,1,1]) (.full [4,3,1,1,1])
    (certificateEdges [4,3,1,1,1] [4,3,1,1,1] [6,4] (Equiv.refl (Fin 10)) sgB942 sgT942) sgFlag942 = 2 := by
  decide +kernel

lemma sg942_oai : RowSquare [5,2,2,1] [2,2,2,2,1,1] := by
  apply rowSquare_compact (n := 10) (cs := [4,3,1,1,1]) (ts := [6,4])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl sgB942 sgT942 sgFlag942
  change solveCompact 10 (.full [6,4]) (.full [4,3,1,1,1]) (.full [4,3,1,1,1])
    (certificateEdges [4,3,1,1,1] [4,3,1,1,1] [6,4] (Equiv.refl (Fin 10)) sgB942 sgT942) sgFlag942 ≠ 0
  rw [sgCert942]
  norm_num

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg942_oai := @OAI.UniversalTensorSquare.sg942_oai
