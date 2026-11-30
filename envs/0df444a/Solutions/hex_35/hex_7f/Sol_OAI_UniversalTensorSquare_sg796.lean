-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg796
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T22:02:19.105296+00:00
-- url     : https://prove2.me/submissions/4fe4c7aa-3b09-4ce1-9e9f-8f404eec993f

import Mathlib
import Definitions.hex_3a.hex_91.Def_OAIQ259US002
import Definitions.hex_39.hex_f4.Def_OAIQ259US003
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_fc.hex_ad.Thm_OAI_UniversalTensorSquare_rowSquare_compact

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLeaves3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Leaves 3. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sgCert796 : solveCompact 10 (.full [5,5]) (.full [3,3,2,2]) (.full [3,3,2,2])
    (certificateEdges [3,3,2,2] [3,3,2,2] [5,5] (Equiv.refl (Fin 10)) sgB796 sgT796) sgFlag796 = 15 := by
  decide +kernel

lemma sg796_oai : RowSquare [3,3,2,2] [2,2,2,2,2] := by
  apply rowSquare_compact (n := 10) (cs := [3,3,2,2]) (ts := [5,5])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl sgB796 sgT796 sgFlag796
  change solveCompact 10 (.full [5,5]) (.full [3,3,2,2]) (.full [3,3,2,2])
    (certificateEdges [3,3,2,2] [3,3,2,2] [5,5] (Equiv.refl (Fin 10)) sgB796 sgT796) sgFlag796 ≠ 0
  rw [sgCert796]
  norm_num

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg796_oai := @OAI.UniversalTensorSquare.sg796_oai
