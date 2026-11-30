-- Prove2me | solution 1 for OAI.UniversalTensorSquare.smallSupport13_12
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T00:06:50.556772+00:00
-- url     : https://prove2.me/submissions/9fac374b-1f5c-4193-83c7-226ce886e442

import Mathlib
import Definitions.hex_39.hex_f4.Def_OAIQ259US003
import Definitions.hex_7d.hex_31.Def_OAIQ259US004
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_68.hex_b6.Def_OAIQ259US014
import Theorems.hex_ec.hex_12.Thm_OAI_UniversalTensorSquare_rowSquare_choices

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_SmallContracts13_3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small Contracts 13 3. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma smallCert13_12 : solveChoices smallChoices13_12 (.full [5,2,1,1,1,1,1,1]) (.full [4,4,3,2]) (.full [4,4,3,2])
    (certificateEdges [4,4,3,2] [4,4,3,2] [5,2,1,1,1,1,1,1] (Equiv.refl (Fin 13)) smallB13_12 smallT13_12) smallFlag13_12 = -6 := by
  decide +kernel

lemma smallSupport13_12_oai : RowSquare [4,4,3,2] [8,2,1,1,1] := by
  apply rowSquare_choices (n := 13) (cs := [4,4,3,2]) (ts := [5,2,1,1,1,1,1,1])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl smallB13_12 smallT13_12 smallFlag13_12 smallChoices13_12
  change solveChoices smallChoices13_12 (.full [5,2,1,1,1,1,1,1]) (.full [4,4,3,2]) (.full [4,4,3,2])
    (certificateEdges [4,4,3,2] [4,4,3,2] [5,2,1,1,1,1,1,1] (Equiv.refl (Fin 13)) smallB13_12 smallT13_12) smallFlag13_12 ≠ 0
  rw [smallCert13_12]
  norm_num

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.smallSupport13_12_oai := @OAI.UniversalTensorSquare.smallSupport13_12_oai
