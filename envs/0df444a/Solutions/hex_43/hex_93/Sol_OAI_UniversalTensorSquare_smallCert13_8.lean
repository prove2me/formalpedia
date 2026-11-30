-- Prove2me | solution 1 for OAI.UniversalTensorSquare.smallCert13_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T23:59:06.747771+00:00
-- url     : https://prove2.me/submissions/cfce393d-3515-433d-be44-3270d051be71

import Mathlib
import Definitions.hex_39.hex_f4.Def_OAIQ259US003
import Definitions.hex_7d.hex_31.Def_OAIQ259US004
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_82.hex_4a.Def_OAIQ259US020

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_SmallContracts13_2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small Contracts 13 2. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma smallCert13_8_oai : solveChoices smallChoices13_8 (.full [5,3,1,1,1,1,1]) (.full [4,4,3,2]) (.full [4,4,3,2])
    (certificateEdges [4,4,3,2] [4,4,3,2] [5,3,1,1,1,1,1] (Equiv.refl (Fin 13)) smallB13_8 smallT13_8) smallFlag13_8 = 8 := by
  decide +kernel

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.smallCert13_8_oai := @OAI.UniversalTensorSquare.smallCert13_8_oai
