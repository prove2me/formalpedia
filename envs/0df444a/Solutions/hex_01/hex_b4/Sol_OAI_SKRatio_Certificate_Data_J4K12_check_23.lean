-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J4K12.check_23
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T00:16:03.099394+00:00
-- url     : https://prove2.me/submissions/793ff2b7-b402-4de9-b055-e1b5411fae1c

import Mathlib
import Definitions.hex_03.hex_61.Def_OAIQ024S012
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ4K12
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J4K12

lemma check_23_oai : expression.check (-10+(23:ℚ)*(10*(1/20))) (1/20) 10 (blocks 23) = true := by decide +kernel

end SKRatio.Certificate.Data.J4K12

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J4K12.check_23_oai := @OAI.SKRatio.Certificate.Data.J4K12.check_23_oai
