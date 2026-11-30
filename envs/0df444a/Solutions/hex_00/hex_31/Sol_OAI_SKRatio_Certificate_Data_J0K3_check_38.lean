-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J0K3.check_38
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-30T22:38:28.946983+00:00
-- url     : https://prove2.me/submissions/3d3d3ce6-2e9d-4acc-8763-bbfdc9d40179

import Mathlib
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ0K3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J0K3

lemma check_38_oai : expression.check (-10+(38:ℚ)*(5*(1/10))) (1/10) 5 (blocks 38) = true := by decide +kernel

end SKRatio.Certificate.Data.J0K3

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J0K3.check_38_oai := @OAI.SKRatio.Certificate.Data.J0K3.check_38_oai
