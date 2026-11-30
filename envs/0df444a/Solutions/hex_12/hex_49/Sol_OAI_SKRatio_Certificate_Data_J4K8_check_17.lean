-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J4K8.check_17
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T00:45:48.120423+00:00
-- url     : https://prove2.me/submissions/d5f4b864-6a60-40af-aeee-e78ebae5055e

import Mathlib
import Definitions.hex_8e.hex_8e.Def_OAIQ024S013
import Definitions.hex_44.hex_81.Def_OAIQ024S014
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ4K8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J4K8

lemma check_17_oai : expression.check (-10+(17:ℚ)*(10*(1/20))) (1/20) 10 (blocks 17) = true := by decide +kernel

end SKRatio.Certificate.Data.J4K8

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J4K8.check_17_oai := @OAI.SKRatio.Certificate.Data.J4K8.check_17_oai
