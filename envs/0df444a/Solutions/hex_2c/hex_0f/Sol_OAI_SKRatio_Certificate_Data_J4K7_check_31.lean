-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J4K7.check_31
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T00:37:49.276329+00:00
-- url     : https://prove2.me/submissions/7a96c002-9104-4281-8de1-09174c445853

import Mathlib
import Definitions.hex_8e.hex_8e.Def_OAIQ024S013
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ4K7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J4K7

lemma check_31_oai : expression.check (-10+(31:ℚ)*(5*(1/10))) (1/10) 5 (blocks 31) = true := by decide +kernel

end SKRatio.Certificate.Data.J4K7

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J4K7.check_31_oai := @OAI.SKRatio.Certificate.Data.J4K7.check_31_oai
