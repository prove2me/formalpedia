-- Prove2me | solution 1 for OAI.Laughlin.Certificate.yRow_5_1_1_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-28T20:54:59.577487+00:00
-- url     : https://prove2.me/submissions/19efb4d6-2e26-4dab-aad7-fc0a489ec287

import Mathlib
import Definitions.hex_fc.hex_4f.Def_OAIQ047L000

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_Row05
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem yRow_5_1_1_1_oai : yRow 5 1 1 (rows[1]!) = (117686364357605208465 / 939524096 : ℚ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.yRow_5_1_1_1_oai := @OAI.Laughlin.Certificate.yRow_5_1_1_1_oai
