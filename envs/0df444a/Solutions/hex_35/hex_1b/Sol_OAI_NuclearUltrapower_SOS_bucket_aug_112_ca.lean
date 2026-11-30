-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.bucket_aug_112_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T06:11:11.194791+00:00
-- url     : https://prove2.me/submissions/131adf97-354b-43cc-99e7-a79315fa0a71

import Mathlib
import Definitions.hex_4f.hex_c0.Def_OAIQ229C027

section
-- module Solutions.Q229_CA.NuclearUltrapower_SOSResidual
attribute [-instance] _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem bucket_aug_112_ca_oai : ((residualBucket 112).map Prod.snd).sum = 172007040 := by decide +kernel
end NuclearUltrapower.SOS
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.bucket_aug_112_ca_oai := @OAI.NuclearUltrapower.SOS.bucket_aug_112_ca_oai
