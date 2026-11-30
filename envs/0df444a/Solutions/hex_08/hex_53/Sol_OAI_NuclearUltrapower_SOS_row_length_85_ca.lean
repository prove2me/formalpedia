-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.row_length_85_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T08:57:03.816644+00:00
-- url     : https://prove2.me/submissions/096f41e5-acc8-4839-b323-13169b561cfd

import Mathlib
import Definitions.hex_92.hex_65.Def_OAIQ229C022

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
theorem row_length_85_ca_oai : rowBuckets85.length = 128 := by decide +kernel
end NuclearUltrapower.SOS
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.row_length_85_ca_oai := @OAI.NuclearUltrapower.SOS.row_length_85_ca_oai
