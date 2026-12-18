-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_partition_32_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:17:16.565874+00:00
-- url     : https://prove2.me/submissions/997c3956-d3f3-419e-af96-643f1ae3f0ba

import Mathlib
import Definitions.hex_e3.hex_f2.Def_OAIQ229C015
import Definitions.hex_a4.hex_22.Def_OAIQ229C021

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

attribute [-instance] _root_.OAI.CoarseAssembly.baseUnionDecidableEq _root_.OAI.CoarseAssembly.vertexUnionDecidableEq _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : normalize matLe residualRow32 = normalize matLe rowBuckets32.flatten := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
