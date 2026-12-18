-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_partition_16_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:02:02.432883+00:00
-- url     : https://prove2.me/submissions/aa3d803a-8b84-4df7-a6f5-6d16d56073d9

import Mathlib
import Definitions.hex_e3.hex_c1.Def_OAIQ229C013
import Definitions.hex_e3.hex_f2.Def_OAIQ229C015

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
theorem _root_.solution : normalize matLe residualRow16 = normalize matLe rowBuckets16.flatten := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
