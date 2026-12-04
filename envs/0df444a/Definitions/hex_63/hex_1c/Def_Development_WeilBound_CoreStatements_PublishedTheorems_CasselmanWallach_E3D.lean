-- Prove2me | Definitions.hex_63.hex_1c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_E3D
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_E3D
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:02:18.851597+00:00
-- url     : https://prove2.me/theorems/631c1cf9-81ea-5dca-a286-3e2ece5dc1e3
-- title:
--   E3 D
-- statement:
--   Definitions and structural lemmas for E3 D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/E3D.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped InnerProductSpace
namespace PositivityTheory.CW
end PositivityTheory.CW
end


