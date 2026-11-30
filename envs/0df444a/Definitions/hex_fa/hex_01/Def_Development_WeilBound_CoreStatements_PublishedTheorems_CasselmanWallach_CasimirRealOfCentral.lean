-- Prove2me | Definitions.hex_fa.hex_01.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasimirRealOfCentral
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasimirRealOfCentral
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T22:33:45.266488+00:00
-- url     : https://prove2.me/theorems/fa01b6b4-83b4-4d9f-bce9-2fc10eb79505
-- title:
--   Casimir Real Of Central
-- statement:
--   Definitions and structural lemmas for Casimir Real Of Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasimirRealOfCentral.lean

import Definitions.hex_b1.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_FunctionalCalculusLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.CW
namespace CasimirRealScalar
variable {n : ℕ}
end CasimirRealScalar
end PositivityTheory.CW
end


