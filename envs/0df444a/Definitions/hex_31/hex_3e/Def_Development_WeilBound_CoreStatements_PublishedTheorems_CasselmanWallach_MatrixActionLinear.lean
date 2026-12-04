-- Prove2me | Definitions.hex_31.hex_3e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_MatrixActionLinear
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_MatrixActionLinear
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:32.605152+00:00
-- url     : https://prove2.me/theorems/313ec39c-2808-5293-a087-0a69ea271c4a
-- title:
--   Matrix Action Linear
-- statement:
--   Definitions and structural lemmas for Matrix Action Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/MatrixActionLinear.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary IsKStableSub adjSign)
open scoped InnerProductSpace
namespace PositivityTheory.CW.CasimirNonnegativeSymmetric
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}
end PositivityTheory.CW.CasimirNonnegativeSymmetric
namespace PositivityTheory.CW
end PositivityTheory.CW


