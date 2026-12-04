-- Prove2me | Definitions.hex_60.hex_b0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SeminormApproximation
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SeminormApproximation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:34:18.470537+00:00
-- url     : https://prove2.me/theorems/60b01556-b0c3-5e40-96f5-abaa645839f9
-- title:
--   Seminorm Approximation
-- statement:
--   Definitions and structural lemmas for Seminorm Approximation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SeminormApproximation.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary adjSign)
namespace PositivityTheory.CW.EigenOrthogonalForm
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}
end PositivityTheory.CW.EigenOrthogonalForm
namespace PositivityTheory.CW
end PositivityTheory.CW


