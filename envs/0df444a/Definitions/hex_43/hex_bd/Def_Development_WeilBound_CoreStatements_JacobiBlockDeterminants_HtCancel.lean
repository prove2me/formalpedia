-- Prove2me | Definitions.hex_43.hex_bd.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_HtCancel
-- name    : Development_WeilBound_CoreStatements_JacobiBlockDeterminants_HtCancel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:08:10.848656+00:00
-- url     : https://prove2.me/theorems/43bd0677-6ded-5681-975d-592b8b1191a3
-- title:
--   Ht Cancel
-- statement:
--   Definitions and structural lemmas for Ht Cancel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/HtCancel.lean

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_78.hex_ad.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HodgeCompactPullback
import Definitions.hex_26.hex_13.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HcptPullK
noncomputable section
namespace HeightCancellation
end HeightCancellation


