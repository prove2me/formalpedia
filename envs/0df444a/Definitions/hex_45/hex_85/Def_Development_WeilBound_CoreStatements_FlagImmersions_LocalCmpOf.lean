-- Prove2me | Definitions.hex_45.hex_85.Def_Development_WeilBound_CoreStatements_FlagImmersions_LocalCmpOf
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_LocalCmpOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T23:37:38.132802+00:00
-- url     : https://prove2.me/theorems/4585dccc-5079-49d4-adc2-05f839d09659
-- title:
--   Local Cmp Of
-- statement:
--   Definitions and structural lemmas for Local Cmp Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/LocalCmpOf.lean

import Definitions.hex_b6.hex_ff.Def_Development_WeilBound_CoreStatements_FlagImmersions_LogDetBounds
import Definitions.hex_3d.hex_ed.Def_Development_WeilBound_CoreStatements_FlagImmersions_FrameOfMatrix
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoords
import Definitions.hex_8c.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
namespace RootFieldNumerics.RF
open Loc
end RootFieldNumerics.RF


