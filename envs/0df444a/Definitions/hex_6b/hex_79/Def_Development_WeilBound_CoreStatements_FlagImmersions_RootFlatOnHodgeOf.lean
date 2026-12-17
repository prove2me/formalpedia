-- Prove2me | Definitions.hex_6b.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootFlatOnHodgeOf
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_RootFlatOnHodgeOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:29:36.529486+00:00
-- url     : https://prove2.me/theorems/6b797401-be57-5e57-bc56-3383d4bd271e
-- title:
--   Root Flat On Hodge Of
-- statement:
--   Definitions and structural lemmas for Root Flat On Hodge Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootFlatOnHodgeOf.lean

import Definitions.hex_a3.hex_4d.Def_Development_WeilBound_CoreStatements_FlagImmersions_TauInInjective
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_0d.hex_13.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NearRecordOfValue
import Definitions.hex_ed.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSystemSplitFibresStatement
import Definitions.hex_ac.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatHermRootLineDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
namespace RootFieldNumerics.RF
end RootFieldNumerics.RF


