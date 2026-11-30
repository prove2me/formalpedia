-- Prove2me | Definitions.hex_4b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelNefFibres
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelNefFibres
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:12:01.290234+00:00
-- url     : https://prove2.me/theorems/4b932bb7-2f72-593b-a70a-53cb770b53bb
-- title:
--   Root Model Nef Fibres
-- statement:
--   Definitions and structural lemmas for Root Model Nef Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootModelNefFibres.lean

import Mathlib
import Definitions.hex_98.hex_01.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExists
import Definitions.hex_11.hex_0d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagStatement
import Definitions.hex_6a.hex_91.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagHodgeStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_88.hex_68.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootModelNefFibresBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
namespace GlobalTheory.CompanionTheory.Ar.Top
end GlobalTheory.CompanionTheory.Ar.Top


