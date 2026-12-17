-- Prove2me | Definitions.hex_f3.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightZeroSectionMembership
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightZeroSectionMembership
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:40:10.640031+00:00
-- url     : https://prove2.me/theorems/f3f5bb6b-83a5-54de-84c3-71c6b7b968c2
-- title:
--   Weight Zero Section Membership
-- statement:
--   Definitions and structural lemmas for Weight Zero Section Membership, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeightZeroSectionMembership.lean

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e1.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactificationCompEquiv
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyKeySecOfFamily
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Plug
end GlobalTheory.CompanionTheory.Ar.Plug


