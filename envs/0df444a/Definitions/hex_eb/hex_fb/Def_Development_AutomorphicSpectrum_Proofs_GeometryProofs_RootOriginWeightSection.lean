-- Prove2me | Definitions.hex_eb.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginWeightSection
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginWeightSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:36:39.518179+00:00
-- url     : https://prove2.me/theorems/ebfb610a-27f6-5767-a67c-2ebe454ce511
-- title:
--   Root Origin Weight Section
-- statement:
--   Definitions and structural lemmas for Root Origin Weight Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginWeightSection.lean

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_85.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginPointCompare
import Definitions.hex_20.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparison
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
namespace GlobalTheory.CompanionTheory.Ar.VsReg
end GlobalTheory.CompanionTheory.Ar.VsReg


