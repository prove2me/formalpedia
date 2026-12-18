-- Prove2me | Definitions.hex_a2.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeepStROfVolume
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeepStROfVolume
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:46.865666+00:00
-- url     : https://prove2.me/theorems/a2e9b295-2516-530d-a6a6-e8c350fdc473
-- title:
--   Deep St ROf Volume
-- statement:
--   Definitions and structural lemmas for Deep St ROf Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DeepStROfVolume.lean

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_c3.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsIntIffOfNatural
import Definitions.hex_5e.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FieldOfDatumAbelian
import Definitions.hex_1a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianCmCompLawsBoundStatement
import Definitions.hex_a1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodDatumParametersStatement
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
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
namespace GlobalTheory.CompanionTheory.Ar.Plug
end GlobalTheory.CompanionTheory.Ar.Plug


