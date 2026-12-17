-- Prove2me | Definitions.hex_a8.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformAllRootOriginBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformAllRootOriginBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:57:08.387087+00:00
-- url     : https://prove2.me/theorems/a8b78034-388b-5759-949b-27f5a3f5cfa8
-- title:
--   Uniform All Root Origin Bound
-- statement:
--   Definitions and structural lemmas for Uniform All Root Origin Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformAllRootOriginBound.lean

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_4f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
import Definitions.hex_22.hex_c3.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_TestMem
import Definitions.hex_f5.hex_7b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AevalRatioForm
import Definitions.hex_d0.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameDegreeBoundStatement
import Definitions.hex_a8.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformLawsRootModelBound
import Definitions.hex_b3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStableStatement
import Definitions.hex_ad.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenValInjPf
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


