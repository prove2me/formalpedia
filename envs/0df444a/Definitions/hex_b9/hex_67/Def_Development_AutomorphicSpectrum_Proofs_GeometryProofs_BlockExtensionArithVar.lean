-- Prove2me | Definitions.hex_b9.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockExtensionArithVar
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockExtensionArithVar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T23:00:11.955022+00:00
-- url     : https://prove2.me/theorems/b967030c-8920-506f-a2d8-bd4c1824303c
-- title:
--   Block Extension Arith Var
-- statement:
--   Definitions and structural lemmas for Block Extension Arith Var, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BlockExtensionArithVar.lean

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_78.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncModelEmbeddedLogResolutionStatement
import Definitions.hex_35.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVarStatement
import Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddedResolutionAmpleMetricStatement
import Definitions.hex_56.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraicStatement
import Definitions.hex_fd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace GlobalTheory.CompanionTheory.Ar.Cmp.Good
end GlobalTheory.CompanionTheory.Ar.Cmp.Good


