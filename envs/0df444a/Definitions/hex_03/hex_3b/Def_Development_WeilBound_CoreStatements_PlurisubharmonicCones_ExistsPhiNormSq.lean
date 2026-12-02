-- Prove2me | Definitions.hex_03.hex_3b.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPhiNormSq
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPhiNormSq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:11:39.566282+00:00
-- url     : https://prove2.me/theorems/033b973e-e9f4-510d-8e17-36308fe2816b
-- title:
--   Exists Phi Norm Sq
-- statement:
--   Definitions and structural lemmas for Exists Phi Norm Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPhiNormSq.lean

import Mathlib
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodDecompositionNearBoundary
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LevelTowerAlt
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
end LevelTowerAlt


