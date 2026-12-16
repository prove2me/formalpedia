-- Prove2me | Definitions.hex_9b.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeSum
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:36:37.390853+00:00
-- url     : https://prove2.me/theorems/9b758cb4-0cbc-52d4-8b33-5bb603279675
-- title:
--   Cusp Volume Sum
-- statement:
--   Definitions and structural lemmas for Cusp Volume Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspVolumeSum.lean

import Mathlib
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_6f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSetStatement
import Definitions.hex_34.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLeftStatement
import Definitions.hex_da.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeRightStatement
import Definitions.hex_c7.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeMiddleStatement
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory
namespace GlobalTheory.CompanionTheory.Ar.Cusp
namespace TopMean
end TopMean
end GlobalTheory.CompanionTheory.Ar.Cusp


