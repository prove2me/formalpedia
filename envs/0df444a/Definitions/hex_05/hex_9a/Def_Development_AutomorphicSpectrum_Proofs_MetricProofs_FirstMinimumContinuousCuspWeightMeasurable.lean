-- Prove2me | Definitions.hex_05.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurable
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:12:04.943239+00:00
-- url     : https://prove2.me/theorems/059a2ddc-0a18-5867-b6b2-492a441097cd
-- title:
--   First Minimum Continuous Cusp Weight Measurable
-- statement:
--   Definitions and structural lemmas for First Minimum Continuous Cusp Weight Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FirstMinimumContinuousCuspWeightMeasurable.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_2a.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightInvariantUnderIsometryStatement
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_0d.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamilyStatement
import Definitions.hex_35.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousFirstMinimumFamilyStatement
import Definitions.hex_5d.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousCuspNormFamilyStatement
import Definitions.hex_48.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasurableCuspWeightFamilyStatement
import Definitions.hex_7f.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
namespace GlobalTheory.CompanionTheory.Ar.Cusp.FamilyMeas
end GlobalTheory.CompanionTheory.Ar.Cusp.FamilyMeas


