-- Prove2me | Definitions.hex_b2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:11:18.90128+00:00
-- url     : https://prove2.me/theorems/b224a670-ab5a-5281-92ca-627d418bacca
-- title:
--   Riemann Form Lower Bound Near Cusp
-- statement:
--   Definitions and structural lemmas for Riemann Form Lower Bound Near Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RiemannFormLowerBoundNearCusp.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ULog
end GlobalTheory.CompanionTheory.Ar.Cusp.ULog
namespace GlobalTheory.CompanionTheory.Ar.Cusp
end GlobalTheory.CompanionTheory.Ar.Cusp


