-- Prove2me | Definitions.hex_27.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDoubleIntegralIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDoubleIntegralIdentity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:57.609522+00:00
-- url     : https://prove2.me/theorems/27befd16-d272-59e7-8111-ad1e9f9bd07e
-- title:
--   Local Double Integral Identity
-- statement:
--   Definitions and structural lemmas for Local Double Integral Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDoubleIntegralIdentity.lean

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_2f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHoldsStatement
import Definitions.hex_6d.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegionStatement
import Definitions.hex_3f.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBoundStatement
import Definitions.hex_d4.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerIwasawaGrowthBoundStatement
import Definitions.hex_cd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThresholdStatement
import Definitions.hex_0e.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaSumMeasureEstimateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
namespace GlobalTheory.CompanionTheory.LFGInt2
end GlobalTheory.CompanionTheory.LFGInt2


