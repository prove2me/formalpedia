-- Prove2me | Definitions.hex_9a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqIntegralSmulLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqIntegralSmulLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:01:23.887743+00:00
-- url     : https://prove2.me/theorems/9ad39a9a-c685-5889-ae98-c36052db9c9b
-- title:
--   Norm Sq Integral Smul Le
-- statement:
--   Definitions and structural lemmas for Norm Sq Integral Smul Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqIntegralSmulLe.lean

import Mathlib
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.CompanionTheory.Godement
section Unitary
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
end Unitary
end GlobalTheory.CompanionTheory.Godement


