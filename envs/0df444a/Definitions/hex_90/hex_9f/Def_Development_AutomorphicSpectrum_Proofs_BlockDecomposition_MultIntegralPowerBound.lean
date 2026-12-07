-- Prove2me | Definitions.hex_90.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultIntegralPowerBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultIntegralPowerBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:09.779483+00:00
-- url     : https://prove2.me/theorems/909feafa-3250-5391-b1d5-a788b26b028f
-- title:
--   Mult Integral Power Bound
-- statement:
--   Definitions and structural lemmas for Mult Integral Power Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultIntegralPowerBound.lean

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
namespace GlobalTheory.CompanionTheory.PowerKernel
noncomputable def dens (σ : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  |y|⁻¹ * (|y| ^ (σ - 1) / (1 + |y⁻¹| * 1) ^ N)
end GlobalTheory.CompanionTheory.PowerKernel


