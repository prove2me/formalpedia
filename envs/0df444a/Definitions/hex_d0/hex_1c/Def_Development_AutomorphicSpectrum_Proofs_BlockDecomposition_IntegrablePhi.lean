-- Prove2me | Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:50.986622+00:00
-- url     : https://prove2.me/theorems/d01c7365-efca-5bd4-aaff-539735528e0a
-- title:
--   Integrable Phi
-- statement:
--   Definitions and structural lemmas for Integrable Phi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePhi.lean

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace GlobalTheory.CompanionTheory.PerUInt
def phi (x : ℝ) : ℝ := ((1 + |x|) ^ 2)⁻¹
def gk (k : ℕ) (σ Y : ℝ) : ℝ :=
  if 0 < Y then Y ^ ((k : ℝ) - 1 - σ) * Real.exp (-(2 * Real.pi * Y)) else 0
end GlobalTheory.CompanionTheory.PerUInt


