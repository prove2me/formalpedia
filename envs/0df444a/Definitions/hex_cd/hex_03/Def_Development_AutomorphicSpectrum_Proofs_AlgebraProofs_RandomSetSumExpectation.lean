-- Prove2me | Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:48:20.846242+00:00
-- url     : https://prove2.me/theorems/cd03ff36-ff58-5ff6-82bf-f8f51122bbd2
-- title:
--   Random Set Sum Expectation
-- statement:
--   Definitions and structural lemmas for Random Set Sum Expectation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
noncomputable def lay (x : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' l : ℕ, if ((l : ℝ≥0∞) + 1) < x then (1 : ℝ≥0∞) else 0
noncomputable def dy (k : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ := (2 ^ k : ℝ≥0∞)⁻¹ * lay (2 ^ k * x)
end GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake


