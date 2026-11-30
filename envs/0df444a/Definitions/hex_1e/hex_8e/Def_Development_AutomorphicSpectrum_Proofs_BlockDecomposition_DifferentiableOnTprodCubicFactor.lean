-- Prove2me | Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:12:56.736828+00:00
-- url     : https://prove2.me/theorems/1e8ec43f-2ac8-49eb-a8cf-596e1594b5d7
-- title:
--   Differentiable On Tprod Cubic Factor
-- statement:
--   Definitions and structural lemmas for Differentiable On Tprod Cubic Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.EulerThree
noncomputable def cubicFactor (p : ℕ) (a b c s : ℂ) : ℂ :=
  (1 - a * (p : ℂ) ^ (-s))⁻¹ * (1 - b * (p : ℂ) ^ (-s))⁻¹ * (1 - c * (p : ℂ) ^ (-s))⁻¹
variable {ι : Type*} {p : ι → ℕ} {a b c : ι → ℂ}
end GlobalTheory.CompanionTheory.EulerThree


