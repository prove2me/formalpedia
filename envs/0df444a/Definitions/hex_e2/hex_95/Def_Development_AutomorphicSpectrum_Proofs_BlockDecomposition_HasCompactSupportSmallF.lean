-- Prove2me | Definitions.hex_e2.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportSmallF
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportSmallF
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:11.166522+00:00
-- url     : https://prove2.me/theorems/e295b627-9c0c-5dff-a56b-fadf8c40d4c6
-- title:
--   Has Compact Support Small F
-- statement:
--   Definitions and structural lemmas for Has Compact Support Small F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
noncomputable section
namespace GlobalTheory.CompanionTheory.TestBump
variable {ι : Type} [Fintype ι]
def nsq (y : ι → ℂ) : ℝ := ∑ j, ‖y j‖ ^ 2
def radial : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
def angular {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (1 : ℝ) :=
  ⟨δ / 2, δ, by positivity, by linarith⟩
def bigF (i₀ : ι) {δ : ℝ} (hδ : 0 < δ) (y : ι → ℂ) : ℝ :=
  radial (nsq y) * angular hδ (‖y i₀‖ ^ 2 / nsq y)
def smallF (t : ℂ) : ℝ := radial (‖t‖ ^ 2)
end GlobalTheory.CompanionTheory.TestBump


