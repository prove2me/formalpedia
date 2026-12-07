-- Prove2me | Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:20.561217+00:00
-- url     : https://prove2.me/theorems/4a806c39-7def-5b55-8611-025d86893bf1
-- title:
--   Lintegral Kernel Uniform Bound
-- statement:
--   Definitions and structural lemmas for Lintegral Kernel Uniform Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
namespace GlobalTheory.CompanionTheory.MajC.KernInt
def prof (s T r : ℝ) : ℝ := r * ((r ^ 2)⁻¹ * min ((r / T) ^ s) ((T / r) ^ s))
end GlobalTheory.CompanionTheory.MajC.KernInt


