-- Prove2me | Definitions.hex_c9.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitivePointwiseBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitivePointwiseBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:01.935633+00:00
-- url     : https://prove2.me/theorems/c9714630-7920-5d1a-8097-7fc806bc6323
-- title:
--   Primitive Pointwise Bound
-- statement:
--   Definitions and structural lemmas for Primitive Pointwise Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitivePointwiseBound.lean

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex
open Ad3 Ad3.LR Ad3.LR.C
namespace GlobalTheory.CompanionTheory.SecTorus
def sc (c : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' (Matrix.diagonal ![c, 1])
def rc (c : ℝ) : M22 →ₗ[ℝ] M22 := LinearMap.pi fun i => (sc c).comp (LinearMap.proj i)
end GlobalTheory.CompanionTheory.SecTorus


