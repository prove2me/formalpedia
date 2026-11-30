-- Prove2me | Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContraction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContraction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:19.997503+00:00
-- url     : https://prove2.me/theorems/c81d80f0-0bda-5d17-91d5-5e79ca440d37
-- title:
--   Dominant Unipotent Contraction
-- statement:
--   Definitions and structural lemmas for Dominant Unipotent Contraction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantUnipotentContraction.lean

import Mathlib
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.DomGLVal
open scoped Pointwise
noncomputable section
namespace GlobalTheory.CompanionTheory.DomUnitary
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {σ : L →+* L}
variable (D : CassData (GU σ n))
end GlobalTheory.CompanionTheory.DomUnitary


