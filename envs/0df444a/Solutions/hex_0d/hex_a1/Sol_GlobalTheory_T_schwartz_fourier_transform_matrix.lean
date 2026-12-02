-- Prove2me | solution 1 for GlobalTheory.T.schwartz_fourier_transform_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T15:40:40.773151+00:00
-- url     : https://prove2.me/submissions/cd8e9335-af64-4c4b-bf07-806108ddb0a7

import Mathlib
import Definitions.hex_30.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrix
import Mathlib
import Definitions.hex_07.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrixStatement
import Theorems.hex_e0.hex_f3.Thm_GlobalTheory_CompanionTheory_FourierMatrix_exists_schwartz_trace_transform


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (m n : ℕ) (C s : ℂ), s ≠ 0 → ∀ φ : SchwartzMap (Fin m → Fin n → ℂ) ℂ, ∃ ψ : SchwartzMap (Fin m → Fin n → ℂ) ℂ, ⇑ψ = fun u => C * ∫ v : Fin m → Fin n → ℂ, Complex.exp (2 * Real.pi * Complex.I * ((s * Matrix.trace ((Matrix.of u)ᴴ * Matrix.of v)).re : ℂ)) * φ v := by
  first | exact @GlobalTheory.CompanionTheory.FourierMatrix.exists_schwartz_trace_transform | exact GlobalTheory.CompanionTheory.FourierMatrix.exists_schwartz_trace_transform | (intros; apply GlobalTheory.CompanionTheory.FourierMatrix.exists_schwartz_trace_transform <;> assumption)
end _root_.GlobalTheory.T
