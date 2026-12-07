-- Prove2me | solution 1 for GlobalTheory.T.weight_differentiable_logarithmic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:03.937828+00:00
-- url     : https://prove2.me/submissions/4d137539-93c2-4d69-a69a-993ca1fa3d8a

import Mathlib
import Definitions.hex_6f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmic
import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_63.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmicStatement
import Theorems.hex_9d.hex_e7.Thm_GlobalTheory_CompanionTheory_DInt2_dw0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ k : ℕ, 3 ≤ k → ∀ h : M22, 0 < (Matrix.of h).det → DifferentiableAt ℝ (w0 k) h ∧ ∀ X : M22, fderiv ℝ (w0 k) h X = w0 k h * ell k h X := by
  first | exact @GlobalTheory.CompanionTheory.DInt2.dw0 | exact GlobalTheory.CompanionTheory.DInt2.dw0 | (intros; apply GlobalTheory.CompanionTheory.DInt2.dw0 <;> assumption)
end _root_.GlobalTheory.T
