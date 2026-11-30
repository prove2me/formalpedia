-- Prove2me | solution 1 for GlobalTheory.T.cosh_transform_convolution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:09.358277+00:00
-- url     : https://prove2.me/submissions/4f2d2da7-810c-47ce-a413-fe3483d1968a

import Mathlib
import Definitions.hex_23.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformConvolution
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d8.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformConvolutionStatement
import Theorems.hex_09.hex_e6.Thm_GlobalTheory_CompanionTheory_WaveMult_CoshMul_coshT_mul_coshT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g g' : ℝ → ℝ) (T T' : ℝ) (c : ℂ), IsBump g T → IsBump g' T' → coshT g c * coshT g' c = coshT (gconv g g') c := by
  first | exact @GlobalTheory.CompanionTheory.WaveMult.CoshMul.coshT_mul_coshT | exact GlobalTheory.CompanionTheory.WaveMult.CoshMul.coshT_mul_coshT | (intros; apply GlobalTheory.CompanionTheory.WaveMult.CoshMul.coshT_mul_coshT <;> assumption)
end _root_.GlobalTheory.T
