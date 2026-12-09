-- Prove2me | Definitions.hex_ef.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_NeZeroOne
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_NeZeroOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T18:56:52.501534+00:00
-- url     : https://prove2.me/theorems/ef9fff21-e095-5535-95ad-fa3163471555
-- title:
--   Ne Zero One
-- statement:
--   Definitions and structural lemmas for Ne Zero One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/NeZeroOne.lean

import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace UpperTheory.ConvolutionTheory.Rs
open PositivityTheory.RgJS
variable {W X : Type} {q : W → ℕ} {d : X → ℕ} {A : ∀ x, W → Fin (d x) → ℂ}
end UpperTheory.ConvolutionTheory.Rs


