-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FourierMatrix.traceForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:32.283427+00:00
-- url     : https://prove2.me/submissions/ed378d1c-7c16-431e-91e1-7f383cffa5ad

import Mathlib
import Definitions.hex_28.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_ExistsEquivInnerOfNondegenerate
import Definitions.hex_30.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix SchwartzMap FourierTransform RealInnerProductSpace
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierMatrix
namespace GlobalTheory.CompanionTheory.FourierMatrix
theorem _root_.solution (m n : ℕ) (s : ℂ) (u v : Fin m → Fin n → ℂ) :
    traceForm m n s u v = (s * Matrix.trace ((Matrix.of u)ᴴ * Matrix.of v)).re := rfl
end GlobalTheory.CompanionTheory.FourierMatrix
