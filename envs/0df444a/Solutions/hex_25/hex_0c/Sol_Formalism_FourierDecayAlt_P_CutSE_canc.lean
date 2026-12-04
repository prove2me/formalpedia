-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.canc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:52.582857+00:00
-- url     : https://prove2.me/submissions/03b02b5a-c60e-4d3e-9aba-b19d28cdf00d

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_9e.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteZeroMatrixEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {a b : A} (h : a * b = 1) (z : A) : a * (b * z) = z := by rw [← mul_assoc, h, one_mul]
end Formalism.FourierDecayAlt.P.CutSE
