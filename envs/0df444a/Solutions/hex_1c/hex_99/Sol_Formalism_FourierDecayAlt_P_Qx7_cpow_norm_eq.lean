-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.cpow_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:31:11.176024+00:00
-- url     : https://prove2.me/submissions/19b6141d-8011-45ff-9962-4895f05ca285

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution (γ : ℂ) {x : ℂ} (hx : x ≠ 0) :
    ((‖x‖ : ℝ) : ℂ) ^ (2 * γ) = Complex.exp (γ * ((Real.log (‖x‖ ^ 2) : ℝ) : ℂ)) := by
  have h0 : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hx)
  rw [Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_log (norm_nonneg x), Real.log_pow]
  push_cast
  ring_nf
end Formalism.FourierDecayAlt.P.Qx7
