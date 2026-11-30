-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.adj_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:52:43.497079+00:00
-- url     : https://prove2.me/submissions/74a56d11-2cb7-45a2-aef5-a86dd1e04879

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}
attribute [local instance] uniqueFinZeroSucc
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (ζ : ℂ) (a b : Fin (0 + 1)) : (Matrix.of fun (_ _ : Fin (0 + 1)) => ζ).adjugate a b = 1 := by
  have hab : a = b := Subsingleton.elim a b
  subst hab
  rw [show (Matrix.of fun (_ _ : Fin (0 + 1)) => ζ).adjugate = 1 from Matrix.adjugate_fin_one _]
  exact Matrix.one_apply_eq a
end Formalism.FourierDecayAlt.P.PBM
