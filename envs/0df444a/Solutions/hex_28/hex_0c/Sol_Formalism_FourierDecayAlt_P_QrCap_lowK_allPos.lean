-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.lowK_allPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:16.20208+00:00
-- url     : https://prove2.me/submissions/8bb711ea-b268-4fff-b0e6-125b711540c5

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution (k : ℕ) (u : Fin k → ℝ) (j : Fin k) :
    PI.UpqRep.lowK (PI.UpqRep.allPos k) u j = u j - ((k : ℝ) - 1) / 2 + (j : ℕ) := by
  have hj := j.isLt
  unfold PI.UpqRep.lowK PI.UpqRep.rhoN PI.UpqRep.rhoC PI.UpqRep.allPos
  simp only [Pi.add_apply, Pi.sub_apply, ne_eq, not_true_eq_false, and_false, and_true]
  rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.QrCap
