-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.sgn_wI_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:53.408134+00:00
-- url     : https://prove2.me/submissions/6ef85de9-d4ff-49b7-b16b-052f474fbfc7

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne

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
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution (j : Fin k) : GBasic.sgn k r (wI k r j.castSucc) = 1 := by
  have := j.isLt
  unfold GBasic.sgn
  rw [if_neg (by simp only [wI, Fin.val_castSucc]; omega)]
end Formalism.FourierDecayAlt.P.QrCap
