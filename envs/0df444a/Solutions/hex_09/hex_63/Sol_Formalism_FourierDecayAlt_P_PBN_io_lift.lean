-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBN.io_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:40:38.939522+00:00
-- url     : https://prove2.me/submissions/3919c5df-ec24-4a6b-a359-6f57753f0e49

import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_2b.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniRightIntegral
import Theorems.hex_09.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBF_io_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBF
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {n r : ℕ}
variable (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.PBN
theorem _root_.solution (x : A) : (io x : SlopeTestRemainingChoices (Fin (n + 1)) A) = liftM (io x) := io_succ x
end Formalism.FourierDecayAlt.P.PBN
