-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums.update_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T13:38:48.152869+00:00
-- url     : https://prove2.me/submissions/19c12cd9-c0c7-4b50-a74c-bcfccc6e662c

import Definitions.hex_f5.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealWeightedForms
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_c5.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionUpdateSums

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities
open scoped Matrix
variable {A S : Type} [Ring A] [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums
theorem _root_.solution (a : S) (u : Ix S) (h : u a = 0) : Function.update u a 0 = u := by
  rw [← h]; exact Function.update_eq_self a u
end Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums
