-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.transfer_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:24:02.557163+00:00
-- url     : https://prove2.me/submissions/8b9f2d78-ce9b-42c3-8c80-b1e4b122ab1d

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Theorems.hex_e7.hex_2a.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_bridge
import Theorems.hex_4c.hex_1c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_tV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.BridgeT := fun _ _ _ _ _ z z' _ _ hD f hf Y p q =>
  (OperatorRepresentations.rep_tV hD z z' Y p q).bridge hD (fun _ _ _ => rfl) f hf
end Formalism.FourierDecayAlt.P
