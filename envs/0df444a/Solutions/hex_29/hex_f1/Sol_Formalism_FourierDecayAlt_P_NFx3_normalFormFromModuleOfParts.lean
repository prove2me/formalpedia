-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.normalFormFromModuleOfParts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:52:16.550501+00:00
-- url     : https://prove2.me/submissions/b0346dad-444f-4631-8184-fb188163d629

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_1c.hex_cb.Thm_Formalism_FourierDecayAlt_P_NFx3_normalFormOfS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution : NormalFormFromModuleOfParts :=
  fun hT hPre hP hC hTy hS hZ hL h22 _ => normalFormOfS hT hPre (hP hS hZ hL h22 hC hTy)
end Formalism.FourierDecayAlt.P.NFx3
