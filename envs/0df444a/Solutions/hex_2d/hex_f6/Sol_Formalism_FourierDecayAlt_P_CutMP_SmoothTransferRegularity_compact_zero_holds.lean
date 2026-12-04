-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.compact_zero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:22:57.968593+00:00
-- url     : https://prove2.me/submissions/af177514-4d8d-433d-ae9e-a586ac1953ce

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_89.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
import Theorems.hex_ac.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_compact_zero_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution : CmpZero := CmpZeroPf.compact_zero_holds
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
