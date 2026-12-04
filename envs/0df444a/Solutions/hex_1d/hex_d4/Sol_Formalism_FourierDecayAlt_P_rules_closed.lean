-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.rules_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:40.880253+00:00
-- url     : https://prove2.me/submissions/7a046b62-8b66-4599-9b77-8a588fc2bdc3

import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Theorems.hex_a3.hex_3d.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_rulesOn_vLet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.LevelPointCoordinates.RulesClosed :=
  fun k r j hj z z' E _ _ Dm Φ hz hz' hDm hDJ hR i hi hij l e =>
    SingleEntryHermitianProducts.rulesOn_vLet k r j hj z z' E Dm Φ hz hz' hDm hDJ hR i hi hij l e
end Formalism.FourierDecayAlt.P
