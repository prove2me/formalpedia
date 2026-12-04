-- Prove2me | Definitions.hex_ff.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInv
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:19:27.180535+00:00
-- url     : https://prove2.me/theorems/ff9f2f7e-b40c-54c3-a521-1b28fb8b2077
-- title:
--   Cut JASAPair LACInv
-- statement:
--   Definitions and structural lemmas for Cut JASAPair LACInv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACInv.lean

import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_74.hex_9c.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnipotentEquivHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
end Formalism.FourierDecayAlt.P.CutMP.JA.SA


