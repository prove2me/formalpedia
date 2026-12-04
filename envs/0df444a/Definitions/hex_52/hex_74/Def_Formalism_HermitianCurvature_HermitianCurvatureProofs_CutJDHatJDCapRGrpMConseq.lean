-- Prove2me | Definitions.hex_52.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMConseq
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMConseq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T19:08:34.81961+00:00
-- url     : https://prove2.me/theorems/52747296-ed7b-5b98-b2bc-f2e5bb02de3f
-- title:
--   Cut JDHat JDCap RGrp MConseq
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDCap RGrp MConseq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMConseq.lean

import Definitions.hex_02.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMCont
import Definitions.hex_20.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPConseq
import Definitions.hex_32.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPPCommPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP
noncomputable section
section pbop
variable {r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
end pbop
end
end Formalism.FourierDecayAlt.P.CutMP


