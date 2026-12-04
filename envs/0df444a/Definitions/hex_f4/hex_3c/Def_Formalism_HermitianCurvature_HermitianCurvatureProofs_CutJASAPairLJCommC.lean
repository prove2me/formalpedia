-- Prove2me | Definitions.hex_f4.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLJCommC
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLJCommC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T03:32:31.60634+00:00
-- url     : https://prove2.me/theorems/f43c052e-8e85-5e97-89b6-8e4065a74e7e
-- title:
--   Cut JASAPair LJComm C
-- statement:
--   Definitions and structural lemmas for Cut JASAPair LJComm C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLJCommC.lean

import Definitions.hex_d1.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLQOf
import Definitions.hex_a9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableGerm
import Definitions.hex_50.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsTheta
import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
end


