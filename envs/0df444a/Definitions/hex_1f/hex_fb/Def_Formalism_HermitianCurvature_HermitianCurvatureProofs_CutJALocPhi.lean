-- Prove2me | Definitions.hex_1f.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocPhi
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocPhi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:15:27.668655+00:00
-- url     : https://prove2.me/theorems/1ffb961e-25ac-5456-aebf-db99e7d615f1
-- title:
--   Cut JALoc Phi
-- statement:
--   Definitions and structural lemmas for Cut JALoc Phi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocPhi.lean

import Definitions.hex_a5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocCC
import Definitions.hex_61.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGCut
import Definitions.hex_32.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPhi
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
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
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
end Formalism.FourierDecayAlt.P.CutMP.JA
end


