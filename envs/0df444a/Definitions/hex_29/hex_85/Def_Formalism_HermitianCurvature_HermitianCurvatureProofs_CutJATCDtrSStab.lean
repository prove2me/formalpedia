-- Prove2me | Definitions.hex_29.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSStab
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSStab
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:45:55.396571+00:00
-- url     : https://prove2.me/theorems/298504c8-4f09-5802-80d8-9eb04701e59b
-- title:
--   Cut JATCDtr SStab
-- statement:
--   Definitions and structural lemmas for Cut JATCDtr SStab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJATCDtrSStab.lean

import Definitions.hex_c6.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransitCut
import Definitions.hex_7c.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSIo
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC
noncomputable section
namespace DT
variable {k r : ℕ}
end DT
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC


