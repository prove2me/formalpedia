-- Prove2me | Definitions.hex_f1.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrp
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:07:57.534056+00:00
-- url     : https://prove2.me/theorems/f1d4466b-9e85-4101-8252-dcee33d33e38
-- title:
--   Cut GCore KLLie Grp
-- statement:
--   Definitions and structural lemmas for Cut GCore KLLie Grp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLLieGrp.lean

import Definitions.hex_53.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrpGeo
import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
namespace KLR
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
end KLR
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


