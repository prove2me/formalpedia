-- Prove2me | Definitions.hex_69.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRMove
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRMove
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:39:47.092104+00:00
-- url     : https://prove2.me/theorems/694f6f59-e357-5a2e-ba70-c17b21ec9e3e
-- title:
--   Cut GCore GTRMove
-- statement:
--   Definitions and structural lemmas for Cut GCore GTRMove, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRMove.lean

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_b3.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCSecMove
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
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


