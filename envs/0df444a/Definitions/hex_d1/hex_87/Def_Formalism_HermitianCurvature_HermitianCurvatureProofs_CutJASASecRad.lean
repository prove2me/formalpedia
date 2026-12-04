-- Prove2me | Definitions.hex_d1.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecRad
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecRad
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:17:57.520517+00:00
-- url     : https://prove2.me/theorems/d1870df0-9fb6-5e47-a39e-f52f2c161464
-- title:
--   Cut JASASec Rad
-- statement:
--   Definitions and structural lemmas for Cut JASASec Rad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecRad.lean

import Definitions.hex_ca.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASectionCut
import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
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
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSTr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA.SA


