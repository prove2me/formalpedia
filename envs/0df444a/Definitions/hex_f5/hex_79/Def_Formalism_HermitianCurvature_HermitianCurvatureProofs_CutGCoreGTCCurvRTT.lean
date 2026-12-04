-- Prove2me | Definitions.hex_f5.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvRTT
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvRTT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:09:15.562704+00:00
-- url     : https://prove2.me/theorems/f5792f32-e2a4-5cec-9abe-ab32db1bf231
-- title:
--   Cut GCore GTCCurv RTT
-- statement:
--   Definitions and structural lemmas for Cut GCore GTCCurv RTT, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvRTT.lean

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
open Formalism.FourierDecayAlt.P.MAx3.G
section PolyTools
variable {R : Type} [Ring R] [Algebra ℂ R]
end PolyTools
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


