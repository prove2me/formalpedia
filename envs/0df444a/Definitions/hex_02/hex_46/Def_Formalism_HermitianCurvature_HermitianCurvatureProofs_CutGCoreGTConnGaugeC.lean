-- Prove2me | Definitions.hex_02.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeC
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:19:18.934639+00:00
-- url     : https://prove2.me/theorems/024646d4-f7cf-57e2-81dd-558ef77c9760
-- title:
--   Cut GCore GTConn Gauge C
-- statement:
--   Definitions and structural lemmas for Cut GCore GTConn Gauge C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeC.lean

import Definitions.hex_a3.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGauge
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
section main
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end main
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


