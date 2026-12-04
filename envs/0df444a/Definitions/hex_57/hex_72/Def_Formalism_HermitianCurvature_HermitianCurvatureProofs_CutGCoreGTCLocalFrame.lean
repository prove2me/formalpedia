-- Prove2me | Definitions.hex_57.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocalFrame
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocalFrame
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:38.990322+00:00
-- url     : https://prove2.me/theorems/5772b7cd-807c-5ba6-ae18-22f41fed9bad
-- title:
--   Cut GCore GTCLocal Frame
-- statement:
--   Definitions and structural lemmas for Cut GCore GTCLocal Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCLocalFrame.lean

import Definitions.hex_c6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTCLocalFrameC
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
noncomputable section
section fin
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end fin
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


