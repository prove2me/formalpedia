-- Prove2me | Definitions.hex_2a.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAdd
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAdd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:46.666832+00:00
-- url     : https://prove2.me/theorems/2a2ecbae-8138-5e17-8b94-05a545889344
-- title:
--   Cut JALoc Add
-- statement:
--   Definitions and structural lemmas for Cut JALoc Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocAdd.lean

import Definitions.hex_a5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA
end


