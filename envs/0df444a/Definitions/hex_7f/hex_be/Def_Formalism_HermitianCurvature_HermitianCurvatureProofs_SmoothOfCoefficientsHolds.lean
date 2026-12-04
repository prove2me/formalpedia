-- Prove2me | Definitions.hex_7f.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothOfCoefficientsHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothOfCoefficientsHolds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:54:57.965022+00:00
-- url     : https://prove2.me/theorems/7fbeec1a-205f-5678-8797-929b5cb37585
-- title:
--   Smooth Of Coefficients Holds
-- statement:
--   Definitions and structural lemmas for Smooth Of Coefficients Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothOfCoefficientsHolds.lean

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


