-- Prove2me | Definitions.hex_6b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentDerivative
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentDerivative
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:36:30.403453+00:00
-- url     : https://prove2.me/theorems/6be6cb10-c76d-5178-bcc6-2053be9bed2b
-- title:
--   Nilpotent Derivative
-- statement:
--   Definitions and structural lemmas for Nilpotent Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentDerivative.lean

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


