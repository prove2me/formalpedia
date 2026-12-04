-- Prove2me | Definitions.hex_be.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftCapelliAsGenerators
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftCapelliAsGenerators
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:21:07.259992+00:00
-- url     : https://prove2.me/theorems/be8a3130-c420-538d-b69a-f69b465e2dab
-- title:
--   Left Capelli As Generators
-- statement:
--   Definitions and structural lemmas for Left Capelli As Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftCapelliAsGenerators.lean

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff Topology
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


