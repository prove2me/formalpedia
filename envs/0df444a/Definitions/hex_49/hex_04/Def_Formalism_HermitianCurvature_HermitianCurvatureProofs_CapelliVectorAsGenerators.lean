-- Prove2me | Definitions.hex_49.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorAsGenerators
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorAsGenerators
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:16:44.605064+00:00
-- url     : https://prove2.me/theorems/49042f1e-6878-587f-b856-8cddd2cd16ea
-- title:
--   Capelli Vector As Generators
-- statement:
--   Definitions and structural lemmas for Capelli Vector As Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapelliVectorAsGenerators.lean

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


