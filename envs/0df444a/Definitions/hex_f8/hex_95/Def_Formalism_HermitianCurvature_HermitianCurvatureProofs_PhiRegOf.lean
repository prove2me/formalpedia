-- Prove2me | Definitions.hex_f8.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiRegOf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiRegOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-24T21:22:48.046924+00:00
-- url     : https://prove2.me/theorems/f895ce60-afbf-4e7a-944f-59116ef84db5
-- title:
--   Phi Reg Of
-- statement:
--   Definitions and structural lemmas for Phi Reg Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PhiRegOf.lean

import Definitions.hex_b4.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L1QuotientIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
namespace Formalism.FourierDecayAlt.P.S3dx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
end Formalism.FourierDecayAlt.P.S3dx4


