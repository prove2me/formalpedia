-- Prove2me | Definitions.hex_84.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadAOf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadAOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:48:20.58024+00:00
-- url     : https://prove2.me/theorems/84e5f4ef-cda3-4163-a53a-552866b72134
-- title:
--   Quad AOf
-- statement:
--   Definitions and structural lemmas for Quad AOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QuadAOf.lean

import Definitions.hex_e1.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnfoldIint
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


