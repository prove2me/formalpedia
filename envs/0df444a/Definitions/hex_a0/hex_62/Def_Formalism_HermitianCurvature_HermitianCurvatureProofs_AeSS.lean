-- Prove2me | Definitions.hex_a0.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeSS
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_AeSS
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:07:13.263404+00:00
-- url     : https://prove2.me/theorems/a062a067-5d41-4144-92c3-5267be2f934d
-- title:
--   Ae SS
-- statement:
--   Definitions and structural lemmas for Ae SS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AeSS.lean

import Definitions.hex_84.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadAOf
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


