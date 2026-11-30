-- Prove2me | Definitions.hex_bd.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadInner1
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadInner1
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:00:01.022257+00:00
-- url     : https://prove2.me/theorems/bd9094ab-48b4-589b-a4fd-30067b4ebaac
-- title:
--   Quad Inner1
-- statement:
--   Definitions and structural lemmas for Quad Inner1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QuadInner1.lean

import Definitions.hex_2a.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormTwoSidedTranslateGrowthBound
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
variable {k r : ℕ}
end Formalism.FourierDecayAlt.P.S3dx4


