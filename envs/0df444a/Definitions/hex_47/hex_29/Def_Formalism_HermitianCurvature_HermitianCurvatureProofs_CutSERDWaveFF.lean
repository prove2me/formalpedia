-- Prove2me | Definitions.hex_47.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDWaveFF
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDWaveFF
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:55:54.417478+00:00
-- url     : https://prove2.me/theorems/4729d3c6-7cd5-5313-9435-366a849bf693
-- title:
--   Cut SERDWave FF
-- statement:
--   Definitions and structural lemmas for Cut SERDWave FF, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDWaveFF.lean

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
section WaveFF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
end WaveFF
end Formalism.FourierDecayAlt.P.CutSE


