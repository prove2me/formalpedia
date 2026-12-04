-- Prove2me | Definitions.hex_f7.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDWaveRad
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDWaveRad
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:40:09.12749+00:00
-- url     : https://prove2.me/theorems/f7d316cf-8ebe-58e7-baab-5a9998c39980
-- title:
--   Cut SERDWave Rad
-- statement:
--   Definitions and structural lemmas for Cut SERDWave Rad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDWaveRad.lean

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open scoped ComplexConjugate
section PairSub
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end PairSub
end Formalism.FourierDecayAlt.P.CutSE


