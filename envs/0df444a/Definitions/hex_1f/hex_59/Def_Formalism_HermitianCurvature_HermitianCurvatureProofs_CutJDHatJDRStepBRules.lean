-- Prove2me | Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:10:41.53354+00:00
-- url     : https://prove2.me/theorems/1f59bac7-9aab-5a04-bafe-9ccdfeae03eb
-- title:
--   Cut JDHat JDRStep BRules
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDRStep BRules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepBRules.lean

import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_43.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QminorZero
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section rules
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end rules
section ring


