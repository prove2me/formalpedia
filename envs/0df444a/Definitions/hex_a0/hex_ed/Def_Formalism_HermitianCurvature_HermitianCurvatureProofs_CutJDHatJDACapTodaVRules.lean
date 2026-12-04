-- Prove2me | Definitions.hex_a0.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVRules
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVRules
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:09:58.029105+00:00
-- url     : https://prove2.me/theorems/a0ed1a9c-46ff-5382-9742-2b878ccf9875
-- title:
--   Cut JDHat JDACap Toda VRules
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDACap Toda VRules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVRules.lean

import Definitions.hex_ee.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrpCut
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.TVG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section diff
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end diff
end Formalism.FourierDecayAlt.P.CutMP.TVG


