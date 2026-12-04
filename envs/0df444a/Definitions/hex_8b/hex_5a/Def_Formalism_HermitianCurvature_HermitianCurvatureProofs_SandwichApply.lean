-- Prove2me | Definitions.hex_8b.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:59:20.732668+00:00
-- url     : https://prove2.me/theorems/8b5a8372-11ca-5b71-b663-9abdc25146c1
-- title:
--   Sandwich Apply
-- statement:
--   Definitions and structural lemmas for Sandwich Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SandwichApply.lean

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
end Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential


