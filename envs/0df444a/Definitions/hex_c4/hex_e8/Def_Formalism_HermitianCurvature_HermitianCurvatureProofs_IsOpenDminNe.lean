-- Prove2me | Definitions.hex_c4.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDminNe
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDminNe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:24:15.144265+00:00
-- url     : https://prove2.me/theorems/c4e85391-24cb-553b-a676-510c587f62f8
-- title:
--   Is Open Dmin Ne
-- statement:
--   Definitions and structural lemmas for Is Open Dmin Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDminNe.lean

import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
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
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section auxC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k n : ℕ}
end auxC
end Formalism.FourierDecayAlt.P.PartialBesselProperness


