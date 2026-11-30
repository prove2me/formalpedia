-- Prove2me | Definitions.hex_0c.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-24T18:37:44.212502+00:00
-- url     : https://prove2.me/theorems/0c44d5ff-a85e-418b-97e9-ab2801febd3f
-- title:
--   Cap Ad Inv
-- statement:
--   Definitions and structural lemmas for Cap Ad Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapAdInv.lean

import Definitions.hex_aa.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EHcChange
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.JFxE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JFxB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Formalism.FourierDecayAlt.P.JFxE


