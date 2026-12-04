-- Prove2me | Definitions.hex_49.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusZeroOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusZeroOfParts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:37:39.292752+00:00
-- url     : https://prove2.me/theorems/491281da-c6ca-51cf-ab1c-d14026ca577a
-- title:
--   Cut HLMinus Zero Of Parts
-- statement:
--   Definitions and structural lemmas for Cut HLMinus Zero Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusZeroOfParts.lean

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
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
namespace Formalism.FourierDecayAlt.P.CutHLMZ
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.CutHL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Formalism.FourierDecayAlt.P.CutHLMZ
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.CutHL Formalism.FourierDecayAlt.P.CutHLMZ
end Formalism.FourierDecayAlt.P


