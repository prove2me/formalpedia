-- Prove2me | Definitions.hex_7f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLNf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLNf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:35:46.055596+00:00
-- url     : https://prove2.me/theorems/7f6b0e7a-8074-5da8-82ea-83a21e1fbcb6
-- title:
--   Cut HLNf
-- statement:
--   Definitions and structural lemmas for Cut HLNf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLNf.lean

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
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
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
end Formalism.FourierDecayAlt.P.CutHL


